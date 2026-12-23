From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations.
Import ListNotations.
Module S := Sequential.

(** Ordinary sequential separation logic, over a machine with no buffers. *)

(** ** The machine *)
Definition heap_read (h : heap) (address : value) : option value :=
  match address with Z.pos loc => h loc | _ => None end.

Inductive run : S.command -> stack -> heap -> stack -> heap -> Prop :=
| RunSkip s h : run (S.Prim S.Skip) s h s h
| RunFence s h : run (S.Prim S.Fence) s h s h
| RunAssume b s h : eval_bexpr s b = true -> run (S.Prim (S.Assume b)) s h s h
| RunAssert b s h : eval_bexpr s b = true -> run (S.Prim (S.Assert b)) s h s h
| RunAssign x e s h : run (S.Prim (S.Assign x e)) s h (update s x (eval_expr s e)) h
| RunLoad x a s h v : heap_read h (eval_expr s a) = Some v -> run (S.Prim (S.Load x a)) s h (update s x v) h
| RunStore a e s h l old : eval_expr s a = Z.pos l -> h l = Some old ->
    run (S.Prim (S.Store a e)) s h s (heap_update h l (eval_expr s e))
| RunSeq c1 c2 s h t k u m : run c1 s h t k -> run c2 t k u m -> run (S.Seq c1 c2) s h u m
| RunLeft c1 c2 s h t k : run c1 s h t k -> run (S.Choice c1 c2) s h t k
| RunRight c1 c2 s h t k : run c2 s h t k -> run (S.Choice c1 c2) s h t k
| RunLoopDone c s h : run (S.Loop c) s h s h
| RunLoopMore c s h t k u m : run c s h t k -> run (S.Loop c) t k u m -> run (S.Loop c) s h u m.

Inductive fault : S.command -> stack -> heap -> Prop :=
| FaultAssert b s h : eval_bexpr s b = false -> fault (S.Prim (S.Assert b)) s h
| FaultLoad x a s h : heap_read h (eval_expr s a) = None -> fault (S.Prim (S.Load x a)) s h
| FaultStore a e s h : heap_read h (eval_expr s a) = None -> fault (S.Prim (S.Store a e)) s h
| FaultFirst c1 c2 s h : fault c1 s h -> fault (S.Seq c1 c2) s h
| FaultSecond c1 c2 s h t k : run c1 s h t k -> fault c2 t k -> fault (S.Seq c1 c2) s h
| FaultLeft c1 c2 s h : fault c1 s h -> fault (S.Choice c1 c2) s h
| FaultRight c1 c2 s h : fault c2 s h -> fault (S.Choice c1 c2) s h
| FaultLoopNow c s h : fault c s h -> fault (S.Loop c) s h
| FaultLoopLater c s h t k : run c s h t k -> fault (S.Loop c) t k -> fault (S.Loop c) s h.

(** ** Assertions *)
Definition heap_assertion := stack -> heap -> Prop.
Definition single (l : location) (v : value) (h : heap) : Prop := forall k, h k = heap_update empty_heap l v k.
Definition joined (h1 h2 h : heap) : Prop :=
  (forall l, h1 l = None \/ h2 l = None) /\ forall l, h l = heap_override h1 h2 l.

Definition hemp : heap_assertion := fun _ h => forall l, h l = None.
Definition hcell (a e : expr) : heap_assertion := fun s h =>
  exists l, eval_expr s a = Z.pos l /\ single l (eval_expr s e) h.
Definition hstar (P Q : heap_assertion) : heap_assertion := fun s h =>
  exists h1 h2, joined h1 h2 h /\ P s h1 /\ Q s h2.
Definition hguard (b : bexpr) (P : heap_assertion) : heap_assertion := fun s h => eval_bexpr s b = true /\ P s h.
Definition hexists {T} (P : T -> heap_assertion) : heap_assertion := fun s h => exists v, P v s h.
Definition hentails (P Q : heap_assertion) : Prop := forall s h, P s h -> Q s h.

(** [R] does not depend on the registers in [xs]. *)
Definition independent (xs : list ident) (R : heap_assertion) : Prop :=
  forall s t h, (forall x, ~ In x xs -> t x = s x) -> R s h -> R t h.

(** ** The logic *)
Inductive seq_derivation : heap_assertion -> S.command -> heap_assertion -> Prop :=
| SeqSkip P : seq_derivation P (S.Prim S.Skip) P
| SeqFence P : seq_derivation P (S.Prim S.Fence) P
| SeqAssume P b : seq_derivation P (S.Prim (S.Assume b)) (hguard b P)
| SeqAssert P b : seq_derivation (hguard b P) (S.Prim (S.Assert b)) (hguard b P)
| SeqAssign P x e : seq_derivation (fun s h => P (update s x (eval_expr s e)) h) (S.Prim (S.Assign x e)) P
| SeqLoad x a l v (R : stack -> Prop) :
    seq_derivation (fun s h => (eval_expr s a = Z.pos l /\ single l v h) /\ R (update s x v))
      (S.Prim (S.Load x a)) (fun s h => single l v h /\ R s)
| SeqStore a e : seq_derivation (hexists (fun old => hcell a (EVal old))) (S.Prim (S.Store a e)) (hcell a e)
| SeqSequence P M Q c1 c2 : seq_derivation P c1 M -> seq_derivation M c2 Q -> seq_derivation P (S.Seq c1 c2) Q
| SeqChoice P Q c1 c2 : seq_derivation P c1 Q -> seq_derivation P c2 Q -> seq_derivation P (S.Choice c1 c2) Q
| SeqLoop P c : seq_derivation P c P -> seq_derivation P (S.Loop c) P
| SeqConsequence P P' c Q' Q : hentails P P' -> seq_derivation P' c Q' -> hentails Q' Q -> seq_derivation P c Q
| SeqExists T (P : T -> heap_assertion) c Q : (forall v, seq_derivation (P v) c Q) -> seq_derivation (hexists P) c Q
| SeqFrame P c Q R : seq_derivation P c Q -> independent (S.modifies c) R ->
    seq_derivation (hstar R P) c (hstar R Q).

Definition seq_valid (P : heap_assertion) c (Q : heap_assertion) : Prop := forall s h, P s h ->
  ~ fault c s h /\ forall t k, run c s h t k -> Q t k.

(** ** Soundness *)
Lemma run_unmodified c s h t k : run c s h t k -> forall x, ~ In x (S.modifies c) -> t x = s x.
Proof.
  induction 1; intros y Hy; cbn in Hy; try rewrite in_app_iff in Hy; try reflexivity;
    try (apply update_other; intuition; fail); try (apply IHrun; tauto).
  - rewrite IHrun2, IHrun1 by tauto; reflexivity.
  - rewrite IHrun2, IHrun1 by assumption; reflexivity.
Qed.

Lemma joined_read h1 h2 h v w : joined h1 h2 h -> heap_read h2 v = Some w -> heap_read h v = Some w.
Proof. intros [_ H]; destruct v; cbn; try discriminate. rewrite H; unfold heap_override; intros ->; reflexivity. Qed.

(** A run that is safe on part of the heap stays on that part. *)
Lemma run_frame c s h t k : run c s h t k -> forall h1 h2, joined h1 h2 h -> ~ fault c s h2 ->
  exists k2, run c s h2 t k2 /\ joined h1 k2 k.
Proof.
  induction 1; intros h1 h2 J Hok; try (exists h2; split; [constructor; assumption |exact J]).
  - destruct (heap_read h2 (eval_expr s a)) as [w |] eqn:E; [|exfalso; apply Hok; constructor; exact E].
    pose proof (joined_read _ _ _ _ _ J E) as E'; rewrite H in E'; injection E' as <-.
    exists h2; split; [constructor; exact E |exact J].
  - destruct (heap_read h2 (eval_expr s a)) as [w |] eqn:E; [|exfalso; apply Hok; constructor; exact E].
    rewrite H in E; cbn in E. exists (heap_update h2 l (eval_expr s e)); split; [econstructor; eassumption |].
    destruct J as [D J]; split; intros m; unfold heap_override, heap_update; destruct (Pos.eq_dec m l) as [-> |].
    + left; destruct (D l); congruence.
    + apply D.
    + reflexivity.
    + apply J.
  - destruct (IHrun1 _ _ J) as (k2 & R1 & J1); [intros F; apply Hok; constructor; exact F |].
    destruct (IHrun2 _ _ J1) as (m2 & R2 & J2); [intros F; apply Hok; eapply FaultSecond; eassumption |].
    exists m2; split; [econstructor; eassumption |exact J2].
  - destruct (IHrun _ _ J) as (k2 & R1 & J1); [intros F; apply Hok; constructor; exact F |].
    exists k2; split; [apply RunLeft, R1 |exact J1].
  - destruct (IHrun _ _ J) as (k2 & R1 & J1); [intros F; apply Hok; apply FaultRight; exact F |].
    exists k2; split; [apply RunRight, R1 |exact J1].
  - destruct (IHrun1 _ _ J) as (k2 & R1 & J1); [intros F; apply Hok; constructor; exact F |].
    destruct (IHrun2 _ _ J1) as (m2 & R2 & J2); [intros F; apply Hok; eapply FaultLoopLater; eassumption |].
    exists m2; split; [econstructor; eassumption |exact J2].
Qed.

Lemma fault_frame c s h : fault c s h -> forall h1 h2, joined h1 h2 h -> ~ fault c s h2 -> False.
Proof.
  induction 1; intros h1 h2 J Hok.
  - apply Hok; constructor; assumption.
  - destruct (heap_read h2 (eval_expr s a)) eqn:E; [|apply Hok; constructor; exact E].
    rewrite (joined_read _ _ _ _ _ J E) in H; discriminate.
  - destruct (heap_read h2 (eval_expr s a)) eqn:E; [|apply Hok; constructor; exact E].
    rewrite (joined_read _ _ _ _ _ J E) in H; discriminate.
  - apply (IHfault _ _ J); intros F; apply Hok; constructor; exact F.
  - destruct (run_frame _ _ _ _ _ H _ _ J) as (k2 & R1 & J1); [intros F; apply Hok; constructor; exact F |].
    apply (IHfault _ _ J1); intros F; apply Hok; eapply FaultSecond; eassumption.
  - apply (IHfault _ _ J); intros F; apply Hok; constructor; exact F.
  - apply (IHfault _ _ J); intros F; apply Hok; apply FaultRight; exact F.
  - apply (IHfault _ _ J); intros F; apply Hok; constructor; exact F.
  - destruct (run_frame _ _ _ _ _ H _ _ J) as (k2 & R1 & J1); [intros F; apply Hok; constructor; exact F |].
    apply (IHfault _ _ J1); intros F; apply Hok; eapply FaultLoopLater; eassumption.
Qed.

Lemma loop_keeps (P : heap_assertion) c : seq_valid P c P -> seq_valid P (S.Loop c) P.
Proof.
  intros Hc s h HP; split.
  - intros F; remember (S.Loop c) as l eqn:E; revert HP; induction F; intros HP; try discriminate; injection E as ->.
    + exact (proj1 (Hc _ _ HP) F).
    + apply IHF; [reflexivity |exact (proj2 (Hc _ _ HP) _ _ H)].
  - intros t k R; remember (S.Loop c) as l eqn:E; revert HP; induction R; intros HP; try discriminate; injection E as ->.
    + exact HP.
    + apply IHR2; [reflexivity |exact (proj2 (Hc _ _ HP) _ _ R1)].
Qed.

Theorem seq_sound P c Q : seq_derivation P c Q -> seq_valid P c Q.
Proof.
  induction 1; [| | | | | | | | |apply loop_keeps; assumption | | |]; intros s h HP.
  1,2,3,5: split; [intros F; inversion F |intros t k Hr; inversion Hr; subst; try split; assumption].
  - destruct HP as [Hb HP]; split; [intros F; inversion F; congruence |intros t k Hr; inversion Hr; subst; split; assumption].
  - destruct HP as [[Ha Hs] HR]. assert (E : heap_read h (eval_expr s a) = Some v).
    { rewrite Ha; cbn; rewrite Hs; apply heap_update_same. }
    split; [intros F; inversion F; congruence |]. intros t k Hr; inversion Hr; subst.
    assert (v0 = v) as -> by congruence. split; assumption.
  - destruct HP as (old & l & Ha & Hs). assert (E : heap_read h (eval_expr s a) = Some old).
    { rewrite Ha; cbn; rewrite Hs; apply heap_update_same. }
    split; [intros F; inversion F; congruence |]. intros t k Hr; inversion Hr; subst.
    assert (l0 = l) as -> by congruence. exists l; split; [exact Ha |]. intros m; unfold heap_update.
    destruct (Pos.eq_dec m l) as [-> |Hne]; [reflexivity |]. rewrite Hs; unfold heap_update.
    destruct (Pos.eq_dec m l); [contradiction |reflexivity].
  - destruct (IHseq_derivation1 _ _ HP) as [F1 R1]; split.
    + intros F; inversion F; subst; [auto |]. eapply (proj1 (IHseq_derivation2 _ _ (R1 _ _ ltac:(eassumption)))); assumption.
    + intros t k Hr; inversion Hr; subst. eapply (proj2 (IHseq_derivation2 _ _ (R1 _ _ ltac:(eassumption)))); assumption.
  - destruct (IHseq_derivation1 _ _ HP) as [F1 R1], (IHseq_derivation2 _ _ HP) as [F2 R2].
    split; [intros F; inversion F; auto |intros t k Hr; inversion Hr; auto].
  - destruct (IHseq_derivation _ _ (H _ _ HP)) as [F R]; split; [exact F |intros; apply H1, R; assumption].
  - destruct HP as [v HP]; exact (H0 v _ _ HP).
  - destruct HP as (h1 & h2 & J & HR & HP); destruct (IHseq_derivation _ _ HP) as [F Hr]; split.
    + intros F'; exact (fault_frame _ _ _ F' _ _ J F).
    + intros t k R'; destruct (run_frame _ _ _ _ _ R' _ _ J F) as (k2 & R2 & J2).
      exists h1, k2; split; [exact J2 |split; [|exact (Hr _ _ R2)]].
      apply (H0 s); [exact (run_unmodified _ _ _ _ _ R') |exact HR].
Qed.

(** ** Relative completeness *)
(** Every true partial-correctness triple has a proof. Assertions here are
    arbitrary predicates and entailment between them is semantic, so this is
    completeness relative to the assertions. The postcondition must not tell
    apart registers and heaps that agree at every point. *)
Definition same (s : stack) (h : heap) : heap_assertion := fun t k => (forall x, t x = s x) /\ forall l, k l = h l.
Definition extensional (P : heap_assertion) : Prop := forall s h t k, same s h t k -> P s h -> P t k.
Definition reached c s h : heap_assertion := fun t k => exists t0 k0, run c s h t0 k0 /\ same t0 k0 t k.

Lemma same_refl s h : same s h s h. Proof. split; reflexivity. Qed.
Lemma same_expr s h t k e : same s h t k -> eval_expr t e = eval_expr s e.
Proof. intros [H _]; apply eval_expr_agrees; intros x _; apply H. Qed.
Lemma same_bexpr s h t k b : same s h t k -> eval_bexpr t b = eval_bexpr s b.
Proof. intros [H _]; apply eval_bexpr_agrees; intros x _; apply H. Qed.
Lemma same_read s h t k v : same s h t k -> heap_read k v = heap_read h v.
Proof. intros [_ H]; destruct v; [reflexivity |apply H |reflexivity]. Qed.

Lemma run_loop_snoc c s h t k u m : run (S.Loop c) s h t k -> run c t k u m -> run (S.Loop c) s h u m.
Proof.
  intros R; remember (S.Loop c) as l eqn:E; revert E; induction R; intros E Hc; try discriminate; injection E as ->.
  - eapply RunLoopMore; [exact Hc |constructor].
  - eapply RunLoopMore; [exact R1 |auto].
Qed.
Lemma fault_loop_snoc c s h t k : run (S.Loop c) s h t k -> fault c t k -> fault (S.Loop c) s h.
Proof.
  intros R; remember (S.Loop c) as l eqn:E; revert E; induction R; intros E Hc; try discriminate; injection E as ->.
  - constructor; exact Hc.
  - eapply FaultLoopLater; eauto.
Qed.

Definition without (h : heap) (l : location) : heap := fun k => if Pos.eq_dec k l then None else h k.
Lemma joined_without h l v : h l = Some v -> joined (without h l) (heap_update empty_heap l v) h.
Proof.
  intros H; split; intros k; unfold heap_override, without, heap_update, empty_heap; destruct (Pos.eq_dec k l); subst; auto.
Qed.
Lemma joined_equiv a b h k : joined a b h -> (forall l, k l = h l) -> joined a b k.
Proof. intros [D J] E; split; [exact D |intros l; rewrite E; apply J]. Qed.

Lemma reached_derivable c : forall s h, ~ fault c s h -> seq_derivation (same s h) c (reached c s h).
Proof.
  induction c as [p |c1 IH1 c2 IH2 |c1 IH1 c2 IH2 |c IH]; intros s h Hok.
  - destruct p as [|b |b |x e |x a |a e |].
    + eapply SeqConsequence; [|apply SeqSkip |intros t k H; exists s, h; split; [constructor |exact H]]. intros t k H; exact H.
    + eapply SeqConsequence; [|apply (SeqAssume (same s h)) |]; [intros t k H; exact H |].
      intros t k [Hb H]; exists s, h; split; [constructor; rewrite <- (same_bexpr _ _ _ _ _ H); exact Hb |exact H].
    + destruct (eval_bexpr s b) eqn:E; [|exfalso; apply Hok; constructor; exact E].
      eapply SeqConsequence; [|apply (SeqAssert (same s h)) |].
      * intros t k H; split; [rewrite (same_bexpr _ _ _ _ _ H); exact E |exact H].
      * intros t k [_ H]; exists s, h; split; [constructor; exact E |exact H].
    + eapply SeqConsequence; [|apply (SeqAssign (same (update s x (eval_expr s e)) h)) |].
      * intros t k H; split; [|exact (proj2 H)]. intros y; rewrite (same_expr _ _ _ _ _ H); unfold update.
        destruct (PeanoNat.Nat.eq_dec y x); [reflexivity |apply H].
      * intros t k H; eexists _, _; split; [constructor |exact H].
    + destruct (heap_read h (eval_expr s a)) as [v |] eqn:E; [|exfalso; apply Hok; constructor; exact E].
      destruct (eval_expr s a) as [|l |] eqn:Ea; try discriminate E.
      eapply SeqConsequence; [|apply SeqFrame with (R := fun _ k => forall m, k m = without h l m)
        (P := fun t k => (eval_expr t a = Z.pos l /\ single l v k) /\ forall y, update t x v y = update s x v y);
        [apply (SeqLoad x a l v (fun t => forall y, t y = update s x v y)) |intros t u k _ H; exact H] |].
      * intros t k H; exists (without h l), (heap_update empty_heap l v); split; [|split; [reflexivity |split; [split |]]].
        -- eapply joined_equiv; [apply joined_without, E |exact (proj2 H)].
        -- rewrite (same_expr _ _ _ _ _ H); exact Ea.
        -- intros m; reflexivity.
        -- intros y; unfold update; destruct (PeanoNat.Nat.eq_dec y x); [reflexivity |apply H].
      * intros t k (h1 & h2 & [_ J] & H1 & H2 & Ht); exists (update s x v), h; split; [constructor; rewrite Ea; exact E |].
        split; [exact Ht |]. intros m; rewrite J, (proj2 (joined_without h l v E) m); unfold heap_override; rewrite H1, H2; reflexivity.
    + destruct (heap_read h (eval_expr s a)) as [v |] eqn:E; [|exfalso; apply Hok; constructor; exact E].
      destruct (eval_expr s a) as [|l |] eqn:Ea; try discriminate E.
      eapply SeqConsequence; [|apply SeqFrame with (R := fun t k => (forall y, t y = s y) /\ forall m, k m = without h l m);
        [apply (SeqStore a e) |intros t u k Hu [Ht Hk]; split; [intros y; rewrite Hu; [apply Ht |intros []] |exact Hk]] |].
      * intros t k H; exists (without h l), (heap_update empty_heap l v); split; [|split; [split; [apply H |reflexivity] |]].
        -- eapply joined_equiv; [apply joined_without, E |exact (proj2 H)].
        -- exists v, l; split; [rewrite (same_expr _ _ _ _ _ H); exact Ea |intros m; reflexivity].
      * intros t k (h1 & h2 & [_ J] & [Ht H1] & l' & Ea' & H2); exists s, (heap_update h l (eval_expr s e)).
        pose proof (conj Ht (fun m => eq_refl) : same s h t h) as Hs.
        rewrite (same_expr _ _ _ _ a Hs), Ea in Ea'; injection Ea' as <-.
        split; [econstructor; eassumption |split; [exact Ht |]].
        intros m; rewrite J; unfold heap_override; rewrite H1, H2, (same_expr _ _ _ _ e Hs); unfold without, heap_update, empty_heap.
        destruct (Pos.eq_dec m l); reflexivity.
    + eapply SeqConsequence; [|apply SeqFence |intros t k H; exists s, h; split; [constructor |exact H]]. intros t k H; exact H.
  - apply SeqSequence with (M := hexists (fun z : {z : stack * heap | run c1 s h (fst z) (snd z)} =>
      same (fst (proj1_sig z)) (snd (proj1_sig z)))).
    + eapply SeqConsequence; [intros t k H; exact H |apply IH1; intros F; apply Hok; constructor; exact F |].
      intros t k (t0 & k0 & R & H); exists (exist _ (t0, k0) R); exact H.
    + apply SeqExists; intros [[t0 k0] R]; cbn in R |- *.
      eapply SeqConsequence; [intros t k H; exact H |apply IH2; intros F; apply Hok; eapply FaultSecond; eassumption |].
      intros t k (t1 & k1 & R1 & H); exists t1, k1; split; [econstructor; eassumption |exact H].
  - apply SeqChoice; (eapply SeqConsequence; [intros t k H; exact H |first [apply IH1 |apply IH2]; intros F; apply Hok |]).
    + constructor; exact F.
    + intros t k (t0 & k0 & R & H); exists t0, k0; split; [constructor; exact R |exact H].
    + apply FaultRight; exact F.
    + intros t k (t0 & k0 & R & H); exists t0, k0; split; [apply RunRight; exact R |exact H].
  - set (Inv := hexists (fun z : {z : stack * heap | run (S.Loop c) s h (fst z) (snd z)} =>
      same (fst (proj1_sig z)) (snd (proj1_sig z)))).
    eapply SeqConsequence; [|apply (SeqLoop Inv) |].
    + intros t k H; exists (exist _ (s, h) (RunLoopDone c s h)); exact H.
    + apply SeqExists; intros [[t0 k0] R]; cbn in R |- *.
      eapply SeqConsequence; [intros t k H; exact H |apply IH; intros F; apply Hok; eapply fault_loop_snoc; eassumption |].
      intros t k (t1 & k1 & R1 & H); exists (exist _ (t1, k1) (run_loop_snoc _ _ _ _ _ _ _ R R1)); exact H.
    + intros t k [[[t0 k0] R] H]; exists t0, k0; split; [exact R |exact H].
Qed.

Theorem seq_complete P c Q : extensional Q -> seq_valid P c Q -> seq_derivation P c Q.
Proof.
  intros HQ Hv.
  eapply SeqConsequence with (P' := hexists (fun z : {z : stack * heap | P (fst z) (snd z)} =>
    same (fst (proj1_sig z)) (snd (proj1_sig z)))) (Q' := Q).
  - intros s h HP; exists (exist _ (s, h) HP); apply same_refl.
  - apply SeqExists; intros [[s h] HP]; cbn in HP |- *. destruct (Hv _ _ HP) as [Hok HR].
    eapply SeqConsequence; [intros t k H; exact H |apply reached_derivable, Hok |].
    intros t k (t0 & k0 & R & H); exact (HQ _ _ _ _ H (HR _ _ R)).
  - intros s h H; exact H.
Qed.

(** ** A few laws used in proofs *)
Lemma joined_comm a b h : joined a b h -> joined b a h.
Proof.
  intros [D J]; split; [intros l; destruct (D l); auto |]. intros l; rewrite J; unfold heap_override.
  destruct (D l) as [E | E]; rewrite E; [destruct (b l) |destruct (a l)]; reflexivity.
Qed.
Lemma hstar_comm P Q s h : hstar P Q s h -> hstar Q P s h.
Proof. intros (a & b & J & HP & HQ); exists b, a; split; [apply joined_comm, J |auto]. Qed.

Lemma hstar_hemp P s h : extensional P -> hstar P hemp s h <-> P s h.
Proof.
  intros HP; split.
  - intros (a & b & [_ J] & Ha & Hb); refine (HP _ _ _ _ (conj (fun _ => eq_refl) _) Ha).
    intros l; rewrite J; unfold heap_override; rewrite Hb; reflexivity.
  - intros H; exists h, empty_heap; split; [split; [auto |reflexivity] |split; [exact H |intros l; reflexivity]].
Qed.

Lemma hcell_extensional a e : extensional (hcell a e).
Proof.
  intros s h t k H (l & Ea & Hs); exists l; rewrite !(same_expr _ _ _ _ _ H); split; [exact Ea |].
  intros m; rewrite (proj2 H); apply Hs.
Qed.

Lemma seq_weaken P P' c Q : seq_derivation P' c Q -> hentails P P' -> seq_derivation P c Q.
Proof. intros H E; eapply SeqConsequence; [exact E |exact H |intros s h HQ; exact HQ]. Qed.

(** The frame rule for a fact about registers. *)
Lemma seq_pure_frame P c Q (R : stack -> Prop) : seq_derivation P c Q -> extensional P -> extensional Q ->
  independent (S.modifies c) (fun s _ => R s) ->
  seq_derivation (fun s h => P s h /\ R s) c (fun s h => Q s h /\ R s).
Proof.
  intros H EP EQ HR. eapply SeqConsequence; [|apply (SeqFrame _ _ _ (fun s h => hemp s h /\ R s) H) |].
  - intros s h [HP Hs]. apply (hstar_hemp P s h EP), hstar_comm in HP.
    destruct HP as (a & b & J & Ha & Hb); exists a, b; auto.
  - intros s t h E [He Hs]; split; [exact He |exact (HR s t h E Hs)].
  - intros s h (a & b & J & [Ha Hs] & Hb); split; [|exact Hs]. apply (hstar_hemp Q s h EQ), hstar_comm; exists a, b; auto.
Qed.
