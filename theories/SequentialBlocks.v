From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing OperationalSemantics ProgramSteps
  Assertions AssertionSemantics PersistentAssertions Specifications TemporalSafety
  InvariantFragment PrivateOwnership OwnershipProtocol OwnedSafety SpatialExchange
  BufferedPoolCandidate BufferedPoolAdequacy
  AtomicBlocks BlockPoolSafety BlockPoolRules BlockPoolCalculus SequentialLogic.
Import ListNotations.

(** Inside a locked block, buffers cannot be observed: the block does exactly
    what its body does on the sequential machine. *)
Definition block_code (i : processor) (c : S.command) : C.command := C.of_sequential (EVal (Z.pos i)) c.
Definition sequential_block (i : processor) (c : S.command) : C.command := block i (block_code i c).

(** The heap as the block's own processor sees it. *)
Definition visible (h : heap) (b : write_buffer) : heap :=
  fun loc => match buffer_lookup b loc with Some v => Some v | None => h loc end.
Definition sees (a : solo) (g : heap) : Prop := forall loc, g loc = visible (solo_heap a) (solo_buffer a) loc.

Fixpoint erase (c : C.command) : S.command :=
  match c with
  | C.Prim (C.Common p) _ => S.Prim p
  | C.Prim _ _ | C.Parallel _ _ => S.Prim S.Skip
  | C.Seq c1 c2 => S.Seq (erase c1) (erase c2)
  | C.Choice c1 c2 => S.Choice (erase c1) (erase c2)
  | C.Loop body => S.Loop (erase body)
  end.

Lemma erase_block_code i c : erase (block_code i c) = c.
Proof. unfold block_code; induction c; cbn; congruence. Qed.
Lemma block_code_body i c : solo_body i (block_code i c).
Proof. unfold block_code; induction c as [[] | | |]; cbn; auto. Qed.

Lemma sees_read a g v : sees a g -> solo_read (solo_heap a) (solo_buffer a) v = heap_read g v.
Proof. intros H; destruct v; try reflexivity. symmetry; apply H. Qed.

Lemma buffer_lookup_snoc b loc v k : buffer_lookup (b ++ [(loc, v)]) k =
  if Pos.eq_dec k loc then Some v else buffer_lookup b k.
Proof.
  induction b as [|[l w] b IH]; cbn; [reflexivity |]. rewrite IH.
  destruct (Pos.eq_dec k loc); reflexivity.
Qed.

(** One step of the block, a flush included, is at most one sequential step. *)
Lemma solo_step_sequential c a c' b : solo_step c a c' b -> forall g, sees a g -> exists g', sees b g' /\
  (forall t k, run (erase c') (solo_stack b) g' t k -> run (erase c) (solo_stack a) g t k) /\
  (fault (erase c') (solo_stack b) g' -> fault (erase c) (solo_stack a) g).
Proof.
  induction 1; intros g Hg; cbn [erase].
  - destruct H; cbn in *;
      try (exists g; split; [exact Hg |split; [intros t k R; inversion R; subst; constructor; assumption |intros F; inversion F]]).
    + exists g; split; [exact Hg |split; [|intros F; inversion F]]. intros t k R; inversion R; subst; constructor.
      rewrite <- (sees_read _ _ _ Hg); exact H.
    + exists (heap_update g loc (eval_expr s rhs)); split; [|split; [|intros F; inversion F]].
      * intros l; unfold visible, heap_update; cbn. rewrite buffer_lookup_snoc.
        destruct (Pos.eq_dec l loc); [reflexivity |apply Hg].
      * intros t k R; inversion R; subst. econstructor; [exact H |].
        rewrite <- H0; symmetry; exact (sees_read _ _ (Z.pos loc) Hg).
  - exists g; split; [|split; auto]. intros l; rewrite Hg; unfold visible, heap_update; cbn.
    destruct (buffer_lookup b l); [reflexivity |]. destruct (Pos.eq_dec l loc); reflexivity.
  - destruct (IHsolo_step g Hg) as (g' & Hg' & HR & HF); exists g'; split; [exact Hg' |split].
    + intros t k R; inversion R; subst; econstructor; [apply HR |]; eassumption.
    + intros F; inversion F; subst; [apply FaultFirst; auto |eapply FaultSecond; [apply HR |]; eassumption].
  - exists g; split; [exact Hg |split; [intros t k R; econstructor; [constructor |exact R] |]].
    intros F; eapply FaultSecond; [constructor |exact F].
  - exists g; split; [exact Hg |split; [intros; apply RunLeft; assumption |intros; apply FaultLeft; assumption]].
  - exists g; split; [exact Hg |split; [intros; apply RunRight; assumption |intros; apply FaultRight; assumption]].
  - exists g; split; [exact Hg |split].
    + intros t k R; inversion R as [| | | | | | | |c1 c2 s1 h1 t1 k1 R1|c1 c2 s1 h1 t1 k1 R1| |]; subst;
        inversion R1; subst; [constructor |econstructor; eassumption].
    + intros F; inversion F as [| | | | |c1 c2 s1 h1 F1|c1 c2 s1 h1 F1| |]; subst; inversion F1; subst;
        [constructor; assumption |eapply FaultLoopLater; eassumption].
Qed.

Lemma solo_steps_sequential c a c' b : solo_steps c a c' b -> forall g, sees a g -> exists g', sees b g' /\
  (forall t k, run (erase c') (solo_stack b) g' t k -> run (erase c) (solo_stack a) g t k) /\
  (fault (erase c') (solo_stack b) g' -> fault (erase c) (solo_stack a) g).
Proof.
  induction 1; intros g Hg; [exists g; auto |].
  destruct (solo_step_sequential _ _ _ _ H g Hg) as (g1 & H1 & R1 & F1).
  destruct (IHsolo_steps g1 H1) as (g2 & H2 & R2 & F2). exists g2; auto.
Qed.

Lemma solo_abort_sequential c a : solo_abort c a -> forall g, sees a g -> fault (erase c) (solo_stack a) g.
Proof.
  induction 1; intros g Hg; cbn [erase]; [|constructor; auto].
  destruct H; constructor; try assumption; rewrite <- (sees_read _ _ _ Hg); assumption.
Qed.

Lemma solo_steps_trans c a c' b c'' d : solo_steps c a c' b -> solo_steps c' b c'' d -> solo_steps c a c'' d.
Proof. induction 1; intros; [assumption |econstructor; eauto]. Qed.
Lemma solo_steps_seq c a c' b next : solo_steps c a c' b -> solo_steps (C.Seq c next) a (C.Seq c' next) b.
Proof. induction 1; econstructor; [constructor; eassumption |assumption]. Qed.
Lemma solo_steps_one c a c' b : solo_step c a c' b -> solo_steps c a c' b.
Proof. intros; econstructor; [eassumption |constructor]. Qed.

(** Conversely, flush each write at once and the block keeps step. *)
Lemma run_solo i c s h t k : run c s h t k ->
  exists annotation, solo_steps (block_code i c) (Solo s h []) (C.skip annotation) (Solo t k []).
Proof.
  unfold block_code; induction 1; cbn [C.of_sequential];
    try (exists (EVal 1%Z); apply solo_steps_one; constructor; constructor; assumption).
  - exists (EVal (Z.pos i)); constructor.
  - exists (EVal 1%Z); eapply SoloMore; [constructor; econstructor; [exact H |exact H0] |].
    apply solo_steps_one; cbn [app]; apply SoloFlush.
  - destruct IHrun1 as [x1 R1], IHrun2 as [x2 R2]; exists x2.
    eapply solo_steps_trans; [apply solo_steps_seq, R1 |eapply SoloMore; [apply SoloSeqDone |exact R2]].
  - destruct IHrun as [x R]; exists x; eapply SoloMore; [apply SoloChoiceLeft |exact R].
  - destruct IHrun as [x R]; exists x; eapply SoloMore; [apply SoloChoiceRight |exact R].
  - exists (EVal 1%Z); eapply SoloMore; [apply SoloLoop |apply solo_steps_one, SoloChoiceLeft].
  - destruct IHrun1 as [x1 R1], IHrun2 as [x2 R2]; exists x2.
    eapply SoloMore; [apply SoloLoop |eapply SoloMore; [apply SoloChoiceRight |]].
    eapply solo_steps_trans; [apply solo_steps_seq, R1 |eapply SoloMore; [apply SoloSeqDone |exact R2]].
Qed.

Lemma fault_solo i c s h : fault c s h ->
  exists r u, solo_steps (block_code i c) (Solo s h []) r u /\ solo_abort r u.
Proof.
  unfold block_code; induction 1; cbn [C.of_sequential];
    try (eexists _, _; split; [constructor |constructor; constructor; assumption]; fail).
  - destruct IHfault as (r & u & R & A); eexists _, _; split; [apply solo_steps_seq, R |constructor; exact A].
  - destruct (run_solo i _ _ _ _ _ H) as [x R1], IHfault as (r & u & R & A); exists r, u; split; [|exact A].
    eapply solo_steps_trans; [apply solo_steps_seq, R1 |eapply SoloMore; [apply SoloSeqDone |exact R]].
  - destruct IHfault as (r & u & R & A); exists r, u; split; [eapply SoloMore; [apply SoloChoiceLeft |exact R] |exact A].
  - destruct IHfault as (r & u & R & A); exists r, u; split; [eapply SoloMore; [apply SoloChoiceRight |exact R] |exact A].
  - destruct IHfault as (r & u & R & A); eexists _, _; split; [|constructor; exact A].
    eapply SoloMore; [apply SoloLoop |eapply SoloMore; [apply SoloChoiceRight |apply solo_steps_seq, R]].
  - destruct (run_solo i _ _ _ _ _ H) as [x R1], IHfault as (r & u & R & A); exists r, u; split; [|exact A].
    eapply SoloMore; [apply SoloLoop |eapply SoloMore; [apply SoloChoiceRight |]].
    eapply solo_steps_trans; [apply solo_steps_seq, R1 |eapply SoloMore; [apply SoloSeqDone |exact R]].
Qed.

(** ** A locked block is a sequential program *)
Definition block_ready active i m : Prop := active i /\ buffers m i = [] /\ lock_free m.
(** The end of a block: a new heap, and nobody's buffer has moved. *)
Definition block_result (m : memory) (u : stack) (h : heap) (t : stack) (m' : memory) : Prop :=
  same u h t (shared_heap m') /\ (forall j, buffers m' j = buffers m j) /\ lock_free m'.

Theorem block_run_sequential active i c s m t m' : block_ready active i m ->
  block_run active i (block_code i c) s m t m' <->
  exists u h, run c s (shared_heap m) u h /\ block_result m u h t m'.
Proof.
  intros (Hi & He & Hf); split.
  - intros (_ & _ & _ & x & u & h & R & Ht & Hh & Hb & Hf').
    destruct (solo_steps_sequential _ _ _ _ R (shared_heap m) (fun _ => eq_refl)) as (g & Hg & HR & _).
    rewrite erase_block_code in HR; cbn in HR.
    exists u, g; split; [apply HR; constructor |split; [split; [exact Ht |] |auto]].
    intros l; rewrite Hh; symmetry; apply Hg.
  - intros (u & h & R & [Ht Hh] & Hb & Hf'). destruct (run_solo i _ _ _ _ _ R) as [x R'].
    split; [exact Hi |split; [exact He |split; [exact Hf |exists x, u, h; auto]]].
Qed.

Theorem block_fault_sequential active i c s m : block_ready active i m ->
  block_fault active i (block_code i c) s m <-> fault c s (shared_heap m).
Proof.
  intros (Hi & He & Hf); split.
  - intros (_ & _ & _ & r & u & R & A).
    destruct (solo_steps_sequential _ _ _ _ R (shared_heap m) (fun _ => eq_refl)) as (g & Hg & _ & HF).
    rewrite erase_block_code in HF; exact (HF (solo_abort_sequential _ _ A _ Hg)).
  - intros F; split; [exact Hi |split; [exact He |split; [exact Hf |apply fault_solo, F]]].
Qed.

(** What a sequential proof says about a block. *)
Corollary block_from_sequential active i P c Q s m : seq_derivation P c Q -> P s (shared_heap m) ->
  ~ block_fault active i (block_code i c) s m /\
  forall t m', block_run active i (block_code i c) s m t m' -> exists u h, Q u h /\ block_result m u h t m'.
Proof.
  intros H HP; destruct (seq_sound _ _ _ H _ _ HP) as [Hok HR]; split.
  - intros F; pose proof F as (Hi & He & Hf & _). apply Hok, (block_fault_sequential active i); [split |]; auto.
  - intros t m' R; pose proof R as (Hi & He & Hf & _).
    apply block_run_sequential in R; [|split; auto]. destruct R as (u & h & R & Hres); eauto.
Qed.

(** ** The block rule *)
Definition splits_again active J i Q (local : resource active) pool whole : heap_assertion :=
  fun u h => forall t whole', block_result whole u h t whole' ->
    exists local' pool', memory_spatial pool' (resource_memory active local') whole' /\
      persistent_full_satisfies active t pool' J /\ persistent_models active t local' Q /\
      buffered_update active (AcquireAction i) local pool local' pool'.

(** The semantic premise, with buffered execution gone from the proof of the
    body. For each way the block may start, there is one sequential triple. Its
    postcondition keeps the premise's own obligation: the final heap, with the
    buffers unchanged, splits into [J] and [Q], no address is new, and the
    actor's is the only mark added. *)
Theorem block_premise_sequential active J P i c Q :
  block_premise active J P i (block_code i c) Q <->
  forall s (local : resource active) pool whole,
    persistent_models active s local P -> persistent_full_satisfies active s pool J ->
    memory_spatial pool (resource_memory active local) whole -> block_ready active i whole ->
    seq_derivation (same s (shared_heap whole)) c (splits_again active J i Q local pool whole).
Proof.
  split.
  - intros [_ H] s local pool whole HP HJ Hsp Hready. destruct (H s local pool whole HP HJ Hsp (proj2 (proj2 Hready))) as [Hok HR].
    eapply SeqConsequence; [intros t k E; exact E |apply reached_derivable |].
    + intros F; apply Hok, block_fault_sequential; assumption.
    + intros t k (u & h & R & Es & Eh) v m ((Ev & Em) & Hb & Hf).
      apply HR, block_run_sequential; [exact Hready |]. exists u, h; split; [exact R |split; [split |auto]].
      * intros x; rewrite Ev; apply Es.
      * intros l; rewrite Em; apply Eh.
  - intros H; split; [apply block_code_body |]. intros s local pool whole HP HJ Hsp Hf; split.
    + intros F; pose proof F as (Hi & He & _).
      exact (proj1 (block_from_sequential active i _ _ _ s whole (H _ _ _ _ HP HJ Hsp (conj Hi (conj He Hf))) (same_refl _ _)) F).
    + intros t whole' R; pose proof R as (Hi & He & _).
      destruct (proj2 (block_from_sequential active i _ _ _ s whole (H _ _ _ _ HP HJ Hsp (conj Hi (conj He Hf))) (same_refl _ _)) _ _ R)
        as (u & h & HQ & Hres); exact (HQ _ _ Hres).
Qed.

(** ** Ordinary assertions *)
(** Read an assertion as one about a heap: nothing is buffered, all is marked. *)
Definition settled active (p : A.assertion) : heap_assertion := fun s h =>
  exists m, (forall l, shared_heap m l = h l) /\ (forall i, buffers m i = []) /\ lock_free m /\
    persistent_full_satisfies active s m p.

Lemma run_domain c s h t k : run c s h t k -> forall l, h l = None -> k l = None.
Proof.
  induction 1; intros x0 Hm; auto. unfold heap_update; destruct (Pos.eq_dec x0 l) as [-> |]; [congruence |exact Hm].
Qed.

Lemma empty_domain m : (forall i, buffers m i = []) -> forall l, memory_domain m l -> shared_heap m l <> None.
Proof. intros Hb l [[v Hv] |[i [v Hv]]]; [congruence |rewrite Hb in Hv; contradiction]. Qed.

Lemma spatial_whole_equiv a b c d : memory_spatial a b c -> memory_equiv d c -> memory_spatial a b d.
Proof.
  intros [Hc [Hh [Hb Hk]]] (Eh & Eb & Ek). split; [exact Hc |]. split; [intros l; rewrite Eh; apply Hh |].
  split; [intros j; rewrite Eb; apply Hb |intros j; rewrite Ek; apply Hk].
Qed.

Lemma settled_extensional active Q : extensional (settled active Q).
Proof.
  intros s h t k [Es Eh] (m & Mh & B & F & H).
  exists m; split; [intros l; rewrite Eh; auto |split; [exact B |split; [exact F |]]].
  eapply persistent_full_agrees; [|exact H]. intros x _; symmetry; apply Es.
Qed.

(** Survival of a change of owner: the memory is the same, and only the new
    holder's writes are all accounted for. *)
Definition transferable active actor I : Prop := forall s (r target : resource active),
  resource_memory active r = resource_memory active target ->
  (forall i, complete (proj1_sig target) i <-> i = actor) ->
  persistent_models active s r I -> persistent_models active s target I.

Lemma invariant_fragment_transferable active actor I : invariant_fragment I -> transferable active actor I.
Proof.
  intros HI s r target E Hmarks; apply (invariant_fragment_remark I HI); [exact E |].
  exists actor; apply Hmarks; reflexivity.
Qed.

(** When the block can start, nothing is buffered. *)
Definition empty_at_entry active J P i : Prop := forall s m,
  persistent_full_satisfies active s m (A.Spatial J P) -> block_ready active i m -> forall j, buffers m j = [].

Lemma invariant_fragment_empty active J P i : invariant_fragment J -> invariant_fragment P -> empty_at_entry active J P i.
Proof.
  intros FJ FP s m (r & Er & Hr) _.
  destruct (invariant_fragment_shape _ (InvariantSpatial _ _ FJ FP) _ _ _ Hr) as [Hb _].
  unfold resource_memory in Hb; rewrite Er in Hb; exact Hb.
Qed.

Theorem block_ordinary_premise active J P i c Q :
  empty_at_entry active J P i -> transferable active i Q ->
  seq_derivation (settled active (A.Spatial J P)) c (settled active (A.Spatial J Q)) ->
  block_premise active J P i (block_code i c) Q.
Proof.
  intros Entry T H; apply block_premise_sequential.
  intros s local pool whole HP HJ Hsp Ready.
  pose proof (pool_join _ _ _ _ _ _ _ Hsp HJ HP) as Hw0.
  pose proof (Entry s whole Hw0 Ready) as Hb. destruct Ready as (Hi & He & Hf).
  assert (Hstart : settled active (A.Spatial J P) s (shared_heap whole)) by (exists whole; auto).
  destruct (seq_sound _ _ _ H _ _ Hstart) as [Hok HR].
  eapply SeqConsequence; [intros t k E; exact E |apply reached_derivable, Hok |].
  intros t k (t0 & k0 & R & Es & Eh) v whole' ((Ev & Em) & Hb' & Hf').
  destruct (HR _ _ R) as (m & Mh & Mb & Mf & HM). destruct (pool_split _ _ _ _ _ HM) as (pool' & rest & Hsp' & HJ' & HQ').
  assert (Hag : forall xs, agrees xs t0 v) by (intros xs x _; rewrite Ev, Es; reflexivity).
  assert (Hw : memory_spatial pool' (resource_memory active rest) whole').
  { destruct Hsp' as [Hc (Hh & Hbs & Hk)]; split; [exact Hc |split; [|split]].
    - intros l; rewrite Em, Eh, <- Mh; apply Hh.
    - intros j; rewrite Hb', Hb, <- (Mb j); apply Hbs.
    - intros j; split; [intros B; exfalso; exact (Hf' j B) |intros B; exfalso; apply (Mf j), Hk, B]. }
  exists (remark_resource active rest (fun j => j = i) (fun j E => eq_ind_r active Hi E) (ex_intro _ i eq_refl)), pool'.
  split; [exact Hw |split; [|split]].
  - eapply persistent_full_agrees; [apply Hag |exact HJ'].
  - apply (proj1 (future_satisfies_agrees _ _ Q t0 v (Hag _) _)).
    eapply (T t0 rest); [reflexivity |intros j; reflexivity |exact HQ'].
  - constructor; [|intros j ->; right; reflexivity].
    intros l Hl. apply (spatial_merge_domain _ _ _ (proj2 Hsp)).
    assert (Hd : memory_domain whole' l) by (apply (spatial_merge_domain _ _ _ (proj2 Hw)); exact Hl).
    left. unfold heap_domain. destruct (shared_heap whole l) as [w |] eqn:E; [exists w; reflexivity |].
    exfalso; refine (empty_domain whole' _ l Hd _); [intros j; rewrite Hb'; apply Hb |].
    rewrite Em, Eh; exact (run_domain _ _ _ _ _ R _ E).
Qed.

(** With assertions about memory only, a block is verified as in the
    textbook: prove [{J * P} c {J * Q}] in sequential separation logic. *)
Theorem block_ordinary active J P i c Q :
  invariant_fragment J -> invariant_fragment P -> invariant_fragment Q ->
  seq_derivation (settled active (A.Spatial J P)) c (settled active (A.Spatial J Q)) ->
  block_derivation active J P (sequential_block i c) Q.
Proof.
  intros FJ FP FQ H; apply BlockAtomic, block_ordinary_premise;
    [apply invariant_fragment_empty |apply invariant_fragment_transferable |]; assumption.
Qed.

(** Nothing weaker than the premise would do: a true specification of a
    single block already implies it. *)
Theorem block_premise_necessary active J P i c Q :
  block_valid active J P (sequential_block i c) Q ->
  block_premise active J P i (block_code i c) Q.
Proof.
  intros [_ H]; split; [apply block_code_body |].
  intros s local pool whole HP HJ S F.
  pose proof (buffered_empty_frame_intro _ _ _ _ _ _ HJ S F) as Env.
  specialize (H s local HP 2).
  destruct (proj2 (H local (GeneralizedRefl _ _)) _ _ _ Env) as [A [R _]].
  split; [intros Bad; apply A; apply BlockFault; exact Bad |].
  intros t m B. destruct (R _ _ t m (BlockRun _ _ _ _ _ _ _ B)) as (l & p & E & U & T).
  destruct (buffered_empty_frame_elim _ _ _ _ _ _ E) as [Sp [_ J']].
  exists l,p; split; [exact Sp |split; [exact J' |split; [|exact U]]].
  eapply (block_safe_terminal active J 0 halt); [exact T |eexists; reflexivity].
Qed.

Lemma block_ordinary_complete (active : processor_domain) J P i c Q : active i ->
  block_premise active J P i (block_code i c) Q ->
  seq_derivation (settled active (A.Spatial J P)) c (settled active (A.Spatial J Q)).
Proof.
  intros Hi [_ HB]. apply seq_complete; [apply settled_extensional |].
  intros s h (m & Mh & Mb & Mf & HM).
  destruct (pool_split _ _ _ _ _ HM) as (pool & r & Sp & HJ & HP).
  set (n := Memory h empty_buffers no_blocked).
  assert (Sn : memory_spatial pool (resource_memory active r) n).
  { eapply spatial_whole_equiv; [exact Sp |].
    split; [intros l; symmetry; apply Mh |split; [intros j; symmetry; apply Mb |]].
    intros j; split; [intros [] |apply Mf]. }
  assert (Ready : block_ready active i n) by (split; [exact Hi |split; [reflexivity |intros j []]]).
  destruct (HB _ _ _ _ HP HJ Sn (proj2 (proj2 Ready))) as [F R].
  split; [intros A; apply F; apply (block_fault_sequential _ _ _ _ _ Ready); exact A |].
  intros t k H. set (out := Memory k empty_buffers no_blocked).
  assert (Hr : block_run active i (block_code i c) s n t out).
  { apply (block_run_sequential _ _ _ _ _ _ _ Ready); exists t,k; split; [exact H |].
    split; [apply same_refl |split; [reflexivity |intros j []]]. }
  destruct (R _ _ Hr) as (a & b & S & J' & Q' & _).
  exists out; split; [reflexivity |split; [reflexivity |split; [intros j [] |]]].
  exact (pool_join _ _ _ _ _ _ _ S J' Q').
Qed.

(** So the sequential proof exists exactly when the block is derivable. *)
Theorem block_ordinary_exact active J P i c Q : active i -> empty_at_entry active J P i -> transferable active i Q ->
  seq_derivation (settled active (A.Spatial J P)) c (settled active (A.Spatial J Q)) <->
  block_derivation active J P (sequential_block i c) Q.
Proof.
  intros Hi E T; split; intros D.
  - apply BlockAtomic, block_ordinary_premise; assumption.
  - apply (block_ordinary_complete _ _ _ i); [exact Hi |apply block_premise_necessary, block_calculus_sound, D].
Qed.

(** [settled] turns each ordinary connective into its heap counterpart. *)
Lemma settled_emp active s h : settled active A.Emp s h <-> hemp s h.
Proof.
  split.
  - intros (m & Mh & _ & _ & r & Er & Hr & _) l. cbn in Hr; rewrite Er in Hr; rewrite <- Mh; apply Hr.
  - intros H; exists empty_memory; split; [intros l; symmetry; apply H |].
    split; [reflexivity |split; [intros i [] |apply protocol_empty_satisfies]].
Qed.

Lemma settled_cell active a e : (exists o, active o) -> forall s h,
  settled active (writer_points_to a e) s h <-> hcell a e s h.
Proof.
  intros (o & Ho) s h; split.
  - intros (m & Mh & _ & _ & r & Er & Hr). destruct (writer_points_to_shape _ _ _ _ _ Hr) as (l & p & Ea & _ & Hh & _).
    exists l; split; [exact Ea |]. intros k; rewrite <- Mh, <- Hh; unfold resource_memory; rewrite Er; reflexivity.
  - intros (l & Ea & Hs); exists (Memory h empty_buffers no_blocked).
    split; [reflexivity |split; [reflexivity |split; [intros i [] |]]].
    assert (Hwf : generalized_well_formed active (Generalized (Memory h empty_buffers no_blocked) active)).
    { split; [split; [intros i [] |reflexivity] |split; [auto |intros Hn; exfalso; exact (Hn o Ho)]]. }
    exists (exist _ _ Hwf); split; [reflexivity |].
    eapply writer_points_to_from_shape; [exact Ea |exact Ho |exact Hs |reflexivity |intros i [] |exact Ho].
Qed.

Lemma settled_star active P Q s h :
  settled active (A.Spatial P Q) s h <-> hstar (settled active P) (settled active Q) s h.
Proof.
  split.
  - intros (m & Mh & Mb & Mf & HM).
    destruct (full_spatial_elim _ _ _ _ _ HM) as (a & b & Sp & Ha & Hb).
    destruct (spatial_free_parts _ _ _ Sp Mf) as [Fa Fb].
    assert (Ba : forall j, buffers a j = []) by (intro j; exact (proj1 (spatial_empty_buffer_parts _ _ _ j Sp (Mb j)))).
    assert (Bb : forall j, buffers b j = []) by (intro j; exact (proj2 (spatial_empty_buffer_parts _ _ _ j Sp (Mb j)))).
    destruct Sp as [[D _] [Hh _]]. exists (shared_heap a), (shared_heap b); split; [split |split].
    + intros l; destruct (shared_heap a l) eqn:El; [|auto].
      destruct (shared_heap b l) eqn:Er; [|auto]. exfalso; apply (D l); left; eexists; eassumption.
    + intros l; rewrite <- Mh; apply Hh.
    + exists a; auto.
    + exists b; auto.
  - intros (h1 & h2 & [D J] & (m1 & H1 & B1 & F1 & HP) & (m2 & H2 & B2 & F2 & r & Er & Hr)).
    set (m := Memory h empty_buffers no_blocked). assert (Hsp : memory_spatial m1 (resource_memory active r) m).
    { unfold resource_memory; rewrite Er; cbn [underlying]. split; [split |split; [|split]].
      - intros l Hl1 Hl2. apply (empty_domain _ B1) in Hl1; apply (empty_domain _ B2) in Hl2.
        rewrite H1 in Hl1; rewrite H2 in Hl2; destruct (D l); contradiction.
      - intros i Hi; exfalso; exact (F1 i Hi).
      - intros l; cbn; rewrite J; unfold heap_override; rewrite H1, H2; reflexivity.
      - intros i; rewrite B1, B2; constructor.
      - intros i; cbn; unfold no_blocked; split; [contradiction |intros [B |B]; [exact (F1 i B) |exact (F2 i B)]]. }
    exists m; split; [reflexivity |split; [reflexivity |split; [intros i [] |]]].
    exact (pool_join _ _ _ _ _ _ _ Hsp HP Hr).
Qed.

Lemma settled_or active P Q s h : settled active (A.Or P Q) s h <-> settled active P s h \/ settled active Q s h.
Proof.
  split.
  - intros (m & Mh & Mb & Mf & r & Er & [H |H]); [left |right]; exists m; repeat (split; [assumption |]); exists r; auto.
  - intros [(m & Mh & Mb & Mf & r & Er & H) |(m & Mh & Mb & Mf & r & Er & H)]; exists m; repeat (split; [assumption |]);
      exists r; split; [exact Er |left; exact H |exact Er |right; exact H].
Qed.

Lemma settled_guard active b P s h : settled active (A.And (A.Pure b) P) s h <-> hguard b (settled active P) s h.
Proof.
  split.
  - intros (m & Mh & Mb & Mf & r & Er & Hb & H); split; [exact Hb |exists m; repeat (split; [assumption |]); exists r; auto].
  - intros [Hb (m & Mh & Mb & Mf & r & Er & H)]; exists m; repeat (split; [assumption |]); exists r; split; [exact Er |split; [exact Hb |exact H]].
Qed.

Lemma settled_exists active x P s h : settled active (A.Exists x P) s h <-> exists v, settled active P (update s x v) h.
Proof.
  split.
  - intros (m & Mh & Mb & Mf & r & Er & v & H); exists v, m; repeat (split; [assumption |]); exists r; auto.
  - intros (v & m & Mh & Mb & Mf & r & Er & H); exists m; repeat (split; [assumption |]); exists r; split; [exact Er |exists v; exact H].
Qed.
