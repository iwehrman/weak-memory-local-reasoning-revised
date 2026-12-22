From Stdlib Require Import List Lia ZArith.
From WMLR Require Import Expressions Languages Machine Specifications GeneralizedFlushing
  OperationalSemantics ProgramSteps Safety AtomicBlocks.
Import ListNotations.

(** Every execution of the machine in which LOCK...UNLOCK occurs only as a
    block is matched by one in which each block is a single transition.
    This file is about the machine alone; it mentions no assertion. *)
Definition same_state (s : stack) m (s0 : stack) m0 : Prop :=
  (forall x, s x = s0 x) /\ (forall loc, shared_heap m loc = shared_heap m0 loc) /\
  (forall j, buffers m j = buffers m0 j).

Inductive context :=
| CHole
| CSeq (k : context) (second : C.command)
| CLeft (k : context) (rhs : C.command)
| CRight (lhs : C.command) (k : context).

Fixpoint plug (k : context) (c : C.command) : C.command :=
  match k with
  | CHole => c
  | CSeq k second => C.Seq (plug k c) second
  | CLeft k rhs => C.Parallel (plug k c) rhs
  | CRight lhs k => C.Parallel lhs (plug k c)
  end.

Lemma plug_not_skip k c annotation : (forall a, c <> C.skip a) -> plug k c <> C.skip annotation.
Proof. destruct k; cbn; intros H; [apply H |discriminate..]. Qed.

Inductive context_step active : program_action -> context -> state -> context -> state -> Prop :=
| ContextSeq action k k' second a b : context_step active action k a k' b ->
    context_step active action (CSeq k second) a (CSeq k' second) b
| ContextLeft action k k' rhs a b : context_step active action k a k' b ->
    context_step active action (CLeft k rhs) a (CLeft k' rhs) b
| ContextLeftSibling action k rhs rhs' a b : program_step active action rhs a rhs' b ->
    context_step active action (CLeft k rhs) a (CLeft k rhs') b
| ContextLeftDone k annotation a : context_step active OrdinaryAction (CLeft k (C.skip annotation)) a k a
| ContextRight action k k' lhs a b : context_step active action k a k' b ->
    context_step active action (CRight lhs k) a (CRight lhs k') b
| ContextRightSibling action k lhs lhs' a b : program_step active action lhs a lhs' b ->
    context_step active action (CRight lhs k) a (CRight lhs' k) b
| ContextRightDone k annotation a : context_step active OrdinaryAction (CRight (C.skip annotation) k) a k a.

Lemma plug_step active action k c a d b : (forall x, c <> C.skip x) ->
  program_step active action (plug k c) a d b ->
  (exists c', program_step active action c a c' b /\ d = plug k c') \/
  (exists k', context_step active action k a k' b /\ d = plug k' c).
Proof.
  intros Hc; revert d; induction k; cbn; intros d Hstep; [left; eauto |..]; inversion Hstep; subst;
    try (exfalso; eapply plug_not_skip; [exact Hc |symmetry; eassumption]);
    try (exfalso; eapply plug_not_skip; [exact Hc |eassumption]);
    try solve [right; eexists; split; [econstructor; eassumption |reflexivity]];
    try (match goal with H : program_step _ _ (plug _ _) _ _ _ |- _ =>
      destruct (IHk _ H) as [(c' & Hs & ->) |(k' & Hs & ->)] end;
      [left; exists c'; auto |right; eexists; split; [econstructor; exact Hs |reflexivity]]).
Qed.

(** Steps of a thread that never uses the lock holder's processor. *)
Record sibling_view i variables (s : stack) m (s0 : stack) m0 : Prop := {
  view_stack : forall x, ~ In x variables -> s x = s0 x;
  view_buffers : forall j, j <> i -> buffers m j = buffers m0 j;
  view_heap : forall loc, shared_heap m loc = None <-> shared_heap m0 loc = None
}.

Record sibling_effect i variables (s : stack) m (s0 : stack) m0 (s' : stack) m' (s0' : stack) m0' : Prop := {
  effect_stack : forall x, In x variables -> s' x = s x /\ s0' x = s0 x;
  effect_heap : shared_heap m' = shared_heap m;
  effect_heap0 : shared_heap m0' = shared_heap m0;
  effect_blocked : blocked m' = blocked m;
  effect_blocked0 : blocked m0' = blocked m0;
  effect_buffer : buffers m' i = buffers m i;
  effect_buffer0 : buffers m0' i = buffers m0 i
}.

Lemma local_read_view i variables s m s0 m0 j address old :
  sibling_view i variables s m s0 m0 -> j <> i ->
  local_read m0 j address = Some old -> exists v, local_read m j address = Some v.
Proof.
  intros [_ Hb Hh] Hj; destruct address; cbn; try discriminate. rewrite Hb by exact Hj.
  destruct (buffer_lookup (buffers m0 j) p); [eauto |]. intros H.
  destruct (shared_heap m p) eqn:E; [eauto |]. rewrite (proj1 (Hh _) E) in H; discriminate.
Qed.

Lemma avoids_processor i p annotation s j : avoids i (C.Prim p annotation) -> p <> C.Common S.Skip ->
  eval_expr s annotation = Z.pos j -> j <> i.
Proof.
  intros H Hp E ->; destruct p as [[]| |]; cbn in H; try contradiction;
    destruct annotation; cbn in *; congruence || contradiction.
Qed.

Lemma avoids_blocked active i p annotation s m j : lock_held active m i ->
  avoids i (C.Prim p annotation) -> p <> C.Common S.Skip ->
  eval_expr s annotation = Z.pos j -> active j -> j <> i /\ blocked m j.
Proof.
  intros [_ Hk] H Hp E Hj; pose proof (avoids_processor _ _ _ _ _ H Hp E) as Hne.
  split; [exact Hne |apply Hk; auto].
Qed.

Lemma sibling_step active action c s m c' s' m' :
  program_step active action c (State s m) c' (State s' m') ->
  forall i bfv bmod s0 m0, structured c -> avoids i c -> lock_held active m i ->
  disjoint (C.modifies c) bfv -> disjoint bmod (C.fv c) -> incl bmod bfv ->
  sibling_view i bmod s m s0 m0 ->
  exists s0' m0', block_step active action c (State s0 m0) c' (State s0' m0') /\
    sibling_view i bmod s' m' s0' m0' /\ sibling_effect i bfv s m s0 m0 s' m' s0' m0'.
Proof.
  intros Hstep; remember (State s m) as a; remember (State s' m') as b.
  revert s m s' m' Heqa Heqb; induction Hstep; intros s1 m1 s1' m1' Ea Eb i0 bfv bmod s0 m0
    Hstruct Havoid Hheld Dmod Dfv Hincl Hview; subst;
    try (injection Eb as <- <-).
  - injection Ea as -> ->. inversion Hstruct; subst.
    assert (Hskip : C.Common p0 <> C.Common S.Skip).
    { intros E; injection E as ->; inversion H0. }
    assert (Hact : active i) by (inversion H0; assumption).
    destruct (avoids_blocked _ _ _ _ _ _ _ Hheld Havoid Hskip H Hact) as [Hne Hblk].
    pose proof Hview as [Vs Vb Vh]. cbn [C.fv C.primitive_fv] in Dfv.
    assert (Hagree : agrees (S.primitive_fv p0 ++ expr_fv annotation) s1 s0).
    { intros x Hx; apply Vs; intros Hm; exact (Dfv x Hm Hx). }
    pose proof (agrees_app_left _ _ _ _ Hagree) as Hp.
    pose proof H as H'; rewrite (eval_expr_agrees _ _ _ (agrees_app_right _ _ _ _ Hagree)) in H'.
    inversion H0; subst; cbn in Hp, Dmod.
    + exists s0, m0; split; [eapply BlockPrimitive; [exact H' |constructor; [assumption |]] |].
      * rewrite <- (eval_bexpr_agrees _ _ _ Hp); assumption.
      * split; [exact Hview |constructor; auto].
    + exists s0, m0; split; [eapply BlockPrimitive; [exact H' |constructor; [assumption |]] |].
      * rewrite <- (eval_bexpr_agrees _ _ _ Hp); assumption.
      * split; [exact Hview |constructor; auto].
    + exists (update s0 x (eval_expr s0 rhs)), m0; split; [eapply BlockPrimitive; [exact H' |constructor; assumption] |].
      assert (E : eval_expr s1 rhs = eval_expr s0 rhs) by (apply eval_expr_agrees; intros y Hy; apply Hp; right; exact Hy).
      split.
      * constructor; [|exact Vb |exact Vh]. intros y Hy; rewrite E; unfold update; destruct (PeanoNat.Nat.eq_dec y x); auto.
      * constructor; auto. intros y Hy; split; apply update_other; intros <-; exact (Dmod x (or_introl eq_refl) Hy).
    + contradiction.
    + assert (E : eval_expr s1' address = eval_expr s0 address) by (apply eval_expr_agrees, (agrees_app_left _ _ _ _ Hp)).
      assert (E' : eval_expr s1' rhs = eval_expr s0 rhs) by (apply eval_expr_agrees, (agrees_app_right _ _ _ _ Hp)).
      destruct (local_read m0 i (Z.pos loc)) as [old |] eqn:R.
      2: { exfalso; cbn in R. match goal with Hold : local_read _ _ (Z.pos loc) = Some _ |- _ =>
             cbn in Hold; rewrite Vb in Hold by exact Hne; destruct (buffer_lookup (buffers m0 i) loc); [discriminate |];
             rewrite (proj2 (Vh loc) R) in Hold; discriminate end. }
      exists s0, (enqueue m0 i loc (eval_expr s0 rhs)); split.
      { eapply BlockPrimitive; [exact H' |econstructor; [assumption |congruence |exact R]]. }
      split; constructor; cbn; auto.
      * intros j Hj; unfold buffer_update; destruct (Pos.eq_dec j i); [|auto]. rewrite Vb, E' by exact Hne; reflexivity.
      * apply buffer_update_other; auto.
      * apply buffer_update_other; auto.
    + exists s0, m0; split; [eapply BlockPrimitive; [exact H' |constructor; [assumption |rewrite <- Vb; assumption]] |].
      split; [exact Hview |constructor; auto].
  - inversion Hstruct; subst.
    + exfalso; inversion Hstep; subst. cbn [avoids] in Havoid. destruct Havoid as [Hav _].
      match goal with Hprim : primitive_step _ C.Lock _ _ _, Ev : eval_expr _ _ = Z.pos _ |- _ =>
        inversion Hprim; subst; cbn in Ev; injection Ev as E' end.
      cbn in Hav. destruct Hheld as [_ Hk]. match goal with F : lock_free _ |- _ => eapply F, Hk end; split; [eassumption |].
      intros ->; apply Hav; congruence.
    + cbn in Havoid; destruct Havoid.
      destruct (IHHstep _ _ _ _ eq_refl eq_refl i0 bfv bmod s0 m0) as (s0' & m0' & Hs & Hv & He); auto.
      * intros x Hx; apply Dmod, in_or_app; auto.
      * intros x Hx Hy; apply (Dfv x Hx), in_or_app; auto.
      * exists s0', m0'; split; [constructor; exact Hs |auto].
  - exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
  - exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
  - exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
  - exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _). cbn in Havoid; destruct Havoid.
    destruct (IHHstep _ _ _ _ eq_refl eq_refl i0 bfv bmod s0 m0) as (s0' & m0' & Hs & Hv & He); auto.
    + intros x Hx; apply Dmod, in_or_app; auto.
    + intros x Hx Hy; apply (Dfv x Hx), in_or_app; auto.
    + exists s0', m0'; split; [constructor; exact Hs |auto].
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _). cbn in Havoid; destruct Havoid.
    destruct (IHHstep _ _ _ _ eq_refl eq_refl i0 bfv bmod s0 m0) as (s0' & m0' & Hs & Hv & He); auto.
    + intros x Hx; apply Dmod, in_or_app; auto.
    + intros x Hx Hy; apply (Dfv x Hx), in_or_app; auto.
    + exists s0', m0'; split; [apply BlockParallelRight; exact Hs |auto].
  - exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
  - exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
Qed.

Lemma lock_no_abort active annotation a : ~ abort active (C.Prim C.Lock annotation) a.
Proof. intros H; inversion H as [p ann s m i E Hp | | |]; subst; inversion Hp. Qed.

Lemma sibling_abort active c a : abort active c a ->
  forall i bmod s m s0 m0, a = State s m -> structured c -> avoids i c -> lock_held active m i ->
  disjoint bmod (C.fv c) -> sibling_view i bmod s m s0 m0 -> block_abort active c (State s0 m0).
Proof.
  induction 1; intros i0 bmod s1 m1 s0 m0 Ea Hstruct Havoid Hheld Dfv Hview.
  - injection Ea as -> ->. inversion Hstruct; subst.
    assert (Hskip : C.Common p0 <> C.Common S.Skip) by (intros E; injection E as ->; inversion H0).
    assert (Hact : active i) by (inversion H0; assumption).
    destruct (avoids_blocked _ _ _ _ _ _ _ Hheld Havoid Hskip H Hact) as [Hne Hblk].
    pose proof Hview as [Vs Vb Vh]. cbn [C.fv C.primitive_fv] in Dfv.
    assert (Hagree : agrees (S.primitive_fv p0 ++ expr_fv annotation) s1 s0).
    { intros x Hx; apply Vs; intros Hm; exact (Dfv x Hm Hx). }
    pose proof (agrees_app_left _ _ _ _ Hagree) as Hp.
    pose proof H as H'; rewrite (eval_expr_agrees _ _ _ (agrees_app_right _ _ _ _ Hagree)) in H'.
    eapply BlockPrimitiveAbort; [exact H' |]. inversion H0; subst; cbn in Hp.
    + constructor; [assumption |]. rewrite <- (eval_bexpr_agrees _ _ _ Hp); assumption.
    + contradiction.
    + apply AbortStore; [assumption |]. rewrite <- (eval_expr_agrees address s1 s0) by exact (agrees_app_left _ _ _ _ Hp).
      destruct (local_read m0 i (eval_expr s1 address)) eqn:R; [|reflexivity].
      destruct (local_read_view _ _ _ _ _ _ _ _ _ Hview Hne R); congruence.
  - inversion Hstruct; subst; [exfalso; eapply lock_no_abort; exact H |].
    destruct Havoid; constructor; eapply IHabort; eauto. intros x Hx Hy; apply (Dfv x Hx), in_or_app; auto.
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _), Havoid.
    constructor; eapply IHabort; eauto. intros x Hx Hy; apply (Dfv x Hx), in_or_app; auto.
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _), Havoid.
    apply BlockParallelRightAbort; eapply IHabort; eauto. intros x Hx Hy; apply (Dfv x Hx), in_or_app; auto.
Qed.

Lemma plug_mentions k c : incl (C.fv c) (C.fv (plug k c)) /\ incl (C.modifies c) (C.modifies (plug k c)) /\
  forall i, locks c i -> locks (plug k c) i.
Proof.
  unfold incl; induction k; cbn; [auto |..]; destruct IHk as (F & M & L);
    repeat split; intros; repeat rewrite in_app_iff; auto.
Qed.

Lemma plug_block_step active action k c a c' b : block_step active action c a c' b ->
  block_step active action (plug k c) a (plug k c') b.
Proof. intros H; induction k; cbn; [exact H |constructor; exact IHk..]. Qed.

Lemma plug_block_abort active k c a : block_abort active c a -> block_abort active (plug k c) a.
Proof. intros H; induction k; cbn; [exact H |constructor; exact IHk |constructor; exact IHk |apply BlockParallelRightAbort, IHk]. Qed.

Lemma sibling_side_conditions k i body rhs :
  processors_apart (plug k (block i body)) rhs ->
  disjoint (C.modifies (plug k (block i body))) (C.fv rhs) ->
  disjoint (C.modifies rhs) (C.fv (plug k (block i body))) ->
  avoids i rhs /\ disjoint (C.modifies rhs) (C.fv body) /\ disjoint (C.modifies body) (C.fv rhs).
Proof.
  intros [P _] D1 D2. destruct (plug_mentions k (block i body)) as (F & M & L).
  destruct (block_mentions i body) as (F' & M' & L'). split; [auto |].
  split; intros x Hx Hy; [apply (D2 x) |apply (D1 x)]; auto.
Qed.

Lemma apart_sym c1 c2 : processors_apart c1 c2 -> processors_apart c2 c1.
Proof. intros [H1 H2]; split; assumption. Qed.

Lemma context_transfer active action k a k' b : context_step active action k a k' b ->
  forall i body s m s' m' s0 m0, a = State s m -> b = State s' m' ->
  structured (plug k (block i body)) -> lock_held active m i ->
  sibling_view i (C.modifies body) s m s0 m0 ->
  exists s0' m0',
    block_step active action (plug k (block i body)) (State s0 m0) (plug k' (block i body)) (State s0' m0') /\
    sibling_view i (C.modifies body) s' m' s0' m0' /\
    sibling_effect i (C.fv body) s m s0 m0 s' m' s0' m0'.
Proof.
  assert (Hmf : forall body, incl (C.modifies body) (C.fv body)) by (intros body x; apply concurrent_mod_in_fv).
  induction 1; intros i body s m s' m' s0 m0 Ea Eb Hstruct Hheld Hview; cbn [plug] in *.
  - inversion Hstruct as [| j body' HB E |c1 c2 H1 H2 E | | |]; subst.
    + exfalso; destruct k; discriminate E.
    + destruct (IHcontext_step i body _ _ _ _ s0 m0 eq_refl eq_refl) as (s0' & m0' & Hs & He); auto.
      * exists s0', m0'; split; [constructor; exact Hs |exact He].
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _).
    destruct (IHcontext_step i body _ _ _ _ s0 m0 Ea Eb) as (s0' & m0' & Hs & He); auto.
    + exists s0', m0'; split; [constructor; exact Hs |exact He].
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & P & D1 & D2). subst.
    destruct (sibling_side_conditions _ _ _ _ P D1 D2) as (A & E1 & E2).
    destruct (sibling_step _ _ _ _ _ _ _ _ H i (C.fv body) (C.modifies body) s0 m0)
      as (s0' & m0' & Hs & He); auto.
    + exists s0', m0'; split; [apply BlockParallelRight; exact Hs |exact He].
  - subst; injection Eb as <- <-; exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _).
    destruct (IHcontext_step i body _ _ _ _ s0 m0 Ea Eb) as (s0' & m0' & Hs & He); auto.
    + exists s0', m0'; split; [apply BlockParallelRight; exact Hs |exact He].
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & P & D1 & D2). subst.
    destruct (sibling_side_conditions _ _ _ _ (apart_sym _ _ P) D2 D1) as (A & E1 & E2).
    destruct (sibling_step _ _ _ _ _ _ _ _ H i (C.fv body) (C.modifies body) s0 m0)
      as (s0' & m0' & Hs & He); auto.
    + exists s0', m0'; split; [constructor; exact Hs |exact He].
  - subst; injection Eb as <- <-; exists s0, m0; split; [constructor |split; [exact Hview |constructor; auto]].
Qed.

(** The holder's own steps are steps of its solo machine. *)
Lemma holder_step active action i r a r' b : program_step active action r a r' b ->
  forall s m s' m', a = State s m -> b = State s' m' -> solo_body i r -> lock_held active m i ->
  solo_step r (Solo s (shared_heap m) (buffers m i)) r' (Solo s' (shared_heap m') (buffers m' i)) /\
  blocked m' = blocked m /\ (forall j, j <> i -> buffers m' j = buffers m j).
Proof.
  induction 1; intros s1 m1 s1' m1' Ea Eb Hbody Hheld; subst; cbn in Hbody;
    try (injection Eb as <- <-; split; [constructor |auto]);
    try contradiction.
  - injection Ea as -> ->. destruct p as [p | |]; try contradiction.
    assert (Hp : p <> S.Skip) by (intros ->; inversion H0).
    assert (E : annotation = EVal (Z.pos i)) by (destruct p; tauto || contradiction).
    subst annotation; cbn in H; injection H as <-.
    inversion H0; subst; (split; [constructor |cbn; auto]).
    + constructor; assumption.
    + constructor; assumption.
    + constructor.
    + constructor. destruct (eval_expr s1 address) eqn:Ev; cbn in *; assumption || discriminate.
    + cbn [enqueue buffers shared_heap]. rewrite buffer_update_same. econstructor; eassumption.
    + split; [reflexivity |]. intros j Hj; apply buffer_update_other, Hj.
    + match goal with H : buffers _ _ = [] |- _ => rewrite H end; constructor.
  - destruct Hbody. destruct (IHprogram_step _ _ _ _ eq_refl eq_refl) as (Hs & Hrest); auto.
    split; [constructor; exact Hs |exact Hrest].
Qed.

Lemma holder_abort active i r a : abort active r a -> forall s m, a = State s m ->
  solo_body i r -> solo_abort r (Solo s (shared_heap m) (buffers m i)).
Proof.
  induction 1; intros s1 m1 E Hbody; cbn in Hbody; try contradiction.
  - injection E as -> ->. destruct p as [p | |]; try contradiction.
    assert (Hp : p <> S.Skip) by (intros ->; inversion H0).
    assert (Ea : annotation = EVal (Z.pos i)) by (destruct p; tauto || contradiction).
    subst annotation; cbn in H; injection H as <-. constructor.
    inversion H0; subst; constructor; try assumption;
      destruct (eval_expr s1 address) eqn:Ev; cbn in *; assumption || reflexivity.
  - constructor; apply IHabort; tauto.
Qed.

Definition same_solo (a b : solo) : Prop :=
  (forall x, solo_stack a x = solo_stack b x) /\ (forall loc, solo_heap a loc = solo_heap b loc) /\
  solo_buffer a = solo_buffer b.

Lemma same_solo_sees xs a b : same_solo a b -> solo_sees xs a b.
Proof. intros (Hs & Hh & Hb); split; [intros x _; apply Hs |auto]. Qed.

Lemma solo_step_same c a c' b a0 : solo_step c a c' b -> same_solo a a0 ->
  exists b0, solo_step c a0 c' b0 /\ same_solo b b0.
Proof.
  intros Hstep Hsame. destruct (solo_step_sees _ _ _ _ _ _ Hstep (incl_refl _) (same_solo_sees _ _ _ Hsame))
    as (b0 & Hb & Hs & Hrest).
  exists b0; split; [exact Hb |split; [|exact Hrest]]. intros x.
  destruct (in_dec PeanoNat.Nat.eq_dec x (C.fv c)) as [Hin |Hout]; [apply Hs, Hin |].
  assert (Hm : ~ In x (C.modifies c)) by (intros H; apply Hout, concurrent_mod_in_fv, H).
  rewrite (proj2 (proj2 (solo_step_unmodified _ _ _ _ Hstep)) x Hm),
    (proj2 (proj2 (solo_step_unmodified _ _ _ _ Hb)) x Hm). apply Hsame.
Qed.

Inductive phase i : C.command -> C.command -> Prop :=
| PhaseStart r : phase i r (C.Seq halt (C.Seq r (C.Prim C.Unlock (EVal (Z.pos i)))))
| PhaseBody r : phase i r (C.Seq r (C.Prim C.Unlock (EVal (Z.pos i))))
| PhaseEnd annotation : phase i (C.skip annotation) (C.Prim C.Unlock (EVal (Z.pos i))).

Lemma phase_not_skip i r hole : phase i r hole -> forall annotation, hole <> C.skip annotation.
Proof. destruct 1; discriminate. Qed.

(** Machine state on the left, block state on the right. While a block is
    under way, the block state is still the one from before it started, but
    with every sibling step that has happened since. *)
Inductive related active : C.command -> stack -> memory -> C.command -> stack -> memory -> Prop :=
| Outside c s m s0 m0 : same_state s m s0 m0 -> lock_free m -> lock_free m0 -> related active c s m c s0 m0
| Inside k i body hole r u s m s0 m0 : active i -> lock_free m0 -> buffers m0 i = [] -> lock_held active m i ->
    solo_body i body -> (forall j, j <> i -> buffers m j = buffers m0 j) ->
    solo_steps body (Solo s0 (shared_heap m0) []) r u ->
    same_solo (Solo s (shared_heap m) (buffers m i)) u -> phase i r hole ->
    related active (plug k hole) s m (plug k (block i body)) s0 m0.

Definition block_transition active c s m c' s' m' : Prop :=
  (exists action, block_step active action c (State s m) c' (State s' m')) \/
  (c' = c /\ s' = s /\ exists actor, flush_at active actor m m').

Lemma same_flush active actor s m s0 m0 m' : same_state s m s0 m0 -> lock_free m -> lock_free m0 ->
  flush_at active actor m m' -> exists m0', flush_at active actor m0 m0' /\ same_state s m' s0 m0' /\
    lock_free m' /\ lock_free m0'.
Proof.
  intros (Hs & Hh & Hb) Hf Hf0 Hflush; destruct Hflush as [m loc v rest Hact Hlive Hhead].
  exists (flush_write m0 actor loc v rest); split; [constructor; [exact Hact |apply Hf0 |rewrite <- Hb; exact Hhead] |].
  split; [|split; assumption]. split; [exact Hs |]. split; cbn.
  - intros l; unfold heap_update; destruct (Pos.eq_dec l loc); auto.
  - intros j; unfold buffer_update; destruct (Pos.eq_dec j actor); auto.
Qed.

Lemma same_local_read s m s0 m0 i v : same_state s m s0 m0 -> local_read m i v = local_read m0 i v.
Proof. intros (_ & Hh & Hb); destruct v; cbn; try reflexivity; rewrite Hb, Hh; reflexivity. Qed.

Lemma outside_step active action c a c' b : program_step active action c a c' b ->
  forall s m s' m' s0 m0, a = State s m -> b = State s' m' -> structured c ->
  same_state s m s0 m0 -> lock_free m -> lock_free m0 ->
  (exists s0' m0', block_step active action c (State s0 m0) c' (State s0' m0') /\
    same_state s' m' s0' m0' /\ lock_free m' /\ lock_free m0') \/
  (exists k i body, c = plug k (block i body) /\
    c' = plug k (C.Seq halt (C.Seq body (C.Prim C.Unlock (EVal (Z.pos i))))) /\ solo_body i body /\
    active i /\ buffers m i = [] /\ s' = s /\ m' = acquire active m i).
Proof.
  induction 1; intros s1 m1 s1' m1' s0 m0 Ea Eb Hstruct Hsame Hf Hf0; subst;
    try (injection Eb as <- <-; left; exists s0, m0; split; [constructor |auto]).
  - injection Ea as -> ->. inversion Hstruct; subst. left.
    pose proof Hsame as (Hs & Hh & Hb).
    assert (Hag : forall xs, agrees xs s1 s0) by (intros xs x _; apply Hs).
    pose proof H as H'; rewrite (eval_expr_agrees _ _ _ (Hag _)) in H'.
    inversion H0; subst.
    + exists s0, m0; split; [|auto]. eapply BlockPrimitive; [exact H' |constructor; [assumption |]].
      rewrite <- (eval_bexpr_agrees _ _ _ (Hag _)); assumption.
    + exists s0, m0; split; [|auto]. eapply BlockPrimitive; [exact H' |constructor; [assumption |]].
      rewrite <- (eval_bexpr_agrees _ _ _ (Hag _)); assumption.
    + exists (update s0 x (eval_expr s0 rhs)), m0; split; [eapply BlockPrimitive; [exact H' |constructor; assumption] |].
      split; [|auto]. split; [|auto]. rewrite (eval_expr_agrees _ _ _ (Hag _)).
      intros y; unfold update; destruct (PeanoNat.Nat.eq_dec y x); auto.
    + exists (update s0 x v), m0; split.
      * eapply BlockPrimitive; [exact H' |constructor; [assumption |apply Hf0 |]].
        rewrite <- (same_local_read _ _ _ _ _ _ Hsame), <- (eval_expr_agrees _ _ _ (Hag _)); assumption.
      * split; [|auto]. split; [|auto]. intros y; unfold update; destruct (PeanoNat.Nat.eq_dec y x); auto.
    + exists s0, (enqueue m0 i loc (eval_expr s0 rhs)); split.
      * eapply BlockPrimitive; [exact H' |econstructor; [assumption | |]].
        -- rewrite <- (eval_expr_agrees _ _ _ (Hag _)); assumption.
        -- rewrite <- (same_local_read _ _ _ _ _ _ Hsame); eassumption.
      * split; [|auto]. split; [exact Hs |split; [exact Hh |]]. intros j; cbn; unfold buffer_update.
        destruct (Pos.eq_dec j i); [|apply Hb]. rewrite Hb, (eval_expr_agrees _ _ _ (Hag _)); reflexivity.
    + exists s0, m0; split; [|auto]. eapply BlockPrimitive; [exact H' |constructor; [assumption |rewrite <- Hb; assumption]].
  - inversion Hstruct; subst.
    + right. inversion H; subst.
      match goal with Hp : primitive_step _ C.Lock _ _ _, Ev : eval_expr _ _ = _ |- _ =>
        inversion Hp; subst; cbn in Ev; injection Ev as -> end.
      exists CHole, i0, body; repeat split; auto.
    + destruct (IHprogram_step _ _ _ _ s0 m0 eq_refl eq_refl) as [(s0' & m0' & Hs & Hr) |(k & i & body & -> & -> & Hr)]; auto.
      * left; exists s0', m0'; split; [constructor; exact Hs |exact Hr].
      * right; exists (CSeq k second), i, body; auto.
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _).
    destruct (IHprogram_step _ _ _ _ s0 m0 eq_refl eq_refl) as [(s0' & m0' & Hs & Hr) |(k & i & body & -> & -> & Hr)]; auto.
    + left; exists s0', m0'; split; [constructor; exact Hs |exact Hr].
    + right; exists (CLeft k rhs), i, body; auto.
  - apply structured_parallel_inv in Hstruct; destruct Hstruct as (H1 & H2 & _).
    destruct (IHprogram_step _ _ _ _ s0 m0 eq_refl eq_refl) as [(s0' & m0' & Hs & Hr) |(k & i & body & -> & -> & Hr)]; auto.
    + left; exists s0', m0'; split; [apply BlockParallelRight; exact Hs |exact Hr].
    + right; exists (CRight lhs k), i, body; auto.
Qed.

(** An address with neither a cell nor a buffered write stays that way: a
    store needs an old value to overwrite. *)
Definition missing (state : solo) loc : Prop :=
  solo_heap state loc = None /\ forall v, ~ In (loc, v) (solo_buffer state).

Lemma missing_step c a c' b : solo_step c a c' b -> forall loc, missing a loc -> missing b loc.
Proof.
  induction 1 as [p annotation a b Hprim |c s h loc v b | | | | |]; intros l Hl; auto.
  - destruct Hprim; try exact Hl. destruct Hl as [Hh Hb]; cbn in *; split; [exact Hh |].
    intros w Hin; apply in_app_iff in Hin; destruct Hin as [Hin |[E |[]]]; [exact (Hb w Hin) |injection E as <- <-].
    destruct (buffer_lookup b loc) eqn:L; [eapply Hb, buffer_lookup_in, L |congruence].
  - destruct Hl as [Hh Hb]; cbn in *; split; cbn.
    + unfold heap_update; destruct (Pos.eq_dec l loc) as [-> |]; [exfalso; apply (Hb v); auto |exact Hh].
    + intros w Hin; apply (Hb w); auto.
Qed.

Lemma missing_steps c a c' b : solo_steps c a c' b -> forall loc, missing a loc -> missing b loc.
Proof. induction 1; [auto |intros l Hl; apply IHsolo_steps; eapply missing_step; eassumption]. Qed.
Lemma inside_view i body r u s m s0 m0 :
  (forall j, j <> i -> buffers m j = buffers m0 j) ->
  solo_steps body (Solo s0 (shared_heap m0) []) r u -> same_solo (Solo s (shared_heap m) (buffers m i)) u ->
  sibling_view i (C.modifies body) s m s0 m0.
Proof.
  intros Hb Hrun (Hs & Hh & _); cbn in *; constructor; [|exact Hb |].
  - intros x Hx; rewrite Hs. apply (proj2 (proj2 (solo_steps_unmodified _ _ _ _ Hrun)) x Hx).
  - intros addr; rewrite Hh. split; [exact (solo_steps_heap_grows _ _ _ _ Hrun _)|]. intros Hnone. exact (proj1 (missing_steps _ _ _ _ Hrun addr (conj Hnone (fun v H => H)))).
Qed.

Theorem related_step active c s m c0 s0 m0 c' s' m' :
  related active c s m c0 s0 m0 -> structured c0 ->
  step active c (State s m) c' (State s' m') ->
  exists c0' s0' m0', related active c' s' m' c0' s0' m0' /\
    ((c0' = c0 /\ s0' = s0 /\ m0' = m0) \/ block_transition active c0 s0 m0 c0' s0' m0').
Proof.
  intros Hrel Hstruct Hstep; destruct (state_step_program_or_flush _ _ _ _ _ _ _ Hstep)
    as [(action & Hprogram) |(-> & -> & Hflush)].
  - destruct Hrel as [c s m s0 m0 Hsame Hf Hf0 |k i body hole r u s m s0 m0 Hact Hf0 He0 Hheld Hbody Hothers Hrun Hsame Hphase].
    + destruct (outside_step _ _ _ _ _ _ Hprogram _ _ _ _ s0 m0 eq_refl eq_refl Hstruct Hsame Hf Hf0)
        as [(s0' & m0' & Hs & Hsame' & Hf' & Hf0') |(k & i & body & -> & -> & Hbody & Hact & He & -> & ->)].
      * exists c', s0', m0'; split; [constructor; assumption |right; left; eauto].
      * exists (plug k (block i body)), s0, m0; split; [|auto]. destruct Hsame as (Hs & Hh & Hb).
        eapply Inside with (r := body); [exact Hact |exact Hf0 |rewrite <- Hb; exact He | |exact Hbody | |constructor | |constructor].
        -- split; [exact Hact |intros j; reflexivity].
        -- intros j _; apply Hb.
        -- split; [exact Hs |split; [exact Hh |exact He]].
    + pose proof (inside_view _ _ _ _ _ _ _ _ Hothers Hrun Hsame) as Hview.
      destruct (plug_step _ _ _ _ _ _ _ (phase_not_skip _ _ _ Hphase) Hprogram)
        as [(hole' & Hhole & ->) |(k' & Hctx & ->)].
      * pose proof (solo_steps_body _ _ _ _ _ Hrun Hbody) as Hr.
        destruct Hphase; inversion Hhole; subst.
        -- exfalso; eapply program_skip_impossible; eassumption.
        -- exists (plug k (block i body)), s0, m0; split; [|auto]. eapply Inside; eauto; constructor.
        -- match goal with H : program_step _ _ r _ _ _ |- _ =>
             destruct (holder_step _ _ _ _ _ _ _ H _ _ _ _ eq_refl eq_refl Hr Hheld) as (Hsolo & Hblk & Hoth) end.
           destruct (solo_step_same _ _ _ _ _ Hsolo Hsame) as (u' & Hu & Hsame').
           exists (plug k (block i body)), s0, m0; split; [|auto].
           eapply Inside; [exact Hact |exact Hf0 |exact He0 | |exact Hbody | |eapply solo_steps_snoc; eassumption |exact Hsame' |constructor].
           ++ split; [exact Hact |rewrite Hblk; apply Hheld].
           ++ intros j Hj; rewrite Hoth by exact Hj; auto.
        -- exists (plug k (block i body)), s0, m0; split; [|auto]. eapply Inside; eauto; constructor.
        -- match goal with Hp : primitive_step _ C.Unlock _ _ _, Ev : eval_expr _ _ = _ |- _ =>
             inversion Hp; subst; cbn in Ev; injection Ev as <- end.
           exists (plug k halt), s', (release m); split; [constructor; [repeat split |intros j Hj; exact Hj |intros j Hj; exact Hj] |].
           right; left; exists (AcquireAction i); apply plug_block_step; constructor.
           destruct u as [u h b], Hsame as (Hs & Hh & Hb); cbn in Hs, Hh, Hb.
           split; [exact Hact |]. split; [exact He0 |]. split; [exact Hf0 |].
           exists annotation, u, h; split; [replace b with (@nil (location * value)) in Hrun by congruence; exact Hrun |].
           split; [exact Hs |]. split; [exact Hh |]. split; [|intros j Hj; exact Hj].
           intros j; cbn; destruct (Pos.eq_dec j i) as [-> |Hj]; [congruence |auto].
      * destruct (context_transfer _ _ _ _ _ _ Hctx i body _ _ _ _ s0 m0 eq_refl eq_refl Hstruct Hheld Hview)
          as (s0' & m0' & Hs & [Vs Vb Vh] & [Es Eh Eh0 Ek Ek0 Eb Eb0]).
        exists (plug k' (block i body)), s0', m0'; split; [|right; left; eauto].
        destruct (solo_steps_sees (C.fv body) _ _ _ _ (Solo s0' (shared_heap m0') []) Hrun (incl_refl _))
          as (u' & Hrun' & Us & Uh & Ub).
        { split; [intros x Hx; symmetry; apply (Es x Hx) |split; [rewrite Eh0; reflexivity |reflexivity]]. }
        destruct Hsame as (Ss & Sh & Sb); cbn in Ss, Sh, Sb.
        eapply Inside; [exact Hact | |congruence | |exact Hbody |exact Vb |exact Hrun' | |exact Hphase].
        -- intros j; rewrite Ek0; apply Hf0.
        -- split; [exact Hact |rewrite Ek; apply Hheld].
        -- split; [|split; cbn; [intros l; rewrite Eh, Sh; apply Uh |congruence]]. cbn. intros x.
           destruct (in_dec PeanoNat.Nat.eq_dec x (C.fv body)) as [Hin |Hout].
           ++ rewrite (proj1 (Es x Hin)), Ss; apply Us, Hin.
           ++ assert (Hm : ~ In x (C.modifies body)) by (intros H; apply Hout, concurrent_mod_in_fv, H).
              rewrite Vs by exact Hm. symmetry; apply (proj2 (proj2 (solo_steps_unmodified _ _ _ _ Hrun')) x Hm).
  - destruct (flush_at_exists _ _ _ Hflush) as (actor & Hat).
    destruct Hrel as [c s m s0 m0 Hsame Hf Hf0 |k i body hole r u s m s0 m0 Hact Hf0 He0 Hheld Hbody Hothers Hrun Hsame Hphase].
    + destruct (same_flush _ _ _ _ _ _ _ Hsame Hf Hf0 Hat) as (m0' & Hat0 & Hsame' & Hf' & Hf0').
      exists c, s0, m0'; split; [constructor; assumption |right; right; eauto].
    + destruct Hat as [m loc v rest Ha Hlive Hhead].
      assert (actor = i) as ->.
      { destruct (Pos.eq_dec actor i); [assumption |]. exfalso; apply Hlive, Hheld; auto. }
      exists (plug k (block i body)), s0, m0; split; [|auto].
      destruct u as [u h b], Hsame as (Hs & Hh & Hb); cbn in Hs, Hh, Hb. rewrite Hhead in Hb; subst b.
      eapply Inside; [exact Hact |exact Hf0 |exact He0 |exact Hheld |exact Hbody | |eapply solo_steps_snoc; [exact Hrun |constructor] | |exact Hphase].
      * intros j Hj; cbn; rewrite buffer_update_other by exact Hj; auto.
      * split; [exact Hs |split; cbn; [|apply buffer_update_same]].
        intros l; unfold heap_update; destruct (Pos.eq_dec l loc); auto.
Qed.

Lemma related_abort active c s m c0 s0 m0 : related active c s m c0 s0 m0 -> structured c0 ->
  abort active c (State s m) -> block_abort active c0 (State s0 m0).
Proof.
  intros [c' s' m' s0' m0' Hsame Hf Hf0 |k i body hole r u s' m' s0' m0' Hact Hf0 He0 Hheld Hbody Hothers Hrun Hsame Hphase] Hstruct Hbad.
  - clear c s m c0 s0 m0. remember (State s' m') as a; induction Hbad; subst.
    + injection Heqa as -> ->. inversion Hstruct; subst. destruct Hsame as (Hs & Hsame).
      assert (Hag : forall xs, agrees xs s' s0') by (intros xs x _; apply Hs).
      eapply BlockPrimitiveAbort; [rewrite <- (eval_expr_agrees _ _ _ (Hag _)); eassumption |].
      assert (Hs0 : same_state s' m' s0' m0') by (split; assumption).
      inversion H0; subst; constructor; try assumption;
        try (rewrite <- (eval_bexpr_agrees _ _ _ (Hag _)); assumption);
        try apply Hf0; rewrite <- (same_local_read _ _ _ _ _ _ Hs0), <- (eval_expr_agrees _ _ _ (Hag _)); assumption.
    + inversion Hstruct; subst; [exfalso; eapply lock_no_abort; eassumption |constructor; auto].
    + apply structured_parallel_inv in Hstruct; destruct Hstruct as (HA & HB & _); constructor; auto.
    + apply structured_parallel_inv in Hstruct; destruct Hstruct as (HA & HB & _); apply BlockParallelRightAbort; auto.
  - pose proof (inside_view _ _ _ _ _ _ _ _ Hothers Hrun Hsame) as Hview.
    assert (Hblock : abort active hole (State s' m') -> block_abort active (block i body) (State s0' m0')).
    { intros H; destruct Hphase; inversion H; subst.
      - match goal with H : abort _ halt _ |- _ => inversion H; subst end.
        match goal with H : primitive_abort _ _ _ _ |- _ => inversion H end.
      - apply BlockFault. split; [exact Hact |]. split; [exact He0 |]. split; [exact Hf0 |].
        exists r, u; split; [exact Hrun |]. eapply solo_abort_sees; [|apply incl_refl |apply same_solo_sees, Hsame].
        eapply holder_abort; [eassumption |reflexivity |eapply solo_steps_body; eassumption].
      - match goal with H : primitive_abort _ _ _ _ |- _ => inversion H end. }
    clear Hrun Hsame Hothers. induction k; cbn in Hstruct, Hbad |- *.
    + apply Hblock, Hbad.
    + inversion Hbad; subst. inversion Hstruct as [| j body' HB E |c1 c2 HA HB E | | |]; subst; [destruct k; discriminate E |].
      constructor; auto.
    + apply structured_parallel_inv in Hstruct; destruct Hstruct as (HA & HB & P & D1 & D2).
      inversion Hbad; subst; [constructor; auto |].
      destruct (sibling_side_conditions _ _ _ _ P D1 D2) as (A & E1 & E2).
      apply BlockParallelRightAbort. eapply sibling_abort; [eassumption |reflexivity |exact HB |exact A |exact Hheld |exact E2 |exact Hview].
    + apply structured_parallel_inv in Hstruct; destruct Hstruct as (HA & HB & P & D1 & D2).
      inversion Hbad; subst; [|apply BlockParallelRightAbort; auto].
      destruct (sibling_side_conditions _ _ _ _ (apart_sym _ _ P) D2 D1) as (A & E1 & E2).
      constructor. eapply sibling_abort; [eassumption |reflexivity |exact HA |exact A |exact Hheld |exact E2 |exact Hview].
Qed.

Lemma related_terminal active c s m c0 s0 m0 : related active c s m c0 s0 m0 -> terminal c ->
  c0 = c /\ same_state s m s0 m0 /\ lock_free m.
Proof.
  intros [| k i body hole r u ? ? ? ? ? ? ? ? ? ? ? ? Hphase]; [auto |].
  intros [annotation E]; exfalso; eapply plug_not_skip; [eapply phase_not_skip, Hphase |exact E].
Qed.

Inductive block_execution active : nat -> C.command -> stack -> memory -> C.command -> stack -> memory -> Prop :=
| BlockExecutionDone c s m : block_execution active 0 c s m c s m
| BlockExecutionNext n c s m c' s' m' c'' s'' m'' : block_transition active c s m c' s' m' ->
    block_execution active n c' s' m' c'' s'' m'' -> block_execution active (S n) c s m c'' s'' m''.

Lemma block_transition_structured active c s m c' s' m' : block_transition active c s m c' s' m' ->
  structured c -> structured c'.
Proof. intros [[action H] |(-> & _)]; [eapply block_step_structured; exact H |auto]. Qed.

(** The reduction theorem. Every finite machine execution has a related block
    execution, no longer than itself, whether or not the program can fault. *)
Theorem block_simulation active n c s m c' s' m' :
  execution active n c s m c' s' m' -> forall c0 s0 m0,
  related active c s m c0 s0 m0 -> structured c0 ->
  exists k c0' s0' m0', k <= n /\ block_execution active k c0 s0 m0 c0' s0' m0' /\
    related active c' s' m' c0' s0' m0'.
Proof.
  induction 1; intros c0 s0 m0 Hrel Hstruct.
  - exists 0, c0, s0, m0; split; [lia |split; [constructor |exact Hrel]].
  - destruct (related_step _ _ _ _ _ _ _ _ _ _ Hrel Hstruct H) as (c1 & s1 & m1 & Hrel' & [(-> & -> & ->) |Hmove]).
    + destruct (IHexecution _ _ _ Hrel' Hstruct) as (k & d & v & q & Hk & Hrest).
      exists k, d, v, q; split; [lia |exact Hrest].
    + destruct (IHexecution _ _ _ Hrel' (block_transition_structured _ _ _ _ _ _ _ Hmove Hstruct))
        as (k & d & v & q & Hk & Hrun & Hr).
      exists (S k), d, v, q; split; [lia |split; [econstructor; eassumption |exact Hr]].
Qed.

Definition block_program_safe active n c s m : Prop :=
  forall k c' s' m', k <= n -> block_execution active k c s m c' s' m' -> ~ block_abort active c' (State s' m').

Lemma block_execution_structured active n c s m c' s' m' : block_execution active n c s m c' s' m' ->
  structured c -> structured c'.
Proof. induction 1; [auto |intros Hc; apply IHblock_execution; eapply block_transition_structured; eassumption]. Qed.

(** So a program that is safe with its blocks as single steps is safe on the
    machine. *)
Corollary block_reduction active n c s m c' s' m' c0 s0 m0 :
  execution active n c s m c' s' m' -> related active c s m c0 s0 m0 -> structured c0 ->
  block_program_safe active n c0 s0 m0 ->
  ~ abort active c' (State s' m') /\
  exists k c0' s0' m0', k <= n /\ block_execution active k c0 s0 m0 c0' s0' m0' /\
    related active c' s' m' c0' s0' m0'.
Proof.
  intros Hrun Hrel Hstruct Hsafe.
  destruct (block_simulation _ _ _ _ _ _ _ _ Hrun _ _ _ Hrel Hstruct) as (k & d & v & q & Hk & Hexec & Hrel').
  split; [|exists k, d, v, q; auto].
  intros Hbad; exact (Hsafe k d v q Hk Hexec (related_abort _ _ _ _ _ _ _ Hrel' (block_execution_structured _ _ _ _ _ _ _ _ Hexec Hstruct) Hbad)).
Qed.
