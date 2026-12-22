From Stdlib Require Import List Arith Lia ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing FrameDecomposition OperationalSemantics ProgramSteps
  Assertions AssertionSemantics PersistentAssertions PersistentRules Specifications Safety TemporalSafety
  InvariantFragment SpatialExchange PrivateOwnership HeapRules OwnershipProtocol
  OwnedSafety BufferedPoolCandidate BufferedPoolResources BufferedPoolRules
  AtomicBlocks BlockPoolSafety.
Import ListNotations.

(** Rules already proved for lock-free commands carry over to primitives. *)
Theorem block_lift_primitive active J P p annotation Q :
  buffered_valid active J P (C.Prim (C.Common p) annotation) Q ->
  block_valid active J P (C.Prim (C.Common p) annotation) Q.
Proof.
  intros [_ Hvalid]; split; [constructor |]. intros s local HP n.
  assert (Hsafe : forall n, buffered_safe active DisjointMode J n (C.Prim (C.Common p) annotation) s local Q)
    by (intros k; apply Hvalid, HP).
  clear HP Hvalid. specialize (Hsafe (S n)). revert local Hsafe; induction n; intros local Hsafe; [exact I |].
  intros later Hfuture. destruct (Hsafe later Hfuture) as [Hdone Henvs]. split; [exact Hdone |].
  intros pool frame whole Henv; destruct (Henvs _ _ _ Henv) as [Hbad [Hstep Hflush]]. split.
  - intros H; apply Hbad; inversion H; subst; econstructor; eassumption.
  - split.
    + intros action next t whole' Hblock; inversion Hblock; subst.
      destruct (Hstep _ _ _ _ (ProgramPrimitive _ _ _ _ _ _ _ ltac:(eassumption) ltac:(eassumption))) as (local' & pool' & Henv' & Hupdate & Hsafe').
      exists local', pool'; split; [exact Henv' |split; [exact Hupdate |]].
      apply block_safe_done. eapply buffered_safe_terminal; [exact Hsafe' |eexists; reflexivity].
    + intros actor whole' Hphysical.
      destruct (Hflush _ _ Hphysical) as (local' & frame' & pool' & Hupdate & Henv' & Hsafe').
      exists local', frame', pool'; split; [exact Hupdate |split; [exact Henv' |exact (IHn _ Hsafe')]].
Qed.

(** The rule for [lock; body; unlock]: run the body alone, from an unlocked
    memory holding the shared resource and the precondition, and split the
    result again. The thread earns its own mark, and no other. *)
Definition block_premise active J P i body Q : Prop :=
  solo_body i body /\ forall s (local : resource active) pool whole,
    persistent_models active s local P -> persistent_full_satisfies active s pool J ->
    memory_spatial pool (resource_memory active local) whole -> lock_free whole ->
    ~ block_fault active i body s whole /\
    forall t whole', block_run active i body s whole t whole' ->
      exists local' pool', memory_spatial pool' (resource_memory active local') whole' /\
        persistent_full_satisfies active t pool' J /\ persistent_models active t local' Q /\
        buffered_update active (AcquireAction i) local pool local' pool'.

(** A block cannot touch, or even notice, memory its premise does not mention. *)
Definition solo_over (rest : heap) (whole part : solo) : Prop :=
  solo_stack whole = solo_stack part /\ solo_buffer whole = solo_buffer part /\
  (forall loc, solo_heap whole loc = heap_override rest (solo_heap part) loc) /\
  (forall loc v, In (loc, v) (solo_buffer part) -> solo_heap part loc <> None).

Lemma buffer_lookup_in b loc v : buffer_lookup b loc = Some v -> In (loc, v) b.
Proof.
  induction b as [|[l w] b IH]; cbn; [discriminate |].
  destruct (buffer_lookup b loc) eqn:E; [intros H; injection H as ->; auto |].
  destruct (Pos.eq_dec loc l); [intros H; injection H as ->; subst; auto |discriminate].
Qed.

Lemma solo_over_read rest whole part address v : solo_over rest whole part ->
  solo_read (solo_heap part) (solo_buffer part) address = Some v ->
  solo_read (solo_heap whole) (solo_buffer whole) address = Some v.
Proof.
  intros (_ & Hb & Hh & _); destruct address; cbn; try discriminate. rewrite Hb.
  destruct (buffer_lookup (solo_buffer part) p); [auto |]. rewrite Hh; unfold heap_override; intros ->; reflexivity.
Qed.

Lemma solo_step_project rest c whole c' whole' part : solo_step c whole c' whole' ->
  solo_over rest whole part -> ~ solo_abort c part ->
  exists part', solo_step c part c' part' /\ solo_over rest whole' part' /\
    (forall loc, solo_heap part' loc = None <-> solo_heap part loc = None).
Proof.
  intros Hstep; revert part; induction Hstep; intros part Hover Hsafe;
    try (exists part; split; [constructor |split; [exact Hover |tauto]]).
  - pose proof Hover as (Es & Eb & Hh & Hd). destruct part as [s0 h0 b0]; cbn in *.
    destruct H; cbn in Es, Eb; subst.
    + eexists; split; [constructor; constructor |split; [split; [reflexivity |auto] |tauto]].
    + eexists; split; [constructor; constructor; assumption |split; [exact Hover |tauto]].
    + eexists; split; [constructor; constructor; assumption |split; [exact Hover |tauto]].
    + destruct (solo_read h0 b0 (eval_expr s0 address)) as [w |] eqn:R; [|exfalso; apply Hsafe; constructor; constructor; exact R].
      pose proof (solo_over_read _ _ _ _ _ Hover R) as R'; cbn in R'; rewrite H in R'; injection R' as <-.
      eexists; split; [constructor; constructor; exact R |split; [split; [reflexivity |auto] |tauto]].
    + destruct (solo_read h0 b0 (Z.pos loc)) as [w |] eqn:R; [|exfalso; apply Hsafe; constructor; constructor; rewrite H; exact R].
      eexists; split; [constructor; econstructor; eassumption |split; [|tauto]].
      split; [reflexivity |split; [reflexivity |split; [exact Hh |]]]. intros l v Hin; cbn in Hin |- *.
      apply in_app_iff in Hin; destruct Hin as [Hin |[E |[]]]; [eapply Hd, Hin |]. injection E as <- <-.
      cbn in R. destruct (buffer_lookup b0 loc) eqn:B; [eapply Hd, buffer_lookup_in, B |congruence].
    + eexists; split; [constructor; constructor |split; [exact Hover |tauto]].
  - destruct part as [s0 h0 b0], Hover as (Es & Eb & Hh & Hd); cbn in Es, Eb, Hh, Hd; subst.
    assert (Hloc : h0 loc <> None) by (eapply Hd; left; reflexivity).
    eexists; split; [constructor |]. split; [split; [reflexivity |split; [reflexivity |split]] |]; cbn.
    + intros l; unfold heap_update, heap_override; destruct (Pos.eq_dec l loc); [reflexivity |apply Hh].
    + intros l w Hin; unfold heap_update; destruct (Pos.eq_dec l loc); [discriminate |eapply Hd; right; exact Hin].
    + intros l; unfold heap_update; destruct (Pos.eq_dec l loc); [subst; split; [discriminate |contradiction] |tauto].
  - destruct (IHHstep part Hover) as (part' & Hs & Hrest); [intros H; apply Hsafe; constructor; exact H |].
    exists part'; split; [constructor; exact Hs |exact Hrest].
Qed.

Lemma solo_steps_project rest c whole c' whole' : solo_steps c whole c' whole' -> forall part,
  solo_over rest whole part -> (forall r u, solo_steps c part r u -> ~ solo_abort r u) ->
  exists part', solo_steps c part c' part' /\ solo_over rest whole' part' /\
    (forall loc, solo_heap part' loc = None <-> solo_heap part loc = None).
Proof.
  induction 1; intros part Hover Hsafe; [exists part; split; [constructor |split; [exact Hover |tauto]] |].
  destruct (solo_step_project _ _ _ _ _ _ H Hover (Hsafe _ _ (SoloDone _ _))) as (p1 & Hs & Hover' & Hd).
  destruct (IHsolo_steps p1 Hover') as (p2 & Hs2 & Hover2 & Hd2).
  { intros r u Hr; apply Hsafe; econstructor; eassumption. }
  exists p2; split; [econstructor; eassumption |split; [exact Hover2 |]]. intros l; rewrite Hd2, Hd; tauto.
Qed.

Lemma solo_abort_project rest c whole part : solo_abort c whole -> solo_over rest whole part -> solo_abort c part.
Proof.
  induction 1; intros Hover; [|constructor; auto]. constructor.
  pose proof Hover as (Es & Eb & Hh & Hd). destruct part as [s0 h0 b0]; destruct H; cbn in Es, Eb; subst; constructor.
  - assumption.
  - destruct (solo_read h0 b0 (eval_expr s0 address)) eqn:R; [|reflexivity].
    pose proof (solo_over_read _ _ _ _ _ Hover R) as R'; cbn in R'; congruence.
  - destruct (solo_read h0 b0 (eval_expr s0 address)) eqn:R; [|reflexivity].
    pose proof (solo_over_read _ _ _ _ _ Hover R) as R'; cbn in R'; congruence.
Qed.

Lemma solo_over_start frame joint whole s : memory_spatial frame joint whole ->
  solo_over (shared_heap frame) (Solo s (shared_heap whole) []) (Solo s (shared_heap joint) []).
Proof. intros [_ [Hh _]]; split; [reflexivity |split; [reflexivity |split; [exact Hh |intros l v []]]]. Qed.

Theorem block_extension active J P i body Q s local pool frame whole :
  block_premise active J P i body Q -> persistent_models active s local P ->
  buffered_environment active DisjointMode J s local pool frame whole ->
  ~ block_fault active i body s whole /\
  forall t whole', block_run active i body s whole t whole' ->
    exists local' pool',
      buffered_environment active DisjointMode J t local' pool' frame whole' /\
      buffered_update active (AcquireAction i) local pool local' pool' /\ persistent_models active t local' Q.
Proof.
  intros [_ Hpremise] HP Henv.
  destruct (buffered_environment_joint _ _ _ _ _ _ _ Henv) as (joint & Hjoint & Hframe).
  destruct (spatial_free_parts _ _ _ Hframe (buffered_whole_free _ _ _ _ _ _ _ _ Henv)) as [Hff Hjf].
  destruct (Hpremise s local pool joint HP (buffered_pool_models _ _ _ _ _ _ _ _ Henv) Hjoint Hjf) as [Hsafe Hnext].
  assert (Hempty : buffers whole i = [] -> buffers joint i = []).
  { intros E; exact (proj2 (spatial_empty_buffer_parts _ _ _ _ Hframe E)). }
  assert (Hclean : active i -> buffers whole i = [] ->
    forall r u, solo_steps body (Solo s (shared_heap joint) []) r u -> ~ solo_abort r u).
  { intros Hi He r u Hr Ha; apply Hsafe; split; [exact Hi |split; [auto |split; [exact Hjf |eauto]]]. }
  pose proof (solo_over_start _ _ _ s Hframe) as Hover.
  split.
  - intros (Hi & He & _ & r & u & Hrun & Hbad).
    destruct (solo_steps_project _ _ _ _ _ Hrun _ Hover (Hclean Hi He)) as (u' & Hrun' & Hover' & _).
    exact (Hclean Hi He _ _ Hrun' (solo_abort_project _ _ _ _ Hbad Hover')).
  - intros t whole' (Hi & He & Hf & annotation & u & h & Hrun & Ht & Hh & Hb & Hf').
    destruct (solo_steps_project _ _ _ _ _ Hrun _ Hover (Hclean Hi He)) as ([u' h' b'] & Hrun' & (Eu & Eb & Eh & _) & Hd).
    cbn in Eu, Eb, Eh, Hd; subst u' b'.
    set (joint' := Memory h' (buffers joint) (blocked joint)).
    assert (Hframe' : memory_spatial (resource_memory active frame) joint' whole').
    { destruct Hframe as [[Hdom Hblk] [_ [Hbufs Hk]]]. split.
      - split; [|exact Hblk]. intros l Hl [[v Hv] |Hv]; apply (Hdom l Hl); [left |right; exact Hv]. cbn in Hv.
        destruct (shared_heap joint l) as [w |] eqn:E; [exists w; exact E |]. apply Hd in E; congruence.
      - split; [intros l; rewrite Hh; apply Eh |]. split; [intros j; rewrite Hb; apply Hbufs |].
        intros j; split; [intros H; exfalso; exact (Hf' j H) |intros [H |H]; exfalso; [exact (Hff j H) |exact (Hjf j H)]]. }
    destruct (Hnext t joint') as (local' & pool' & Hjoint' & HJ' & HQ & Hupdate).
    { split; [exact Hi |split; [auto |split; [exact Hjf |]]]. exists annotation, u, h'.
      split; [exact Hrun' |split; [exact Ht |split; [reflexivity |split; [reflexivity |exact Hjf]]]]. }
    destruct (spatial_exchange _ _ _ _ _ (memory_spatial_comm _ _ _ Hjoint') Hframe') as (combined & Hcombined & Houter).
    exists local', pool'; split; [|auto].
    eapply buffered_environment_intro; [exact HJ' |exact Hf' |apply memory_spatial_comm, Hcombined |exact Houter].
Qed.

Theorem block_rule_valid active J P i body Q :
  block_premise active J P i body Q -> block_valid active J P (block i body) Q.
Proof.
  intros Hpremise; split; [constructor; apply Hpremise |]. intros s local HP n.
  revert local HP; induction n; intros local HP; [exact I |].
  intros later Hfuture. pose proof (persistent_assertion_flushing_closed _ _ _ _ _ Hfuture HP) as HPlater.
  split; [intros [label E]; discriminate E |]. intros pool frame whole Henv.
  destruct (block_extension _ _ _ _ _ _ _ _ _ _ _ Hpremise HPlater Henv) as [Hbad Hrun]. split.
  - intros H; inversion H; subst; [exact (Hbad ltac:(eassumption)) |].
    match goal with H : block_abort _ (C.Prim C.Lock _) _ |- _ => inversion H end.
  - split.
    + intros action next t whole' Hstep; inversion Hstep; subst;
        [|match goal with H : block_step _ _ (C.Prim C.Lock _) _ _ _ |- _ => inversion H end].
      destruct (Hrun t whole') as (local' & pool' & Henv' & Hupdate & HQ); [assumption |].
      exists local', pool'; split; [exact Henv' |split; [exact Hupdate |apply block_safe_done, HQ]].
    + intros actor whole' Hflush.
      destruct (buffered_environment_flush _ _ _ _ _ _ _ _ _ Henv Hflush)
        as (local' & frame' & pool' & Hupdate & Henv' & Hfuture').
      exists local', frame', pool'; split; [exact Hupdate |split; [exact Henv' |]].
      apply IHn; eapply persistent_assertion_flushing_closed; eassumption.
Qed.


(** A proof that knows only part of the shared resource stays valid when the
    rest is added. This is what lets each lock be verified on its own. *)
Lemma pool_split active s J R pool : persistent_full_satisfies active s pool (A.Spatial J R) ->
  exists pj (rest : resource active), memory_spatial pj (resource_memory active rest) pool /\
    persistent_full_satisfies active s pj J /\ persistent_models active s rest R.
Proof.
  intros (r & Er & a & b & Hsp & HJ & HR). exists (resource_memory active a), b. split.
  - destruct Hsp as [Hsp _]; rewrite Er in Hsp; exact Hsp.
  - split; [|exact HR]. assert (Hwf : generalized_well_formed active (Generalized (resource_memory active a) active)).
    { destruct (proj2_sig a) as (Hm & Hc & Hh); split; [exact Hm |split; [auto |]].
      intros Hnone; apply Hh; intros i Hi; exact (Hnone i (Hc i Hi)). }
    exists (exist _ _ Hwf); split; [reflexivity |]. eapply persistent_assertion_flushing_closed; [|exact HJ].
    apply generalized_future_one; unfold resource_memory; destruct a as [[m marks] Ha]; cbn.
    constructor; [exact (proj1 (proj2 Ha)) |auto].
Qed.

Lemma pool_join active s J R pj (rest : resource active) pool : memory_spatial pj (resource_memory active rest) pool ->
  persistent_full_satisfies active s pj J -> persistent_models active s rest R ->
  persistent_full_satisfies active s pool (A.Spatial J R).
Proof.
  intros Hsp (a & Ea & HJ) HR.
  assert (Hs : spatial (proj1_sig a) (proj1_sig rest) (Generalized pool active)).
  { rewrite Ea; split; [exact Hsp |]. intros i; cbn; split; [auto |intros [H |H]; [exact H |exact (proj1 (proj2 (proj2_sig rest)) i H)]]. }
  exists (exist _ _ (spatial_well_formed _ _ _ _ (proj2_sig a) (proj2_sig rest) Hs)); split; [reflexivity |].
  exists a, rest; auto.
Qed.

Lemma block_safe_invariant_frame active J R J' n c s local Q :
  persistent_entails active J' (A.Spatial J R) -> persistent_entails active (A.Spatial J R) J' ->
  block_safe active J n c s local Q -> frame_variable_condition c R -> block_safe active J' n c s local Q.
Proof.
  intros Hout Hin; revert c s local; induction n; intros c s local Hsafe Hvars; [exact I |].
  intros later Hfuture; destruct (Hsafe later Hfuture) as [Hdone Henvs]. split; [exact Hdone |].
  intros pool frame whole Henv.
  assert (HJR : persistent_full_satisfies active s pool (A.Spatial J R)).
  { destruct (buffered_pool_models _ _ _ _ _ _ _ _ Henv) as (r & Er & Hr); exists r; auto. }
  destruct (pool_split _ _ _ _ _ HJR) as (pj & rest & Hpool & HJ & HR).
  destruct (buffered_environment_spatial _ _ _ _ _ _ _ Henv) as (combined & Hinner & Houter).
  pose proof (buffered_whole_free _ _ _ _ _ _ _ _ Henv) as Hfree.
  (* pool * (frame * local) regrouped as pj * ((rest * frame) * local). *)
  destruct (proj2 (memory_spatial_associative pj (resource_memory active rest) combined whole)
    (ex_intro _ pool (conj Hpool Houter))) as (rc & Hrc & Hwhole).
  destruct (proj1 (memory_spatial_associative (resource_memory active rest) (resource_memory active frame)
    (resource_memory active later) rc) (ex_intro _ combined (conj Hinner Hrc))) as (rf & Hrf & Hrfl).
  assert (Hg : spatial (proj1_sig rest) (proj1_sig frame)
    (Generalized rf (fun i => complete (proj1_sig rest) i \/ complete (proj1_sig frame) i))) by (split; [exact Hrf |intros i; reflexivity]).
  pose (grouped := exist _ _ (spatial_well_formed _ _ _ _ (proj2_sig rest) (proj2_sig frame) Hg) : resource active).
  assert (Hsmall : buffered_environment active DisjointMode J s later pj grouped whole)
    by exact (buffered_environment_intro active J s later pj grouped whole rc HJ Hfree Hrfl Hwhole).
  destruct (Henvs _ _ _ Hsmall) as [Hbad [Hstep _]]. split; [exact Hbad |]. split.
  - intros action next t whole' Hprogram.
    destruct (Hstep _ _ _ _ Hprogram) as (local' & pj' & Henv' & [Hfoot Hbudget] & Hsafe').
    destruct (buffered_environment_spatial _ _ _ _ _ _ _ Henv') as (rc' & Hinner' & Hwhole').
    destruct (proj2 (memory_spatial_associative (resource_memory active rest) (resource_memory active frame)
      (resource_memory active local') rc') (ex_intro _ rf (conj Hrf Hinner'))) as (combined' & Hfl' & Hrc').
    destruct (proj1 (memory_spatial_associative pj' (resource_memory active rest) combined' whole')
      (ex_intro _ rc' (conj Hrc' Hwhole'))) as (pool' & Hpool' & Houter').
    assert (HJ' : persistent_full_satisfies active t pool' J').
    { destruct (pool_join active t J R pj' rest pool' Hpool' (buffered_pool_models _ _ _ _ _ _ _ _ Henv')) as (r & Er & Hr).
      - apply (proj1 (future_satisfies_agrees _ _ R s t
          (fun x Hx => block_step_unmodified _ _ _ _ _ _ Hprogram x (fun Hm => Hvars x Hm Hx)) rest)), HR.
      - exists r; split; [exact Er |apply Hin, Hr]. }
    exists local', pool'; split; [|split].
    + eapply buffered_environment_intro; [exact HJ' |exact (buffered_whole_free _ _ _ _ _ _ _ _ Henv') |exact Hfl' |exact Houter'].
    + constructor; [|exact Hbudget]. intros l [Hl |Hl].
      * apply (spatial_merge_domain _ _ _ (proj2 Hpool')) in Hl. destruct Hl as [Hl |Hl].
        -- destruct (Hfoot l (or_introl Hl)) as [H |H]; [left; apply (spatial_merge_domain _ _ _ (proj2 Hpool)); auto |auto].
        -- left; apply (spatial_merge_domain _ _ _ (proj2 Hpool)); auto.
      * destruct (Hfoot l (or_intror Hl)) as [H |H]; [left; apply (spatial_merge_domain _ _ _ (proj2 Hpool)); auto |auto].
    + apply IHn; [exact Hsafe' |]. intros x Hx; apply Hvars, (proj1 (proj2 (block_step_subset _ _ _ _ _ _ Hprogram))), Hx.
  - intros actor whole' Hflush.
    destruct (buffered_environment_flush _ _ _ _ _ _ _ _ _ Henv Hflush)
      as (local' & frame' & pool' & Hupdate & Henv' & Hfuture').
    exists local', frame', pool'; split; [exact Hupdate |split; [exact Henv' |]].
    apply IHn; [|exact Hvars]. eapply block_safe_future; [exact Hfuture' |].
    apply block_safe_weaken_one; eapply block_safe_future; eassumption.
Qed.

Theorem block_invariant_frame_valid active J R J' P c Q :
  persistent_entails active J' (A.Spatial J R) -> persistent_entails active (A.Spatial J R) J' ->
  block_valid active J P c Q -> frame_variable_condition c R -> block_valid active J' P c Q.
Proof.
  intros Hout Hin [Hstruct Hvalid] Hvars; split; [exact Hstruct |]. intros s local HP n.
  eapply block_safe_invariant_frame; eauto.
Qed.
