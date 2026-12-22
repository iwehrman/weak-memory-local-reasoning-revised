From Stdlib Require Import List Arith Lia ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing FrameDecomposition OperationalSemantics ProgramSteps
  Assertions AssertionSemantics PersistentAssertions PersistentRules AssertionSubstitution Specifications Safety TemporalSafety
  InvariantFragment OwnedSafety FlushAttribution BufferedPoolCandidate BufferedPoolResources
  BufferedPoolCalculus BufferedPoolAdequacy AtomicBlocks BlockReduction BlockPoolSafety BlockPoolRules.
Import ListNotations.

(** The lock-free calculus with two more rules: [BlockAtomic], for a body
    protected by the machine's global lock, and [BlockInvariantFrame], which
    adds an untouched part to the shared resource. The parallel rule now also asks
    that the branches with blocks keep to their own processors. *)
Inductive block_derivation active : A.assertion -> A.assertion -> C.command -> A.assertion -> Prop :=
| BlockPrimitiveRule J P p annotation Q : buffered_derivation active J P (C.Prim (C.Common p) annotation) Q ->
    block_derivation active J P (C.Prim (C.Common p) annotation) Q
| BlockAtomic J P i body Q : block_premise active J P i body Q -> block_derivation active J P (block i body) Q
| BlockSequence J P M Q first second : block_derivation active J P first M -> block_derivation active J M second Q ->
    block_derivation active J P (C.Seq first second) Q
| BlockConsequence J P P' c Q' Q : persistent_entails active P P' ->
    block_derivation active J P' c Q' -> persistent_entails active Q' Q -> block_derivation active J P c Q
| BlockDisjunction J P P' c Q : block_derivation active J P c Q -> block_derivation active J P' c Q ->
    block_derivation active J (A.Or P P') c Q
| BlockChoice J P left right Q : block_derivation active J P left Q -> block_derivation active J P right Q ->
    block_derivation active J P (C.Choice left right) Q
| BlockLoopRule J P body : block_derivation active J P body P -> block_derivation active J P (C.Loop body) P
| BlockExists J P c Q x : ~ In x (A.fv J) -> ~ In x (C.fv c) -> ~ In x (A.fv Q) ->
    block_derivation active J P c Q -> block_derivation active J (A.Exists x P) c Q
| BlockFrame J P c Q R : block_derivation active J P c Q -> frame_variable_condition c R ->
    block_derivation active J (A.Spatial R P) c (A.Spatial R Q)
| BlockParallelRule J LP left LQ RP right RQ :
    block_derivation active J LP left LQ -> block_derivation active J RP right RQ ->
    parallel_variable_condition (Build_concurrent_specification J LP left LQ) (Build_concurrent_specification J RP right RQ) ->
    frame_variable_condition left J -> frame_variable_condition right J -> processors_apart left right ->
    block_derivation active J (A.Spatial LP RP) (C.Parallel left right) (A.Spatial LQ RQ)
| BlockInvariantFrame J R J' P c Q :
    persistent_entails active J' (A.Spatial J R) -> persistent_entails active (A.Spatial J R) J' ->
    block_derivation active J P c Q -> frame_variable_condition c R -> block_derivation active J' P c Q.

Theorem block_calculus_sound active J P c Q : block_derivation active J P c Q -> block_valid active J P c Q.
Proof.
  induction 1.
  - apply block_lift_primitive, buffered_calculus_sound; assumption.
  - apply block_rule_valid; assumption.
  - eapply block_sequence_valid; eassumption.
  - eapply block_consequence_valid; eassumption.
  - apply block_disjunction_valid; assumption.
  - apply block_choice_valid; assumption.
  - apply block_loop_valid; assumption.
  - apply block_exists_valid; assumption.
  - apply block_spatial_frame_valid; assumption.
  - apply block_parallel_valid; assumption.
  - eapply block_invariant_frame_valid; eassumption.
Qed.

Lemma block_safe_execution active J n c s m c' s' m' : block_execution active n c s m c' s' m' ->
  forall k local pool Q, block_safe active J (n + S k) c s local Q ->
    buffered_environment active DisjointMode J s local pool (empty_resource_value active) m ->
    exists local' pool', block_safe active J (S k) c' s' local' Q /\
      buffered_environment active DisjointMode J s' local' pool' (empty_resource_value active) m'.
Proof.
  induction 1; intros k local pool Q Hsafe Henv; [eauto |].
  destruct H as [[action Hstep] |(-> & -> & actor & Hflush)].
  - destruct (block_safe_program_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsafe Henv Hstep) as (l & p & Henv' & _ & Hsafe').
    eapply IHblock_execution; eassumption.
  - destruct (proj2 (proj2 (proj2 (Hsafe local (GeneralizedRefl _ _)) _ _ _ Henv)) _ _ Hflush)
      as (l & f & p & Hupdate & Henv' & Hsafe').
    assert (E : f = empty_resource_value active).
    { destruct Hupdate as [(_ & E & _) |[(_ & E & _) |(_ & _ & HF & _)]]; [exact E |exact E |].
      exfalso; exact (empty_buffer_cannot_flush active actor (resource_memory active (empty_resource_value active)) _ eq_refl HF). }
    subst f; eapply IHblock_execution; eassumption.
Qed.

(** Adequacy speaks about the machine itself, whose lock, body and unlock
    are separate steps interleaved with everything else. *)
Theorem block_valid_adequacy active J P c Q : block_valid active J P c Q ->
  forall n s whole last t final local pool,
    persistent_models active s local P -> persistent_full_satisfies active s pool J ->
    memory_spatial pool (resource_memory active local) whole -> lock_free whole ->
    execution active n c s whole last t final ->
    ~ abort active last (State t final) /\
    (terminal last -> exists local' pool', memory_spatial pool' (resource_memory active local') final /\
      lock_free final /\ persistent_full_satisfies active t pool' J /\ persistent_models active t local' Q).
Proof.
  intros [Hstruct Hvalid] n s whole last t final local pool HP HJ Hsp Hfree Hrun.
  pose proof (buffered_empty_frame_intro _ _ _ _ _ _ HJ Hsp Hfree) as Henv.
  assert (Hsafe : block_program_safe active n c s whole).
  { intros k d v q _ Hexec. destruct (block_safe_execution _ _ _ _ _ _ _ _ _ Hexec 0 local pool Q (Hvalid s local HP _) Henv)
      as (l & p & Hs & He). eapply block_safe_no_abort; eassumption. }
  destruct (block_reduction _ _ _ _ _ _ _ _ c s whole Hrun) as (Hok & k & d & v & q & Hk & Hexec & Hrel).
  - constructor; [split; [reflexivity |split; reflexivity] |exact Hfree |exact Hfree].
  - exact Hstruct.
  - exact Hsafe.
  - split; [exact Hok |]. intros Hlast.
    destruct (related_terminal _ _ _ _ _ _ _ Hrel Hlast) as (-> & (Es & Eh & Eb) & Hf).
    destruct (block_safe_execution _ _ _ _ _ _ _ _ _ Hexec 0 local pool Q (Hvalid s local HP _) Henv) as (l & p & Hs & He).
    destruct (buffered_empty_frame_elim _ _ _ _ _ _ He) as [[Hc [Hh [Hb Hblk]]] [Hf' HJ']].
    assert (Hag : forall xs, agrees xs v t) by (intros xs x _; symmetry; apply Es).
    exists l, p; split; [|split; [exact Hf |split]].
    + split; [exact Hc |]. split; [intros x; rewrite Eh; apply Hh |]. split; [intros j; rewrite Eb; apply Hb |].
      intros j; rewrite <- Hblk; split; intros H; exfalso; [exact (Hf j H) |exact (Hf' j H)].
    + eapply persistent_full_agrees; [apply Hag |exact HJ'].
    + apply (proj1 (future_satisfies_agrees _ _ Q v t (Hag _) l)). eapply block_safe_terminal; eassumption.
Qed.

Corollary block_derivation_adequacy active J P c Q : block_derivation active J P c Q ->
  forall n s whole last t final local pool,
    persistent_models active s local P -> persistent_full_satisfies active s pool J ->
    memory_spatial pool (resource_memory active local) whole -> lock_free whole ->
    execution active n c s whole last t final ->
    ~ abort active last (State t final) /\
    (terminal last -> exists local' pool', memory_spatial pool' (resource_memory active local') final /\
      lock_free final /\ persistent_full_satisfies active t pool' J /\ persistent_models active t local' Q).
Proof. intros H; apply block_valid_adequacy, block_calculus_sound, H. Qed.
