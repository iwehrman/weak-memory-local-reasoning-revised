From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing FrameDecomposition OperationalSemantics ProgramSteps
  Assertions AssertionSemantics ConcreteAssertions PersistentAssertions Safety Specifications
  TemporalSafety InvariantFragment OwnedSafety OwnedResources OwnedRules OwnedParallel OwnedPrimitives
  OwnedStructural OwnedHeapResources OwnedHeap OwnedCommonSplit CommonLaws CommonAlgebra.
Import ListNotations.

Section Rules.
Variable active : processor_domain.
Variable mode : ownership_mode.
Variable J : A.assertion.

Theorem common_frame R P c Q :
  invariant_fragment J -> frame_variable_condition c R ->
  valid_in active mode J P c Q ->
  valid_in active mode J (A.Strong R P) c (A.Strong R Q).
Proof.
  intros HJ V H s r (u & v & [S T] & A & B) n.
  eapply owned_common_frame_post with (retained := u) (local := v)
    (frame_assertion := R) (post := Q); [|exact HJ |apply H,B |exact V |exact A |exact S |exact T].
  intros t a b out X Y L M. exists a,b; auto.
Qed.

Theorem common_frame_seq R P c Q d F :
  invariant_fragment J -> frame_variable_condition c R ->
  valid_in active mode J P c Q ->
  valid_in active mode J (A.Strong R Q) d F ->
  valid_in active mode J (A.Strong R P) (C.Seq c d) F.
Proof.
  intros HJ V H K. eapply owned_sequence_valid; [eapply common_frame; eassumption |exact K].
Qed.
End Rules.

(** In particular a fence or acquisition starts at emp. Frame at the
    common unit and project the common post to its temporal component.
    This argument uses neither mode weakening nor temporal framing. *)
Theorem common_emp_frame active mode J R c Q :
  invariant_fragment J -> frame_variable_condition c R ->
  valid_in active mode J A.Emp c Q ->
  valid_in active mode J R c (A.Temporal R Q).
Proof.
  intros HJ V H s r P n.
  destruct (proj2 (common_unit_right active s R r) P) as (a & b & [S T] & A & B).
  apply (owned_common_frame_post active mode J n c s b Q a r R);
    [|exact HJ |apply H,B |exact V |exact A |exact S |exact T].
  intros t u v out _ U X Y. exists u,v; auto.
Qed.

Corollary common_fence_after active mode J R i :
  invariant_fragment J ->
  valid_in active mode J R (C.Prim (C.Common S.Fence) i) (A.Temporal R (A.Barrier i)).
Proof.
  intro H. apply common_emp_frame; [exact H |intros x X; contradiction |apply owned_fence_valid].
Qed.

Corollary common_lock_after active mode J R owner :
  two_active_processors active -> invariant_fragment J ->
  valid_in active mode J R (C.Prim C.Lock (EVal (Z.pos owner)))
    (A.Temporal R (A.Temporal (A.Spatial (A.Lock (EVal (Z.pos owner))) J)
      (A.Barrier (EVal (Z.pos owner))))).
Proof.
  intros T H. apply common_emp_frame; [exact H |intros x X; contradiction |apply owned_lock_valid; assumption].
Qed.
