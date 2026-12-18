From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages OperationalSemantics Assertions AssertionSemantics
  PersistentAssertions PersistentRules GeneralizedFlushing Specifications OwnedSafety OwnedCalculus
  OwnedFenceExamples OwnedContainerEntailments AssertionUnits AssertionAlgebra.
From WMLR Require Import AssertionDerivation OwnedAssertionRules.
Import ListNotations.

(** Independent classification of the dissertation's derived axioms.
    These are derivations in the existing calculus, not new constructors.
    A right temporal wand is written [TemporalWandRight conclusion suffix]. *)
Lemma alternative_temporal_wand_elim active post suffix :
  persistent_entails active (A.Temporal (A.TemporalWandRight post suffix) suffix) post.
Proof.
  intros s r (a & b & Htm & HW & HB).
  exact (HW a (GeneralizedRefl _ _) b r HB Htm).
Qed.

Theorem owned_derive_fence_backward active invariant post annotation :
  owned_derivation active invariant
    (A.TemporalWandRight post (A.Barrier annotation))
    (C.Prim (C.Common S.Fence) annotation) post.
Proof.
  eapply OwnedConsequence; [intros s r H; exact H |apply owned_derive_fence_after
    |apply alternative_temporal_wand_elim].
Qed.

(** LOCK-G retains the invariant explicitly. Acquire under the
    strong left frame and project the postcondition to temporal composition. *)
Theorem owned_derive_lock_after active invariant pre owner :
  owned_derivation active invariant pre (C.Prim C.Lock (EVal (Z.pos owner)))
    (A.Temporal pre (A.Temporal (A.Spatial (A.Lock (EVal (Z.pos owner))) invariant)
      (A.Barrier (EVal (Z.pos owner))))).
Proof.
  eapply owned_assertion_consequence with (pre' := A.Strong pre A.Emp);
    [apply (AssertUnitRight active SepStrong Backward)
    |apply OwnedFrameStrong; [apply OwnedLock |intros x H; contradiction]
    |apply AssertStrongTemporal].
Qed.

Theorem owned_derive_lock_backward active invariant post owner :
  owned_derivation active invariant
    (A.TemporalWandRight post
      (A.Temporal (A.Spatial (A.Lock (EVal (Z.pos owner))) invariant)
        (A.Barrier (EVal (Z.pos owner)))))
    (C.Prim C.Lock (EVal (Z.pos owner))) post.
Proof.
  eapply OwnedConsequence; [intros s r H; exact H |apply owned_derive_lock_after
    |apply alternative_temporal_wand_elim].
Qed.

Theorem owned_derive_unlock_after_empty active pre owner :
  owned_derivation active A.Emp
    (A.Spatial pre (A.Lock (EVal (Z.pos owner))))
    (C.Prim C.Unlock (EVal (Z.pos owner)))
    (A.Temporal pre (A.Barrier (EVal (Z.pos owner)))).
Proof.
  eapply OwnedConsequence; [apply container_spatial_comm |apply OwnedUnlock |intros s r H; exact H].
  intros s r H; apply (proj2 (assertion_unit_spatial_left _ _ _ _)),H.
Qed.

Theorem owned_derive_unlock_backward_empty active post owner :
  owned_derivation active A.Emp
    (A.Spatial (A.TemporalWandRight post (A.Barrier (EVal (Z.pos owner))))
      (A.Lock (EVal (Z.pos owner))))
    (C.Prim C.Unlock (EVal (Z.pos owner))) post.
Proof.
  eapply OwnedConsequence; [intros s r H; exact H |apply owned_derive_unlock_after_empty
    |apply alternative_temporal_wand_elim].
Qed.

Theorem owned_derive_lock_empty_strong active owner :
  owned_derivation active A.Emp A.Emp (C.Prim C.Lock (EVal (Z.pos owner)))
    (A.Spatial (A.Lock (EVal (Z.pos owner))) (A.Barrier (EVal (Z.pos owner)))).
Proof.
  eapply OwnedConsequence; [intros s r H; exact H |apply OwnedLock |].
  intros s r H; apply assertion_lock_barrier_temporal_spatial.
  eapply container_temporal_mono; [|intros t a HB; exact HB |exact H].
  intros t a HL; apply (proj1 (assertion_unit_spatial_right _ _ _ _)),HL.
Qed.

Theorem owned_derive_unlock_empty_strong active owner :
  owned_derivation active A.Emp (A.Lock (EVal (Z.pos owner)))
    (C.Prim C.Unlock (EVal (Z.pos owner))) (A.Barrier (EVal (Z.pos owner))).
Proof.
  eapply OwnedConsequence with (pre' := A.Spatial A.Emp (A.Lock (EVal (Z.pos owner)))).
  - intros s r H; apply (proj2 (assertion_unit_spatial_left _ _ _ _)),H.
  - apply owned_derive_unlock_after_empty.
  - intros s r H; apply (proj1 (assertion_unit_temporal_left _ _ _ _)),H.
Qed.

(** The replacement for LOCKED/ATOMIC keeps the body under the SAME
    invariant. It cannot import an arbitrary proof under invariant emp.
    The entailment is exactly the already-proved transferring UNLOCK premise. *)
Theorem owned_derive_locked_wrapper active invariant pre body returned post owner :
  owned_derivation active invariant
    (A.Temporal pre (A.Temporal (A.Spatial (A.Lock (EVal (Z.pos owner))) invariant)
      (A.Barrier (EVal (Z.pos owner))))) body
    (A.Spatial (A.Lock (EVal (Z.pos owner))) returned) ->
  persistent_entails active (A.Temporal returned (A.Barrier (EVal (Z.pos owner))))
    (A.Spatial invariant post) ->
  owned_derivation active invariant pre
    (C.Seq (C.Prim C.Lock (EVal (Z.pos owner)))
      (C.Seq body (C.Prim C.Unlock (EVal (Z.pos owner))))) post.
Proof.
  intros Hbody Hrestore; eapply OwnedSequence; [apply owned_derive_lock_after |].
  eapply OwnedSequence; [exact Hbody |apply OwnedUnlock,Hrestore].
Qed.
