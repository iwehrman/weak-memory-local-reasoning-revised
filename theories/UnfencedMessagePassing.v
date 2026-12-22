From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine Assertions AssertionSemantics PersistentAssertions PersistentRules
  Specifications SpatialExchange PrivateOwnership AssertionAlgebra AssertionDerivation AssertionSoundness ExecutionExamples
  BufferedPoolCandidate BufferedPoolCalculus BufferedDekkerResources BufferedDekkerVerification.
Import ListNotations.
Local Open Scope Z_scope.
Module S := Sequential.
Module C := Concurrent.

(** Message passing with no fence and no lock. Machine syntax only. *)
Definition mp_writer : C.command := C.Seq (store_command 1 1 1) (store_command 1 2 1).
Definition mp_reader : C.command := C.Seq (load_command 2 2 0%nat) (load_command 2 1 1%nat).
Definition mp_unfenced : C.command := C.Parallel mp_writer mp_reader.

(** Cell 1 is the data and cell 2 the flag. Cells 3, 4, 5 record the
    writer's position; cells 6 and 7 record whether the reader has seen the
    flag. None of the five is accessed by the program. *)
Local Arguments BD.Cell _%_positive _%_Z.
Local Arguments BD.History _%_positive _%_Z _ _%_Z.
Local Arguments BD.Ordered _%_positive _%_Z _%_positive _%_Z _ _%_Z _%_Z.
Local Arguments BDV.Store _ _%_positive _%_Z.
Local Arguments BDV.Load _ _%_positive _.

Module MP.
Definition token (l : positive) := BD.Cell l 0.
Definition initial := BD.Sep (BD.Sep (token 4) (BD.Sep (token 5) (token 6)))
  (BD.Sep (BD.Cell 1 0) (BD.Cell 2 0)).
Definition data_written := BD.Sep (BD.Sep (token 3) (BD.Sep (token 5) (token 6)))
  (BD.Sep (BD.History 1 0 false 1) (BD.Cell 2 0)).
Definition flag_written := BD.Sep (BD.Sep (token 3) (BD.Sep (token 4) (token 6)))
  (BD.Ordered 1 0 2 0 false 1 1).
Definition received := BD.Sep (BD.Sep (token 3) (BD.Sep (token 4) (token 7)))
  (BD.Sep (BD.Cell 1 1) (BD.Cell 2 1)).
Definition invariant := BD.Or initial (BD.Or data_written (BD.Or flag_written received)).
(** Two copies of one cell: a description of nothing. *)
Definition impossible := BD.Sep (token 6) (token 6).
Definition saw_flag (value : option Z) := match value with Some 1 => token 6 | _ => token 7 end.
Definition saw_data (value : option Z) := match value with Some 1 => token 6 | _ => impossible end.

Definition J := BD.assertion invariant.
Definition own (l : positive) := BD.assertion (token l).
Definition reads (x : ident) v := A.Pure (BEq (EVar x) (EVal v)).
(** The reader finishes with the flag unseen, or with both values seen. *)
Definition reader_post := A.Or (A.And (reads 0%nat 1) (A.And (reads 1%nat 1) (own 6))) (A.And (reads 0%nat 0) (own 7)).
End MP.

Definition mp_derivation := buffered_derivation BD.active MP.J.

Theorem mp_writer_derived : mp_derivation (MP.own 3) mp_writer (MP.own 5).
Proof.
  eapply BufferedSequence with (M := MP.own 4); apply BufferedAtomic.
  - exact (BDV.certificate_sound MP.invariant (MP.token 3) (BDV.Store false 1 1) (fun _ => MP.token 4) eq_refl).
  - exact (BDV.certificate_sound MP.invariant (MP.token 4) (BDV.Store false 2 1) (fun _ => MP.token 5) eq_refl).
Qed.

Lemma pure_frame active b P :
  persistent_entails active (A.And (A.Pure b) P) (A.Spatial (A.And (A.Pure b) A.Emp) P) /\
  persistent_entails active (A.Spatial (A.And (A.Pure b) A.Emp) P) (A.And (A.Pure b) P).
Proof.
  split.
  - intros s r [Hb HP].
    destruct (assertion_derivation_sound _ _ _ (AssertUnitLeft active SepSpatial Backward P) s r HP) as (e & l & Hs & He & Hl).
    exists e,l; split; [exact Hs |]. split; [split; assumption |exact Hl].
  - intros s r (e & l & Hs & [Hb He] & Hl). split; [exact Hb |].
    apply (assertion_derivation_sound _ _ _ (AssertUnitLeft active SepSpatial Forward P)). exists e,l; auto.
Qed.

Lemma mp_impossible s r : ~ persistent_models BD.active s r (BD.assertion MP.impossible).
Proof.
  intros H. destruct H as (a & b & [[[D _] _] _] & Ha & Hb).
  destruct (BD.cell_shape _ _ _ _ Ha) as [[EA _] _], (BD.cell_shape _ _ _ _ Hb) as [[EB _] _].
  apply (D 6%positive); left; exists 0; [rewrite EA |rewrite EB]; reflexivity.
Qed.

Lemma mp_load_data P Q v :
  buffered_atomic_premise BD.active MP.J P (S.Load 1%nat (EVal 1)) (EVal 2) Q ->
  mp_derivation (A.And (MP.reads 0%nat v) P) (load_command 2 1 1%nat) (A.And (MP.reads 0%nat v) Q).
Proof.
  intros H. eapply BufferedConsequence; [apply pure_frame | |apply pure_frame].
  apply BufferedFrame; [apply BufferedAtomic,H |]. vm_compute; intuition congruence.
Qed.

Theorem mp_reader_derived : mp_derivation (MP.own 7) mp_reader MP.reader_post.
Proof.
  eapply BufferedSequence with (M := A.Or (A.And (MP.reads 0%nat 1) (MP.own 6)) (A.And (MP.reads 0%nat 0) (MP.own 7))).
  - apply BufferedAtomic.
    exact (BDV.certificate_sound MP.invariant (MP.token 7) (BDV.Load true 2 0%nat) MP.saw_flag eq_refl).
  - apply BufferedDisjunction.
    + eapply BufferedConsequence; [intros s r H; exact H | |].
      * apply mp_load_data.
        exact (BDV.certificate_sound MP.invariant (MP.token 6) (BDV.Load true 1 1%nat) MP.saw_data eq_refl).
      * intros s r [H0 [H1 |[_ H1]]]; [left; split; assumption |exfalso; exact (mp_impossible _ _ H1)].
    + eapply BufferedConsequence; [intros s r H; exact H | |].
      * apply mp_load_data.
        exact (BDV.certificate_sound MP.invariant (MP.token 7) (BDV.Load true 1 1%nat) (fun _ => MP.token 7) eq_refl).
      * intros s r [H0 [[_ H1] |[_ H1]]]; right; split; assumption.
Qed.

Theorem mp_derived : mp_derivation (A.Spatial (MP.own 3) (MP.own 7)) mp_unfenced
  (A.Spatial (MP.own 5) MP.reader_post).
Proof.
  apply BufferedParallel; [apply mp_writer_derived |apply mp_reader_derived | | |];
    vm_compute; intuition congruence.
Qed.

Theorem mp_post_excludes_stale s r :
  persistent_models BD.active s r (A.Spatial (MP.own 5) MP.reader_post) -> s 0%nat = 1 -> s 1%nat = 1.
Proof.
  intros (a & b & _ & _ & [[_ [H _]] |[H _]]) E.
  - change (Z.eqb (s 1%nat) 1 = true) in H; apply Z.eqb_eq,H.
  - change (Z.eqb (s 0%nat) 0 = true) in H; rewrite E in H; discriminate.
Qed.
