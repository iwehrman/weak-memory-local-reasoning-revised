From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation RepairedSeparation
  OperationalSemantics ExecutionExamples Assertions AssertionSemantics ConcreteAssertions RepairedAssertions
  PersistentAssertions PersistentRules AssertionSubstitution Safety Specifications TemporalSafety RegionalResources
  InvariantFragment OwnedSafety OwnedHeap OwnedCalculus OwnedDerivedRules StrongTemporalCounterexample
  OwnedContainerEntailments OwnedContainer OwnedContainerDerivation.
From WMLR Require Import AssertionDerivation AssertionDerivedRules AssertionRearrangements
  AssertionClientRules OwnedAssertionRules OwnedContainerAssertions OwnedLoopRules OwnedRetryRules.
Import ListNotations.

Definition container_done value := BEq (EVar 1) (EVal value).
Definition container_retry_invariant pre post :=
  A.Or (A.And pre (A.Pure (container_done 0%Z))) (A.And post (A.Pure (container_done 1%Z))).
Definition container_set_done value := C.Prim (C.Common (S.Assign 1 (EVal value))) (EVal 1%Z).
Definition container_retry attempt := C.Seq (container_set_done 0%Z)
  (C.while_do (EVal 1%Z) (container_done 0%Z) attempt).

Lemma container_models_update active p s r x value :
  ~ In x (A.fv p) -> persistent_models active s r p -> persistent_models active (update s x value) r p.
Proof.
  intros Hfresh HP; apply (proj1 (future_satisfies_agrees _ _ p s (update s x value)
    (agrees_update_irrelevant _ _ _ _ Hfresh) r)), HP.
Qed.

Lemma container_set_retry_derived pre post : ~ In 1 (A.fv pre) ->
  owned_derivation two_processors container_invariant pre (container_set_done 0%Z)
    (container_retry_invariant pre post).
Proof.
  intros Hfresh; eapply owned_assertion_consequence;
    [apply AssertRefl |apply owned_assertion_set_frame; [apply container_invariant_closed |exact Hfresh]
    |apply AssertOrLeft].
Qed.

Lemma container_set_finished_derived pre post : ~ In 1 (A.fv post) ->
  owned_derivation two_processors container_invariant post (container_set_done 1%Z)
    (container_retry_invariant pre post).
Proof.
  intros Hfresh; eapply owned_assertion_consequence;
    [apply AssertRefl |apply owned_assertion_set_frame; [apply container_invariant_closed |exact Hfresh]
    |apply AssertOrRight].
Qed.

Lemma container_retry_derived pre post attempt : ~ In 1 (A.fv pre) ->
  owned_derivation two_processors container_invariant pre attempt (container_retry_invariant pre post) ->
  owned_derivation two_processors container_invariant pre (container_retry attempt) post.
Proof.
  intros Hfresh Hattempt; eapply OwnedSequence; [apply container_set_retry_derived, Hfresh |].
  eapply owned_assertion_consequence; [apply AssertRefl |apply owned_assertion_while |].
  - eapply owned_assertion_consequence; [|exact Hattempt |apply AssertRefl].
    eapply AssertTrans; [apply assert_derive_and_comm |apply AssertOrCases].
    + eapply AssertTrans; [apply AssertAndRight |apply AssertAndLeft].
    + eapply AssertTrans with (q := A.Pure BFalse); [|apply AssertFalse].
      eapply assert_derive_boolean_clash with (b := container_done 0%Z) (c := container_done 1%Z).
      * apply AssertAndLeft.
      * eapply AssertTrans; [apply AssertAndRight |apply AssertAndRight].
      * intros s H G. change (Z.eqb (s 1) 0%Z = true) in H; apply Z.eqb_eq in H.
        change (Z.eqb (s 1) 1%Z = true) in G; rewrite H in G; discriminate.
  - eapply AssertTrans; [apply assert_derive_and_comm |apply AssertOrCases].
    + eapply AssertTrans with (q := A.Pure BFalse); [|apply AssertFalse].
      eapply assert_derive_boolean_clash with (b := BNot (container_done 0%Z)) (c := container_done 0%Z).
      * apply AssertAndLeft.
      * eapply AssertTrans; [apply AssertAndRight |apply AssertAndRight].
      * intros s H G; change (negb (eval_bexpr s (container_done 0%Z)) = true) in H.
        rewrite G in H; discriminate.
    + eapply AssertTrans; [apply AssertAndRight |apply AssertAndLeft].
Qed.

Lemma container_empty_release_derived :
  owned_derivation two_processors container_invariant
    (container_held (A.Spatial (container_flag 0%Z) A.Emp)) container_release A.Emp.
Proof.
  apply owned_assertion_unlock. eapply AssertTrans; [apply assert_derive_barrier_suffix |].
  apply (AssertSeparateMono two_processors SepSpatial); [apply AssertOrLeft |apply AssertRefl].
Qed.

Definition container_take_success := C.Seq (store_command 1%positive 1%positive 0%Z)
  (C.Seq container_release (container_set_done 1%Z)).
Definition container_take_failure := C.Seq container_release (container_set_done 0%Z).
Definition container_take_attempt := C.Seq container_acquire
  (C.Seq container_load_flag (C.if_then_else (EVal 1%Z) (container_guard 1%Z)
    container_take_success container_take_failure)).
Definition container_retry_take := container_retry container_take_attempt.

Theorem container_take_attempt_derived :
  owned_derivation two_processors container_invariant A.Emp container_take_attempt
    (container_retry_invariant A.Emp container_item).
Proof.
  eapply OwnedSequence with (middle := container_cases A.Emp container_item).
  - eapply owned_assertion_consequence; [apply AssertRefl |apply OwnedLock |apply container_assert_first_acquire].
  - eapply OwnedSequence; [apply container_read_cases_derived;
      cbn [container_item container_some_cell writer_points_to A.fv expr_fv fresh]; tauto |].
    apply OwnedChoice.
    + eapply OwnedSequence with (middle := container_held (A.Spatial (container_flag 1%Z) container_item)).
      * eapply owned_assertion_consequence; [apply container_assert_select_one |apply OwnedAssume |apply AssertRefl].
      * eapply OwnedSequence; [apply container_store_flag_derived |].
        eapply OwnedSequence; [apply owned_assertion_unlock,container_assert_remove_unlock |].
        apply container_set_finished_derived; cbn [container_item container_some_cell writer_points_to A.fv expr_fv fresh]; tauto.
    + eapply OwnedSequence with (middle := container_held (A.Spatial (container_flag 0%Z) A.Emp)).
      * eapply owned_assertion_consequence; [|apply OwnedAssume |apply AssertRefl].
        apply assert_derive_or_elim.
        -- eapply AssertTrans; [apply AssertAndLeft |apply AssertOrRight].
        -- eapply AssertTrans; [apply AssertAndRight |].
           eapply AssertTrans; [|apply AssertOrLeft].
           apply assert_derive_pure_implication; intros s H.
           change (negb (negb (eval_bexpr s (container_guard 1%Z))) = true).
           rewrite H; reflexivity.
      * eapply OwnedSequence; [apply container_empty_release_derived |].
        apply container_set_retry_derived; intros H; contradiction.
Qed.

Theorem container_retry_take_derived :
  owned_derivation two_processors container_invariant A.Emp container_retry_take container_item.
Proof. apply container_retry_derived; [intros H; contradiction |apply container_take_attempt_derived]. Qed.

Lemma container_history_heap active s r loc owner value :
  persistent_models active s r (container_history loc owner value) ->
  exists old, shared_heap (resource_memory active r) loc = Some old.
Proof.
  intros (a & b & [_ [[_ [Hheap _]] _]] & HA & [_ [HB |HB]]);
    apply container_some_cell_models in HA; destruct HA as [old HA];
    destruct (container_cell_shape _ _ _ _ _ HA) as (writer & Hi & Hah & _).
  - destruct HB as [Hbh _]; exists old; unfold resource_memory; rewrite Hheap.
    unfold heap_override; rewrite Hbh, Hah; apply heap_update_same.
  - destruct HB as [Hbh _]; exists value; unfold resource_memory; rewrite Hheap.
    unfold heap_override; rewrite Hbh, heap_update_same; reflexivity.
Qed.

Lemma container_item_history_disjoint s r :
  ~ persistent_models two_processors s r (A.Spatial container_item container_private_history).
Proof.
  intros (a & b & [[[Hdisjoint _] _] _] & HA & HB).
  apply container_some_cell_models in HA; destruct HA as [value HA].
  destruct (container_cell_shape _ _ _ _ _ HA) as (owner & Hi & Hheap & _).
  destruct (container_history_heap _ _ _ _ _ _ HB) as [old Hold].
  apply (Hdisjoint 2%positive); left; [exists value; rewrite Hheap; apply heap_update_same |exists old; exact Hold].
Qed.

(** Spatial framing retains disjoint ownership at reacquisition. Thus a full
    pool containing x is incompatible with the still privately owned x. *)
Lemma container_retry_acquire_entails :
  persistent_entails two_processors
    (A.Spatial container_private_history (A.Temporal (container_held container_invariant) (A.Barrier (EVal 1%Z))))
    (container_held (A.Spatial (container_flag 0%Z) container_private_history)).
Proof.
  intros s r H.
  assert (Hplain : persistent_models two_processors s r (A.Spatial container_private_history (container_held container_invariant))).
  { eapply container_spatial_mono; [intros t a Ha; exact Ha | |exact H].
    intros t a Ha; eapply stm_wand_free_barrier_elim;
      [cbn [container_held container_token container_invariant container_flag container_cell container_item container_some_cell writer_points_to wand_free]; tauto |exact Ha]. }
  apply container_spatial_comm in Hplain; apply container_spatial_assoc in Hplain.
  destruct Hplain as (token & payload & Hsp & Htoken & shared & private & Hinner & [HJ |HJ] & HP).
  - exists token,payload; split; [exact Hsp |]. split; [exact Htoken |exists shared,private; auto].
  - assert (Hfull : persistent_models two_processors s payload
      (A.Spatial (A.Spatial (container_flag 1%Z) container_item) container_private_history)).
    { exists shared,private; auto. }
    apply container_spatial_assoc in Hfull; destruct Hfull as (flag & rest & Hrest & HF & HX).
    exfalso; exact (container_item_history_disjoint s rest HX).
Qed.

Lemma container_retry_return_unlock_entails :
  persistent_entails two_processors
    (A.Temporal (A.Spatial (container_flag_history 1%Z) container_private_history) (A.Barrier (EVal 1%Z)))
    (A.Spatial container_invariant A.Emp).
Proof.
  intros s r H; apply (container_barrier_spatial two_processors (container_flag_history 1%Z) container_private_history 1%positive) in H;
    [|left; reflexivity |cbn [container_flag_history container_history container_some_cell container_write writer_points_to wand_free]; tauto
     |cbn [container_private_history container_history container_some_cell container_write writer_points_to wand_free]; tauto].
  apply persistent_spatial_emp_right; right.
  eapply container_spatial_mono; [| |exact H].
  - apply container_history_complete; left; reflexivity.
  - intros t a Ha; apply container_cell_some with (value := 9%Z).
    eapply container_history_complete; [left; reflexivity |exact Ha].
Qed.

Definition container_put_success := C.Seq (store_command 1%positive 1%positive 1%Z)
  (C.Seq container_release (container_set_done 1%Z)).
Definition container_put_failure := C.Seq container_release (container_set_done 0%Z).
Definition container_put_attempt := C.Seq container_acquire
  (C.Seq container_load_flag (C.if_then_else (EVal 1%Z) (container_guard 0%Z)
    container_put_success container_put_failure)).
Definition container_retry_put := container_retry container_put_attempt.

(** Retain the disjointness through the acquire barrier. Once drained,
    the private history is a cell, which rules out the full branch. *)
Lemma container_assert_retry_acquire :
  assertion_derivation two_processors
    (A.Strong container_private_history (A.Temporal (container_held container_invariant) (A.Barrier (EVal 1%Z))))
    (container_held (A.Spatial (container_flag 0%Z) (container_cell 2%positive 9%Z))).
Proof.
  eapply AssertTrans; [apply AssertStrongOverTemporalLeft |].
  eapply AssertTrans; [apply (AssertBarrierDistribute two_processors SepStrong Forward) |].
  eapply AssertTrans; [apply AssertStrongSpatial |].
  eapply AssertTrans with (q := A.Spatial (container_cell 2%positive 9%Z) (container_held container_invariant)).
  - apply (AssertSeparateMono two_processors SepSpatial);
      [apply container_assert_history_complete |apply assert_derive_barrier_suffix].
  - eapply AssertTrans; [apply assert_derive_spatial_rotate |].
    apply (AssertSeparateMono two_processors SepSpatial); [apply AssertRefl |].
    eapply AssertTrans; [apply (AssertOrSeparateRight two_processors SepSpatial Forward) |].
    apply assert_derive_or_elim; [apply AssertSpatialComm |].
    eapply AssertTrans; [apply assert_derive_spatial_rotate |].
    eapply AssertTrans with (q := A.Spatial (container_flag 1%Z) (A.Pure BFalse)).
    + apply (AssertSeparateMono two_processors SepSpatial); [apply AssertRefl |].
      eapply AssertTrans; [apply (AssertExistsSeparateRight two_processors SepSpatial Forward); cbn; tauto |].
      apply assert_derive_exists_elim; [cbn; tauto |apply assert_derive_cells_exclusive].
    + eapply AssertTrans; [apply (assert_derive_separate_pure_right two_processors SepSpatial) |apply AssertFalse].
Qed.

Theorem container_put_attempt_derived :
  owned_derivation two_processors container_invariant container_private_history container_put_attempt
    (container_retry_invariant container_private_history A.Emp).
Proof.
  eapply OwnedSequence with (middle := container_held (A.Spatial (container_flag 0%Z) (container_cell 2%positive 9%Z))).
  - eapply owned_assertion_consequence; [apply (AssertUnitRight two_processors SepStrong Backward)
      | |apply container_assert_retry_acquire].
    apply OwnedFrameStrong; [apply OwnedLock |intros x H; contradiction].
  - eapply OwnedSequence; [apply container_read_flag_derived; cbn; tauto |].
    apply OwnedChoice.
    + eapply OwnedSequence with (middle := container_held (A.Spatial (container_flag 0%Z) (container_cell 2%positive 9%Z))).
      * eapply owned_assertion_consequence; [|apply OwnedAssume |apply AssertRefl].
        eapply AssertTrans; [apply AssertAndLeft |apply AssertOrRight].
      * eapply OwnedSequence; [apply container_store_flag_derived |].
        eapply OwnedSequence; [apply owned_assertion_unlock,container_assert_return_unlock |].
        apply container_set_finished_derived; intros H; contradiction.
    + eapply OwnedSequence with (middle := A.Pure BFalse).
      * eapply owned_assertion_consequence; [|apply OwnedAssume |apply AssertRefl].
        eapply AssertTrans; [apply AssertAndRight |].
        eapply AssertTrans; [|apply AssertOrLeft].
        apply assert_derive_pure_implication; intros s H.
        change (negb (negb (eval_bexpr s (container_guard 0%Z))) = true). rewrite H; reflexivity.
      * eapply OwnedSequence; [apply owned_derive_unlock_false |].
        eapply owned_assertion_consequence; [apply AssertFalse |apply OwnedAssign,container_invariant_closed |apply AssertRefl].
Qed.

Theorem container_retry_put_derived :
  owned_derivation two_processors container_invariant container_private_history container_retry_put A.Emp.
Proof.
  apply container_retry_derived; [|apply container_put_attempt_derived].
  cbn [container_private_history container_history container_some_cell container_write writer_points_to A.fv expr_fv fresh]; tauto.
Qed.

Definition retrying_container_program := C.Seq container_retry_take
  (C.Seq (store_command 1%positive 2%positive 9%Z) container_retry_put).

Theorem container_retry_core_derived :
  owned_derivation two_processors container_invariant A.Emp retrying_container_program A.Emp.
Proof.
  eapply OwnedSequence; [apply container_retry_take_derived |].
  eapply OwnedSequence; [apply container_store_some_derived |apply container_retry_put_derived].
Qed.

Theorem owned_retrying_container_derived :
  owned_derivation two_processors container_invariant container_foreign retrying_container_program container_foreign.
Proof.
  eapply owned_assertion_consequence; [apply (AssertUnitRight two_processors SepSpatial Backward)
    | |apply (AssertUnitRight two_processors SepSpatial Forward)].
  apply OwnedFrameSP; [apply container_retry_core_derived |intros x _ H; contradiction].
Qed.
