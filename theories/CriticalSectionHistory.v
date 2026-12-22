From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  OperationalSemantics ExecutionExamples Assertions AssertionSemantics
  PersistentAssertions PersistentRules Safety TemporalSafety RegionalResources
  OwnedSafety InvariantFragment OwnedAcceptance OwnedCalculus OwnedAdequacy
  OwnedRules OwnedDerivedRules OwnedAssertionRules AssertionDerivation AssertionDerivedRules
  AssertionUnits TemporalFrameApart TemporalFrameAddresses CommandGuards WriteOrder
  RepairedExamples BufferedDekkerResources.
Import ListNotations.
Local Open Scope Z_scope.

(** One temporal frame carries a private cell's old value across a whole
    critical section, release included. The frame overlaps the thread's own
    pending write, so no other frame rule could set it aside in one step.
    The last theorem shows that the variable condition is needed. *)

Definition new_write := A.LeadsTo (EVal 1) (EVal 1) (EVal 1).
Definition old_cell := writer_points_to (EVal 1) (EVal 0).
Definition other_cell := writer_points_to (EVal 2) (EVal 0).
Definition write_read := A.And new_write (A.Pure (BEq (EVar 0%nat) (EVal 1))).
Definition lock_and_other := A.Spatial (A.Lock (EVal 1)) other_cell.
Definition read_locked := C.Seq acceptance_acquire (C.Seq (load_command 1 1 0%nat) acceptance_release).
Lemma critical_read_derived : owned_derivation two_processors other_cell new_write read_locked write_read.
Proof.
  eapply OwnedSequence with (middle:=A.Spatial lock_and_other new_write).
  - eapply owned_assertion_consequence.
    + apply (AssertUnitRight two_processors SepSpatial Backward).
    + apply OwnedFrameSP; [apply (OwnedLock _ _ 1%positive)|intros x H; contradiction].
    + eapply AssertTrans; [apply AssertSpatialComm |].
      apply (AssertSeparateMono two_processors SepSpatial);
        [apply assert_derive_barrier_suffix |apply AssertRefl].
  - eapply OwnedSequence with (middle:=A.Spatial lock_and_other write_read).
    + apply OwnedFrameSP; [apply OwnedLoad |]; vm_compute; intuition congruence.
    + eapply owned_assertion_consequence; [apply AssertSpatialComm | |].
      * apply OwnedFrameSP; [apply owned_assertion_return_invariant |intros x H; contradiction].
      * apply (AssertUnitRight two_processors SepSpatial Forward).
Qed.

Theorem critical_read_history_derived : owned_derivation two_processors other_cell (A.Temporal old_cell new_write) read_locked (A.Temporal old_cell write_read).
Proof.
  apply OwnedFrameTM; [right |apply critical_read_derived |vm_compute; intuition congruence].
  eapply address_guard_apart_valid; [apply GuardBoth; apply AddrCell|].
  intros s b [<-|[]]; reflexivity.
Qed.

Example critical_read_releases : ~ unlock_free read_locked.
Proof. intros [_ [_ H]]; exact H. Qed.

Definition pool := BD.cell 2%positive 0.
Definition loc := BD.history 1%positive 0 false 1.
Definition start := BD.mem (BD.join pool loc).
Example critical_read_history_runs s :
  persistent_full_satisfies two_processors s (BD.mem pool) other_cell /\
  persistent_models two_processors s (BD.full loc) (A.Temporal old_cell new_write) /\
  memory_spatial (BD.mem pool) (resource_memory two_processors (BD.full loc)) start /\
  lock_free start /\
  exists n t f, execution two_processors n read_locked s start halt t f /\ t 0%nat = 1.
Proof.
  split; [exists (BD.full pool); split; [reflexivity |apply BD.full_cell]|].
  split; [exact (proj1 (BD.full_history s 1%positive 0 false 1))|].
  split; [exact (BD.join_spatial pool loc eq_refl) |]. split; [intros i H; exact H|].
  set (fl := flush_write start 1%positive 1%positive 1 []).
  set (ac := acquire two_processors fl 1%positive).
  set (t := update s 0%nat 1).
  eexists; exists t, (release ac); split; [|reflexivity].
  eapply ExecuteNext with (middle:=fl) (t:=s).
  { apply StepFlush; eapply FlushWrite with (i:=1%positive); [left; reflexivity |intros H; exact H |reflexivity]. }
  eapply ExecuteNext with (middle:=ac) (t:=s).
  { apply StepSeq. eapply StepPrimitive with (i:=1%positive); [reflexivity|].
    apply PrimitiveLock; [left; reflexivity|reflexivity|intros i H; exact H]. }
  eapply ExecuteNext; [apply StepSeqDone|].
  eapply ExecuteNext with (middle:=ac) (t:=t).
  { apply StepSeq. eapply StepPrimitive with (i:=1%positive); [reflexivity|].
    apply PrimitiveLoad; [left; reflexivity |intros [_ H]; apply H; reflexivity|reflexivity]. }
  eapply ExecuteNext; [apply StepSeqDone|].
  eapply ExecuteNext; [|constructor].
  eapply StepPrimitive with (i:=1%positive); [reflexivity|].
  apply PrimitiveUnlock; [left; reflexivity|reflexivity|].
  split; [left; reflexivity|intros i; reflexivity].
Qed.
Definition set1 := C.Prim (C.Common (S.Assign 0%nat (EVal 1))) (EVal 1).
Definition old := A.And (A.Pure (BEq (EVar 0%nat) (EVal 0))) A.Emp.
Theorem frame_variable_condition_needed :
  owned_derivation two_processors A.Emp A.Emp set1 A.Emp /\
  ~ owned_valid two_processors A.Emp old set1 (A.Temporal old A.Emp).
Proof.
  split.
  - exact (OwnedAssign two_processors A.Emp A.Emp 0%nat (EVal 1) (EVal 1)
      ltac:(intros H; contradiction)).
  - intro V. set (s := fun _ : ident => 0). set (t := update s 0%nat 1).
    assert (Step : execution two_processors 1 set1 s empty_memory halt t empty_memory).
    { eapply ExecuteNext; [|constructor].
      eapply StepPrimitive with (i:=1%positive); [reflexivity|apply PrimitiveAssign; left; reflexivity]. }
    assert (J0 : persistent_full_satisfies two_processors s empty_memory A.Emp).
    { exists (exist _ (Generalized empty_memory two_processors) (empty_full_valid two_processors)); split.
      - reflexivity.
      - split; [intros; reflexivity|]. split; [intros; reflexivity|intros i H; exact H]. }
    destruct (owned_valid_adequacy _ _ _ _ _ 1%nat s empty_memory halt t empty_memory (bare_resource two_processors) _
      acceptance_two_active (InvariantEmp) V (conj eq_refl (bare_resource_models two_processors s)) J0
      ltac:(intros i H; exact H) (proj1 (spatial_empty_right empty_generalized)) Step) as [_ End].
    destruct (End ltac:(eexists;reflexivity)) as (l & p & _ & (a & b & _ & [F _] & _) & _).
    discriminate.
Qed.
