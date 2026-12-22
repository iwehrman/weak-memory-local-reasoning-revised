From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation OperationalSemantics ExecutionExamples Assertions AssertionSemantics
  PersistentAssertions PersistentRules SpatialExchange TemporalSafety InvariantFragment
  OwnedSafety OwnedCalculus OwnedContainerEntailments BufferedDekkerResources WriteOrder.
Import ListNotations.
Local Open Scope Z_scope.

(** Order recorded among cells a thread owns determines what a load returns in
    the lock calculus. With spatial conjunction the same triple is invalid. *)

Definition data_history := hist 1%positive.
Definition flag_seen := A.And (hist 2%positive) (writer_points_to (EVal 2) (EVal 1)).
Definition load_data := load_command 2 1 0%nat.
Definition loaded_one := A.Pure (BEq (EVar 0%nat) (EVal 1)).
Theorem ordered_load_derived : owned_derivation two_processors A.Emp (A.Strong data_history flag_seen) load_data loaded_one.
Proof.
  eapply OwnedConsequence with
    (pre':=A.Spatial flag_seen (writer_points_to (EVal 1) (EVal 1))).
  - intros s r (a & b & [Sp [_ [_ [Bar _]]]] & A & [B C]).
    exists b,a; split; [apply spatial_comm,Sp |split; [split;assumption|]].
    apply (container_history_drained _ _ _ 1%positive 1%positive 1).
    + destruct A as (u & v & T & H & W). exists u,v; split; [exact T|].
      split; [exact (container_cell_some _ 1%positive 0 s u H)|exact W].
    + apply Bar. destruct (hist_shape _ _ _ _ B) as [_ [[_ N]|[_ M]]]; [|exact M].
      destruct (writer_points_to_shape _ _ _ _ _ C) as (l & i & _ & _ & _ & E & _).
      contradiction (N (E _)).
  - apply OwnedFrameSP; [apply OwnedLoadAny|]; vm_compute; intuition congruence.
  - intros s r (a & b & _ & _ & [_ H]); exact H.
Qed.

Definition badpair := BD.join (BD.history 1%positive 0 false 1) (BD.cell 2%positive 1).
Definition goodpair := BD.join (BD.cell 1%positive 1) (BD.cell 2%positive 1).
Example spatial_load_reads_zero s : persistent_models two_processors s (BD.full badpair) (A.Spatial data_history flag_seen) /\
  step two_processors load_data (State s (BD.mem badpair)) halt (State (update s 0%nat 0) (BD.mem badpair)).
Proof.
  split.
  - exists (BD.full (BD.history 1%positive 0 false 1)), (BD.full (BD.cell 2%positive 1)).
    split; [split; [apply BD.join_spatial; reflexivity|intros i; cbn; tauto]|].
    split; [exact (proj1 (BD.full_history s 1%positive 0 false 1))|].
    split; [exact (proj2 (BD.full_history s 2%positive 0 false 1))|apply BD.full_cell].
  - eapply StepPrimitive with (i:=2%positive); [reflexivity|].
    apply PrimitiveLoad; [right; reflexivity |intros H; exact H|reflexivity].
Qed.

Example strong_load_reads_one s : persistent_models two_processors s (BD.full goodpair) (A.Strong data_history flag_seen) /\
  step two_processors load_data (State s (BD.mem goodpair)) halt (State (update s 0%nat 1) (BD.mem goodpair)).
Proof.
  split.
  - exists (BD.full (BD.cell 1%positive 1)), (BD.full (BD.cell 2%positive 1)).
    split; [apply BD.strong_join; [reflexivity|reflexivity|intros; apply BD.cell_buffers]|].
    split; [exact (proj2 (BD.full_history s 1%positive 0 false 1))|].
    split; [exact (proj2 (BD.full_history s 2%positive 0 false 1))|apply BD.full_cell].
  - eapply StepPrimitive with (i:=2%positive); [reflexivity|].
    apply PrimitiveLoad; [right; reflexivity |intros H; exact H|reflexivity].
Qed.
From WMLR Require Import Safety RepairedExamples OwnedAcceptance OwnedAdequacy.
Theorem spatial_load_invalid :
  ~ owned_valid two_processors A.Emp (A.Spatial data_history flag_seen) load_data loaded_one.
Proof.
  intro V. destruct (spatial_load_reads_zero initial_registers) as [P Step].
  assert (J : persistent_full_satisfies two_processors initial_registers empty_memory A.Emp).
  { exists (exist _ _ (empty_full_valid two_processors)); split; [reflexivity|].
    split; [intros;reflexivity|]. split; [intros;reflexivity|intros i H; exact H]. }
  destruct (owned_valid_adequacy _ _ _ _ _ 1%nat initial_registers (BD.mem badpair) halt
    (update initial_registers 0%nat 0) (BD.mem badpair) (BD.full badpair) empty_memory
    acceptance_two_active InvariantEmp V P J ltac:(intros i H; exact H)
    (proj1 (spatial_empty_left (proj1_sig (BD.full badpair))))
    ltac:(eapply ExecuteNext; [exact Step|constructor])) as [_ K].
  destruct (K ltac:(eexists;reflexivity)) as (l & p & _ & F0 & _). discriminate.
Qed.
