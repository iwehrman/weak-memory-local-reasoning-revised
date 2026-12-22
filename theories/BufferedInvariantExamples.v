From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation OperationalSemantics ProgramSteps ExecutionExamples Assertions
  AssertionSemantics PersistentAssertions PersistentRules TemporalSafety RegionalResources
  AssertionUnits InvariantFragment RepairedExamples BufferedPoolCandidate BufferedPoolCalculus
  BufferedDekkerResources WriteOrder UnfencedMessagePassing BufferedDekkerVerification.
Import ListNotations.
Local Open Scope Z_scope.

(** Unusual invariants for the lock-free judgment, and checks that the finite
    certificates reject wrong claims. *)

Definition once := fun i : processor => i = 1%positive.
Example singleton_lock s : persistent_full_satisfies once s empty_memory (A.Lock (EVal 1)).
Proof.
  exists (exist _ _ (empty_full_valid once)); split; [reflexivity|].
  split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [reflexivity|]. intros i; split; [intros H; contradiction|intros [E N]; contradiction].
Qed.

Example no_lock s p : persistent_full_satisfies two_processors s p (A.Lock (EVal 1)) ->
  ~ lock_free p.
Proof.
  intros (r & E & [_ [_ [_ B]]]) Free. rewrite E in B.
  apply (Free 2%positive), B; split; [right;reflexivity|discriminate].
Qed.

Example no_pool active s p : ~ persistent_full_satisfies active s p (A.Pure BFalse).
Proof. intros (r & _ & F); discriminate. Qed.

Example barrier s :
  persistent_full_satisfies two_processors s empty_memory (A.Barrier (EVal 1)) /\
  ~ persistent_models two_processors s (bare_resource two_processors) (A.Barrier (EVal 1)).
Proof.
  split.
  - exists (exist _ _ (empty_full_valid two_processors)); split; [reflexivity|].
    split; [exact (bare_resource_models two_processors s)|right;left;reflexivity].
  - intros [_ [N|N]]; [apply N;left;reflexivity|exact N].
Qed.

Definition W := A.SpatialWand A.Emp (hist 1%positive).
Definition pending := BD.history 1%positive 0 false 1.
Definition later := flush_write (BD.mem pending) 1%positive 1%positive 1 [].
Lemma wand_start s : persistent_full_satisfies two_processors s (BD.mem pending) W.
Proof.
  exists (BD.full pending); split; [reflexivity|].
  intros u Fut a out Ha Sp. apply (proj1 (assertion_unit_spatial_left _ _ _ _)).
  exists a,u; split; [exact Sp|]. split; [exact Ha|].
  eapply persistent_assertion_flushing_closed; [exact Fut|].
  exact (proj1 (BD.full_history s 1%positive 0 false 1)).
Qed.

Example wand_flush s : persistent_full_satisfies two_processors s later W.
Proof.
  eapply persistent_full_flushing_closed; [|exact (wand_start s)].
  econstructor; [eapply FlushWrite with (i:=1%positive);
    [left;reflexivity|intros H; exact H|reflexivity]|constructor].
Qed.

Example true_pending s :
  persistent_full_satisfies two_processors s (BD.mem pending) (A.Pure BTrue).
Proof. exists (BD.full pending); split; reflexivity. Qed.

Definition test := A.Pure (BEq (EVar 0%nat) (EVal 0)).
Example spoils_test : ~ buffered_atomic_premise two_processors test A.Emp
    (S.Assign 0%nat (EVal 1)) (EVal 1) A.Emp.
Proof.
  intros [_ At]. set (s := fun _ : ident => 0).
  assert (J : persistent_full_satisfies two_processors s empty_memory test).
  { exists (exist _ _ (empty_full_valid two_processors)); split; reflexivity. }
  destruct (At s (bare_resource two_processors) empty_memory empty_memory
    (bare_resource_models _ _) J (proj1 (spatial_empty_right empty_generalized))
    ltac:(intros i H; exact H)) as [_ K].
  assert (Step : program_step two_processors OrdinaryAction
    (C.Prim (C.Common (S.Assign 0%nat (EVal 1))) (EVal 1))
    (State s empty_memory) halt (State (update s 0%nat 1) empty_memory)).
  { eapply ProgramPrimitive with (p:=C.Common (S.Assign 0%nat (EVal 1))) (i:=1%positive);
      [reflexivity|apply PrimitiveAssign; left;reflexivity]. }
  destruct (K _ _ _ _ Step) as (l & p & _ & _ & (r & _ & F) & _). discriminate.
Qed.

Example checks :
  length (BD.images MP.invariant) = 7%nat /\
  filter (fun p => BD.apart p (BD.only_image (MP.token 6))) (BD.images MP.invariant)
    = [BD.only_image MP.received] /\
  BD.checked (MP.saw_data (Some 0)) = false /\
  BDV.certificate MP.invariant (MP.token 6) (BDV.Load true 1%positive 1%nat)
    (fun _ => MP.impossible) = false /\
  BDV.certificate MP.invariant (MP.token 6) (BDV.Load true 1%positive 1%nat)
    MP.saw_data = true.
Proof. repeat split; reflexivity. Qed.
