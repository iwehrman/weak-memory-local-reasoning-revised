From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation RepairedSeparation
  GeneralizedFlushing OperationalSemantics ProgramSteps ExecutionExamples Assertions AssertionSemantics
  ConcreteAssertions PersistentAssertions PersistentRules Specifications Safety TemporalSafety
  InvariantFragment OwnedSafety OwnedAdequacy OwnedResources OwnedFraming OwnedAcceptance
  StrongTemporalCounterexample OwnedCommonSplitExamples CommonLaws OwnedCalculus
  AssertionDerivation AssertionDerivedRules OwnedAssertionRules.
Import ListNotations.

(** Processor 1 releases the cell at 3. Processor 2 has pending writes at
    2 and 1, then issues a new write at 1. *)
Local Abbreviation X := (stm_write 1%positive).
Local Abbreviation Y := (stm_write 2%positive).
Definition new_x := A.LeadsTo (EVal 1%Z) (EVal 2%Z) (EVal 9%Z).
Definition issue_x := store_command 2%positive 1%positive 9%Z.
Definition ordered_input := A.Strong Y X.
Definition ordered_output := A.Strong Y (A.Temporal X new_x).

Theorem ordered_release_derived :
  owned_derivation two_processors stm_cell narrow_framed acceptance_release ordered_input.
Proof.
  apply OwnedFrameStrong; [|intros x H; contradiction].
  apply owned_assertion_unlock,assert_derive_barrier_suffix.
Qed.

Lemma issue_x_small :
  owned_derivation two_processors stm_cell X issue_x (A.Temporal X new_x).
Proof.
  eapply owned_assertion_consequence.
  - apply (AssertUnitRight two_processors SepStrong Backward).
  - apply OwnedStore.
  - apply (AssertSeparateMono two_processors SepTemporal);
      [apply (AssertUnitRight two_processors SepStrong Forward) |apply AssertRefl].
Qed.

Theorem ordered_store_derived :
  owned_derivation two_processors stm_cell ordered_input issue_x ordered_output.
Proof. apply OwnedFrameStrong; [apply issue_x_small |intros x H; contradiction]. Qed.

Theorem ordered_release_then_store :
  owned_derivation two_processors stm_cell narrow_framed
    (C.Seq acceptance_release issue_x) ordered_output.
Proof. eapply OwnedSequence; [apply ordered_release_derived |apply ordered_store_derived]. Qed.

Definition backwards := [(1%positive,0%Z); (2%positive,0%Z)].
Definition issued := backwards ++ [(1%positive,9%Z)].

Lemma backwards_split s :
  persistent_models two_processors s (stm_pending backwards) (A.Strong X Y) /\
  persistent_models two_processors s (stm_pending backwards) (A.Spatial Y X).
Proof.
  destruct (stm_pending_pair_models s) as (a & b & T & P & Q).
  assert (S : spatial (proj1_sig a) (proj1_sig b) (proj1_sig (stm_pending backwards))).
  { apply (common_temporal_spatial two_processors); [|exact T].
    intros l A B.
    pose proof (fixed_write two_processors _ _ _ s a _ P (stm_singleton_models s _) l A) as U.
    pose proof (fixed_write two_processors _ _ _ s b _ Q (stm_singleton_models s _) l B) as V.
    apply stm_pending_domain in U,V.
    destruct U as [u [H|H]], V as [v [G|G]]; congruence || contradiction. }
  split; [exists a,b; auto |exists b,a; split; [apply spatial_comm,S |auto]].
Qed.

Lemma write_buffer_shape s r (l : location) v :
  persistent_models two_processors s r (A.LeadsTo (EVal (Z.pos l)) (EVal 2%Z) (EVal v)) ->
  buffers (resource_memory two_processors r) 2%positive = [(l,v)] \/
  buffers (resource_memory two_processors r) 2%positive = [].
Proof. intros [_ [[_ [H _]]|[_ [H _]]]]; [left |right]; exact (H 2%positive). Qed.

Theorem spatial_loses_order s :
  ~ persistent_models two_processors s (stm_pending backwards) ordered_input.
Proof.
  intros (a & b & [_ [_ [[_ [_ [B _]]] _]]] & P & Q).
  specialize (B 2%positive). unfold resource_memory in *.
  destruct (write_buffer_shape _ _ _ _ P) as [U|U], (write_buffer_shape _ _ _ _ Q) as [V|V];
    unfold resource_memory in U,V; rewrite U,V in B; discriminate.
Qed.

Lemma backwards_program_post P Q :
  persistent_models two_processors initial_registers (stm_pending backwards) P ->
  owned_valid two_processors stm_cell P issue_x Q ->
  exists r, persistent_models two_processors initial_registers r Q /\
    buffers (resource_memory two_processors r) 2%positive = issued.
Proof.
  intros Pre Valid.
  pose (pool := resource_memory two_processors (stm_payload [])).
  pose (whole := resource_memory two_processors (stm_payload backwards)).
  assert (E : owned_environment two_processors DisjointMode stm_cell initial_registers
      (stm_pending backwards) pool (empty_resource_value two_processors) whole PoolFree).
  { apply owned_empty_frame_intro.
    - exact (proj1 (proj2_sig (stm_payload []))).
    - exact (proj1 (stm_payload_spatial backwards ltac:(intros v [H|[H|H]]; discriminate || contradiction))).
    - split; [intros i H; contradiction |].
      eapply invariant_return_full_completeness with (owner := 1%positive);
        [left; reflexivity |constructor |apply stm_cell_models]. }
  assert (S : program_step two_processors OrdinaryAction issue_x (State initial_registers whole) halt
      (State initial_registers (enqueue whole 2%positive 1%positive 9%Z))).
  { eapply ProgramPrimitive with (p := C.Common (S.Store (EVal 1%Z) (EVal 9%Z)))
      (i := 2%positive); [reflexivity |].
    eapply PrimitiveStore with (previous := 0%Z); [right; reflexivity |reflexivity |reflexivity]. }
  destruct (owned_safe_program_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Valid _ _ Pre 2) E S) as (r & pool' & phase & E' & U & Safe).
  exists r; split; [eapply owned_safe_terminal; [exact Safe |eexists; reflexivity] |].
  destruct (owned_action_transfer _ _ _ _ _ _ _ _ U) as [_ [Eq _]]. subst pool'.
  destruct (proj1 (owned_empty_frame_elim _ _ _ _ _ _ _ _ E')) as [_ [_ [B _]]].
  symmetry. exact (interleaves_nil_left _ _ (B 2%positive)).
Qed.

(** The post of the small store can contribute at most the two writes
    at address 1. The third event in [issued] forces all atoms pending. *)
Lemma two_x_shape s r :
  persistent_models two_processors s r (A.Temporal X new_x) ->
  exists u v, buffers (resource_memory two_processors r) 2%positive = u ++ v /\
    (u = [(1%positive,0%Z)] \/ u = []) /\ (v = [(1%positive,9%Z)] \/ v = []).
Proof.
  intros (a & b & [_ [[_ [_ [B _]]] _]] & P & Q).
  exists (buffers (resource_memory two_processors a) 2%positive),
    (buffers (resource_memory two_processors b) 2%positive).
  exact (conj (B 2%positive) (conj (write_buffer_shape _ _ _ _ P) (write_buffer_shape _ _ _ _ Q))).
Qed.

Theorem spatial_input_store_invalid :
  ~ owned_valid two_processors stm_cell (A.Spatial Y X) issue_x ordered_output.
Proof.
  intro Valid.
  destruct (backwards_program_post _ _ (proj2 (backwards_split _)) Valid) as (r & H & E).
  destruct H as (a & b & [_ [_ [[_ [_ [B _]]] _]]] & P & Q).
  destruct (two_x_shape _ _ Q) as (u & v & K & [-> | ->] & [-> | ->]);
    destruct (write_buffer_shape _ _ _ _ P) as [L|L];
    unfold resource_memory in E,K,L; rewrite B,L,K in E; discriminate.
Qed.

Theorem store_right_frame_refuted :
  owned_derivation two_processors stm_cell X issue_x (A.Temporal X new_x) /\
  frame_variable_condition issue_x Y /\
  ~ owned_valid two_processors stm_cell (A.Strong X Y) issue_x (A.Strong (A.Temporal X new_x) Y).
Proof.
  split; [apply issue_x_small |]. split; [intros x H; contradiction |]. intro Valid.
  destruct (backwards_program_post _ _ (proj1 (backwards_split _)) Valid) as (r & H & E).
  destruct H as (a & b & [_ [_ [[_ [_ [B _]]] _]]] & P & Q).
  destruct (two_x_shape _ _ P) as (u & v & K & [-> | ->] & [-> | ->]);
    destruct (write_buffer_shape _ _ _ _ Q) as [L|L];
    unfold resource_memory in E,K,L; rewrite B,K,L in E; discriminate.
Qed.

Corollary spatial_input_store_underivable :
  ~ owned_derivation two_processors stm_cell (A.Spatial Y X) issue_x ordered_output.
Proof.
  intro D. apply spatial_input_store_invalid,owned_calculus_sound;
    [constructor |apply acceptance_two_active |exact D].
Qed.

(** A concrete run from an inhabited held environment. The middle step
    discards the terminal skip of the first command. *)
Theorem ordered_release_store_trace s :
  persistent_models two_processors s
    (stm_holder [(2%positive,0%Z);(1%positive,0%Z)]) narrow_framed /\
  owned_environment two_processors DisjointMode stm_cell s
    (stm_holder [(2%positive,0%Z);(1%positive,0%Z)]) empty_memory
    (empty_resource_value two_processors) common_release_whole (PoolHeld 1%positive) /\
  exists final, execution two_processors 3 (C.Seq acceptance_release issue_x)
    s common_release_whole halt s final /\
    buffers final 2%positive = [(2%positive,0%Z);(1%positive,0%Z);(1%positive,9%Z)].
Proof.
  destruct (owned_common_release_enabled s) as (_ & Env & Step & _).
  split; [apply ordered_release_inhabited |]. split; [exact Env |].
  exists (enqueue (release common_release_whole) 2%positive 1%positive 9%Z).
  split; [|reflexivity].
  eapply ExecuteNext; [apply StepSeq; exact (program_step_erases _ _ _ _ _ _ Step) |].
  eapply ExecuteNext; [apply StepSeqDone |].
  eapply ExecuteNext; [|apply ExecuteRefl].
  eapply StepPrimitive with (i := 2%positive); [reflexivity |].
  eapply PrimitiveStore with (previous := 0%Z); [right; reflexivity |reflexivity |reflexivity].
Qed.
