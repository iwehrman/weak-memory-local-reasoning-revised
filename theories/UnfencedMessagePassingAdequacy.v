From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation OperationalSemantics
  ExecutionExamples Assertions AssertionSemantics PersistentAssertions Safety TemporalSafety CellFamilies HeapExtension HeapExtensionFootprint
  BufferedPoolCandidate BufferedPoolCalculus BufferedDekkerResources BufferedDekkerAdequacy
  UnfencedMessagePassing.
Import ListNotations.

Definition mp_pool_image := BD.only_image MP.initial.
Definition mp_private_description := BD.Sep (MP.token 3) (MP.token 7).
Definition mp_private_image := BD.only_image mp_private_description.
Definition mp_augmented := BD.mem (BD.join mp_pool_image mp_private_image).

Theorem mp_augmented_all_runs s n last t final :
  execution two_processors n mp_unfenced s mp_augmented last t final ->
  ~ abort two_processors last (State t final) /\
  (terminal last -> t 0%nat = 1%Z -> t 1%nat = 1%Z).
Proof.
  intros Hrun.
  assert (HP : persistent_models BD.active s (BD.full mp_private_image) (A.Spatial (MP.own 3) (MP.own 7))).
  { exact (BD.image_models mp_private_description eq_refl _ (BD.only_image_in _) s). }
  assert (HJ : persistent_full_satisfies BD.active s (BD.mem mp_pool_image) MP.J).
  { exists (BD.full mp_pool_image); split; [reflexivity |]. left.
    exact (BD.image_models MP.initial eq_refl _ (BD.only_image_in _) s). }
  assert (Hsp : memory_spatial (BD.mem mp_pool_image)
    (resource_memory BD.active (BD.full mp_private_image)) mp_augmented).
  { apply BD.join_spatial; reflexivity. }
  destruct (buffered_derivation_adequacy _ _ _ _ _ mp_derived
    n s _ last t final _ _ HP HJ Hsp ltac:(intros i H; exact H) Hrun) as [Hsafe Hdone].
  split; [exact Hsafe |]. intros HT.
  destruct (Hdone HT) as (local & pool & _ & _ & _ & Hpost).
  eapply mp_post_excludes_stale; exact Hpost.
Qed.

Definition mp_token_image := BD.Image
  [(3%positive,0%Z);(4%positive,0%Z);(5%positive,0%Z);(6%positive,0%Z);(7%positive,0%Z)] [] [].
Definition mp_token_heap := cell_heap (BD.heap_cells mp_token_image).

Lemma mp_augmented_extension : heap_extension mp_token_heap initial_memory mp_augmented.
Proof.
  assert (HE : memory_equiv mp_augmented (BD.mem (BD.join mp_token_image dekker_flags_image))).
  { apply BD.image_eqb_spec; reflexivity. }
  destruct HE as [HH [HB HK]]; split.
  - intros loc; rewrite HH; change (cell_heap (BD.heap_cells mp_token_image ++ BD.heap_cells dekker_flags_image) loc =
      heap_override mp_token_heap (shared_heap initial_memory) loc).
    rewrite BD.heap_app; unfold heap_override,mp_token_heap.
    pose proof (proj1 dekker_flags_memory loc) as HF.
    change (cell_heap (BD.heap_cells dekker_flags_image) loc = shared_heap initial_memory loc) in HF.
    rewrite HF; reflexivity.
  - split.
    + intros i; rewrite HB,BD.buffer_join.
      unfold BD.mem,mp_token_image,dekker_flags_image; cbn;
        destruct (Pos.eq_dec i 1%positive), (Pos.eq_dec i 2%positive); reflexivity.
    + intros; reflexivity.
Qed.

Lemma mp_program_accesses : accesses_within [EVal 1%Z; EVal 2%Z] mp_unfenced.
Proof. repeat split; cbn; auto. Qed.

(** Two zeroed cells, no tokens, arbitrary registers, every interleaving:
    a reader that sees the flag sees the data. *)
Theorem mp_unfenced_all_runs s n last t final :
  execution two_processors n mp_unfenced s initial_memory last t final ->
  ~ abort two_processors last (State t final) /\
  (terminal last -> t 0%nat = 1%Z -> t 1%nat = 1%Z).
Proof.
  intros Hrun.
  destruct (execution_heap_extension _ _ _ _ _ _ _ _ Hrun mp_token_heap mp_augmented
    mp_augmented_extension) as (out & Hextended & HE).
  destruct (mp_augmented_all_runs _ _ _ _ _ Hextended) as [Hsafe Hpost].
  split; [|exact Hpost]. intros Hbad; apply Hsafe.
  eapply (abort_heap_extension_within two_processors last (State t final) Hbad
    [EVal 1%Z;EVal 2%Z] mp_token_heap out); [|exact HE |].
  - eapply execution_accesses_within; [exact Hrun |exact mp_program_accesses].
  - intros e [<- |[<- |[]]] loc E; cbn in E; injection E as E; subst loc; reflexivity.
Qed.

(** The premise is reachable: a terminating run that sees the flag. *)
Theorem mp_unfenced_sees_flag : exists n t final,
  execution two_processors n mp_unfenced initial_registers initial_memory halt t final /\
  t 0%nat = 1%Z /\ t 1%nat = 1%Z.
Proof.
  set (m1 := enqueue initial_memory 1%positive 1%positive 1%Z).
  set (m2 := enqueue m1 1%positive 2%positive 1%Z).
  set (m3 := flush_write m2 1%positive 1%positive 1%Z [(2%positive,1%Z)]).
  set (m4 := flush_write m3 1%positive 2%positive 1%Z []).
  set (s1 := update initial_registers 0 1%Z).
  set (s2 := update s1 1 1%Z).
  eexists; exists s2,m4; split; [|split; reflexivity].
  eapply ExecuteNext with (t := initial_registers) (middle := m1).
  { apply StepParallelLeft,StepSeq; eapply StepPrimitive with (i:=1%positive); [reflexivity |].
    eapply PrimitiveStore with (previous:=0%Z); [left; reflexivity |reflexivity |reflexivity]. }
  eapply ExecuteNext; [apply StepParallelLeft,StepSeqDone |].
  eapply ExecuteNext with (t := initial_registers) (middle := m2).
  { apply StepParallelLeft; eapply StepPrimitive with (i:=1%positive); [reflexivity |].
    eapply PrimitiveStore with (previous:=0%Z); [left; reflexivity |reflexivity |reflexivity]. }
  eapply ExecuteNext; [apply StepParallelLeftDone |].
  eapply ExecuteNext with (t := initial_registers) (middle := m3).
  { apply StepFlush; eapply FlushWrite with (i:=1%positive); [left; reflexivity |intros H; exact H |reflexivity]. }
  eapply ExecuteNext with (t := initial_registers) (middle := m4).
  { apply StepFlush; eapply FlushWrite with (i:=1%positive); [left; reflexivity |intros H; exact H |reflexivity]. }
  eapply ExecuteNext with (t := s1) (middle := m4).
  { apply StepSeq; eapply StepPrimitive with (i:=2%positive); [reflexivity |].
    apply PrimitiveLoad; [right; reflexivity |intros H; exact H |reflexivity]. }
  eapply ExecuteNext; [apply StepSeqDone |].
  eapply ExecuteNext with (t := s2) (middle := m4).
  { eapply StepPrimitive with (i:=2%positive); [reflexivity |].
    apply PrimitiveLoad; [right; reflexivity |intros H; exact H |reflexivity]. }
  constructor.
Qed.
