From Stdlib Require Import List Arith Lia ZArith.
From WMLR Require Import Specifications Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing OperationalSemantics ProgramSteps ExecutionExamples ConcreteAssertions
  Assertions AssertionSemantics PersistentAssertions PersistentRules Safety TemporalSafety
  InvariantFragment SpatialExchange OwnershipProtocol OwnedSafety SpatialFramingExamples NamedLockSyntax NamedLockAssertions
  BufferedPoolCandidate BufferedPoolCalculus
  AtomicBlocks BlockPoolSafety BlockPoolRules BlockPoolCalculus SequentialLogic SequentialBlocks SpinLock SpinLockClient.
Import ListNotations.

(** Why the parallel rule keeps processors apart. LOCK stops the other
    processors, so a second thread on the holder's own processor runs on, and
    reads the holder's buffer. Here the block writes 1 and then 0; each thread
    is derivable alone with the invariant that the cell holds 0; every other
    side condition holds; and the assertion fails. *)
Definition flicker_body : C.command := C.Seq (nl_store 1%positive 1%positive 1%Z) (nl_store 1%positive 1%positive 0%Z).
Definition flicker : C.command := block 1%positive flicker_body.
Definition onlooker actor : C.command :=
  C.Seq (nl_load actor 1%positive 0) (prim actor (S.Assert (BEq (EVar 0) (EVal 0%Z)))).
Definition zero_cell : A.assertion := nl_cell 1%positive 0%Z.
Definition saw_zero : A.assertion := A.And (A.Pure (BEq (EVar 0) (EVal 0%Z))) A.Emp.

Lemma zero_cell_read active s pool (local : resource active) whole :
  persistent_full_satisfies active s pool zero_cell -> memory_spatial pool (resource_memory active local) whole ->
  persistent_models active s local A.Emp -> shared_heap whole 1%positive = Some 0%Z /\ forall i, buffers whole i = [].
Proof.
  intros (r & Er & Hr) Hsp (Lh & Lb & Lf). destruct (cell_shape _ _ _ _ _ Hr) as (Ch & Cb & _).
  destruct (emp_right_equiv _ _ _ Hsp Lh Lb Lf) as (Wh & Wb & _).
  unfold resource_memory in Ch, Cb; rewrite Er in Ch, Cb; cbn in Ch, Cb. split.
  - rewrite Wh, Ch; reflexivity.
  - intros i; rewrite Wb; apply Cb.
Qed.

(** The block alone is an ordinary sequential program, proved as one:
    [{1 |-> 0} [1] := 1; [1] := 0 {1 |-> 0}]. *)
Theorem flicker_derived : block_derivation client_active zero_cell A.Emp flicker A.Emp.
Proof.
  assert (Hsome : exists o, client_active o) by (exists 1%positive; left; reflexivity).
  assert (Hcell : forall s h, settled client_active (A.Spatial zero_cell A.Emp) s h <->
    hcell (EVal 1%Z) (EVal 0%Z) s h).
  { intros s h; rewrite settled_star. rewrite <- (hstar_hemp _ s h (hcell_extensional _ _)).
    split; intros (a & b & J & Ha & Hb); exists a, b; split; try exact J;
      (split; [apply (settled_cell client_active _ _ Hsome), Ha |apply (settled_emp client_active), Hb]). }
  apply (block_ordinary client_active zero_cell A.Emp 1%positive
    (S.Seq (S.Prim (S.Store (EVal 1%Z) (EVal 1%Z))) (S.Prim (S.Store (EVal 1%Z) (EVal 0%Z)))) A.Emp
    (InvariantCell _ _) InvariantEmp InvariantEmp).
  apply SeqSequence with (M := hcell (EVal 1%Z) (EVal 1%Z)).
  - eapply seq_weaken; [apply SeqStore |intros s h H; exists 0%Z; apply Hcell, H].
  - eapply SeqConsequence; [|apply SeqStore |intros s h H; apply Hcell, H]. intros s h H; exists 1%Z; exact H.
Qed.

Theorem onlooker_derived actor : block_derivation client_active zero_cell A.Emp (onlooker actor) A.Emp.
Proof.
  eapply BlockSequence with (M := saw_zero).
  - apply BlockPrimitiveRule, BufferedAtomic. split; [exact Logic.I |].
    intros s local pool whole Hemp HJ Hsp Hfree.
    destruct (zero_cell_read _ _ _ _ _ HJ Hsp Hemp) as [Hzero Hbuf]. split.
    + intros Hbad; inversion Hbad; subst. match goal with H : primitive_abort _ _ _ _ |- _ => inversion H; subst end.
      match goal with H : local_read _ _ _ = None |- _ => cbn in H; rewrite Hbuf in H; cbn in H; congruence end.
    + intros action q t whole' Hstep; inversion Hstep; subst.
      match goal with H : primitive_step _ _ _ _ _ |- _ => inversion H; subst end.
      match goal with H : local_read _ _ _ = Some _ |- _ =>
        cbn in H; rewrite Hbuf in H; cbn in H; rewrite Hzero in H; injection H as <- end.
      exists local, pool; split; [exact Hsp |split; [exact Hfree |split; [|split; [|split; auto]]]].
      * eapply persistent_full_agrees; [|exact HJ]. unfold zero_cell; rewrite nl_cell_fv; intros y [].
      * split; [reflexivity |exact Hemp].
  - apply BlockPrimitiveRule. eapply BufferedConsequence; [|apply BufferedAssert |intros s r H; exact H].
    intros s r H; exact H.
Qed.

Definition shared_memory : memory := Memory (heap_update empty_heap 1%positive 0%Z) empty_buffers no_blocked.

Theorem same_processor_faults s : exists n last t final,
  execution client_active n (C.Parallel flicker (onlooker 1%positive)) s shared_memory last t final /\
  abort client_active last (State t final).
Proof.
  assert (H1 : client_active 1%positive) by (left; reflexivity).
  do 4 eexists; split.
  - (* lock; the block's first store; then the onlooker loads and moves on *)
    eapply ExecuteNext.
    { apply StepParallelLeft, StepSeq. eapply StepPrimitive; [reflexivity |].
      apply PrimitiveLock; [exact H1 |reflexivity |intros i []]. }
    eapply ExecuteNext; [apply StepParallelLeft, StepSeqDone |].
    eapply ExecuteNext.
    { apply StepParallelLeft, StepSeq, StepSeq. eapply StepPrimitive; [reflexivity |].
      eapply PrimitiveStore; [exact H1 |reflexivity |reflexivity]. }
    eapply ExecuteNext.
    { apply StepParallelRight, StepSeq. eapply StepPrimitive; [reflexivity |].
      eapply PrimitiveLoad; [exact H1 |intros [_ H]; apply H; reflexivity |reflexivity]. }
    eapply ExecuteNext; [apply StepParallelRight, StepSeqDone |].
    apply ExecuteRefl.
  - apply ParallelRightAbort. eapply CommandAbort; [reflexivity |].
    apply AbortAssert; [exact H1 |reflexivity].
Qed.

(** The run starts where the two derivations say it may. *)
Lemma limit_start s : persistent_full_satisfies client_active s shared_memory zero_cell /\
  persistent_models client_active s (empty_resource_value client_active) (A.Spatial A.Emp A.Emp) /\
  memory_spatial shared_memory (resource_memory client_active (empty_resource_value client_active)) shared_memory /\
  lock_free shared_memory.
Proof.
  split; [|split; [|split; [apply (proj1 (spatial_empty_right (Generalized shared_memory client_active))) |intros i []]]].
  - destruct (cell_full_resource 1%positive 0%Z s) as (cell & E & Hcell).
    exists cell; split; [exact E |apply Hcell; reflexivity].
  - exists (empty_resource_value client_active), (empty_resource_value client_active); split; [apply spatial_empty_left |].
    split; (split; [reflexivity |split; [reflexivity |intros i []]]).
Qed.

(** So the condition cannot simply be dropped: with it gone, these two
    derivations would combine into a proof that the program above never faults.
    It may still be stronger than necessary. *)
Theorem processors_apart_is_needed :
  block_derivation client_active zero_cell A.Emp flicker A.Emp /\
  block_derivation client_active zero_cell A.Emp (onlooker 1%positive) A.Emp /\
  parallel_variable_condition (Build_concurrent_specification zero_cell A.Emp flicker A.Emp)
    (Build_concurrent_specification zero_cell A.Emp (onlooker 1%positive) A.Emp) /\
  frame_variable_condition flicker zero_cell /\ frame_variable_condition (onlooker 1%positive) zero_cell /\
  ~ processors_apart flicker (onlooker 1%positive) /\
  forall s, persistent_full_satisfies client_active s shared_memory zero_cell /\
    exists n last t final,
      execution client_active n (C.Parallel flicker (onlooker 1%positive)) s shared_memory last t final /\
      abort client_active last (State t final).
Proof.
  split; [exact flicker_derived |]. split; [apply onlooker_derived |].
  split; [split; intros x Hx Hy; cbn in Hx, Hy; tauto |].
  split; [intros x [] |]. split; [intros x _; unfold zero_cell; rewrite nl_cell_fv; intros [] |].
  split; [|intros s; split; [apply limit_start |apply same_processor_faults]].
  intros [H _]. destruct (H 1%positive) as [Hload _]; [left; reflexivity |]. apply Hload; reflexivity.
Qed.

(** On another processor the same onlooker is harmless. The two threads share
    one address, one of them under the global lock and the other without it. *)
Theorem other_processor_safe n s last t final :
  execution client_active n (C.Parallel flicker (onlooker 2%positive)) s shared_memory last t final ->
  ~ abort client_active last (State t final).
Proof.
  intros Hrun; destruct (limit_start s) as (Hpool & Hlocal & Hsp & Hfree).
  refine (proj1 (block_derivation_adequacy _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlocal Hpool Hsp Hfree Hrun)).
  apply BlockParallelRule; [exact flicker_derived |apply onlooker_derived | | | |].
  - split; intros x Hx Hy; cbn in Hx, Hy; tauto.
  - intros x [].
  - intros x _; unfold zero_cell; rewrite nl_cell_fv; intros [].
  - split; intros i Hi; cbn in Hi |- *; intuition congruence.
Qed.

(** ** What the block rules ask of assertions *)
(** The simple rule needs [J] and [P] to rule out buffered writes, and [Q] to
    survive a change of owner. Drop any one of the three and it is false: each
    sequential proof below exists, and the block is not derivable. In the
    first two, processor 2 has a write to address 3 pending. Read as facts
    about a heap, the assertions say it has arrived; in the machine the block
    may start before it does, and its store faults. *)
Definition store_pending := S.Prim (S.Store (EVal 3%Z) (EVal 17%Z)).
Definition zeros : stack := fun _ => 0%Z.
Lemma settled_pending s h : settled two_processors spatial_pending_assertion s h -> h 3%positive = Some 17%Z.
Proof.
  intros (m & Mh & Mb & Mf & r & Er & H).
  change (write_atom two_processors 3%Z 2%Z 17%Z (proj1_sig r)) in H; rewrite Er in H.
  destruct H as [_ [[_ [B _]]|[E _]]].
  - specialize (B 2%positive); cbn in B; rewrite Mb in B; discriminate.
  - rewrite <- Mh; apply E.
Qed.

Lemma store_pending_keeps P : (forall s h, settled two_processors P s h -> h 3%positive = Some 17%Z) ->
 seq_derivation (settled two_processors P) store_pending
    (settled two_processors P).
Proof.
  intro H. apply seq_complete; [apply settled_extensional |].
  intros s h HP. pose proof (H _ _ HP) as E; split.
  - intro F; inversion F; subst; cbn in *; congruence.
  - intros t k R; inversion R; subst.
    match goal with H : eval_expr _ _ = Z.pos _ |- _ => cbn in H; injection H as <- end.
    eapply (settled_extensional two_processors P _ h); [split; [reflexivity |] |exact HP].
    intros a; unfold heap_update; destruct (Pos.eq_dec a 3%positive) as [-> |]; [symmetry; exact E |reflexivity].
Qed.

Lemma store_pending_faults J P (local : resource two_processors) pool :
 persistent_models two_processors zeros local P -> persistent_full_satisfies two_processors zeros pool J ->
 memory_spatial pool (resource_memory two_processors local) spatial_pending ->
 ~ block_derivation two_processors J P (sequential_block 1%positive store_pending) P.
Proof.
  intros HP HJ Sp Hd. destruct (block_premise_necessary _ _ _ _ _ _ (block_calculus_sound _ _ _ _ _ Hd)) as [_ H].
  apply (proj1 (H zeros local pool _ HP HJ Sp (fun _ f => f))).
  apply block_fault_sequential; [split; [left; reflexivity |split; [reflexivity |intros i []]] |constructor; reflexivity].
Qed.

Theorem invariant_must_be_unbuffered :
  seq_derivation (settled two_processors (A.Spatial spatial_pending_assertion A.Emp)) store_pending
    (settled two_processors (A.Spatial spatial_pending_assertion A.Emp)) /\
  ~ block_derivation two_processors spatial_pending_assertion A.Emp (sequential_block 1%positive store_pending) A.Emp.
Proof.
  split.
  - apply store_pending_keeps; intros s h H. apply settled_star in H. destruct H as (a & b & [_ E] & Ha & Hb).
    apply (settled_emp two_processors) in Hb.
    rewrite E; unfold heap_override; rewrite Hb; apply (settled_pending s), Ha.
  - eapply (store_pending_faults _ _ (empty_resource_value two_processors) spatial_pending).
    + split; [reflexivity |split; [reflexivity |intros i []]].
    + apply spatial_pending_models.
    + exact (proj1 (spatial_empty_right (Generalized spatial_pending two_processors))).
Qed.

Theorem precondition_must_be_unbuffered :
  seq_derivation (settled two_processors (A.Spatial A.Emp spatial_pending_assertion)) store_pending
    (settled two_processors (A.Spatial A.Emp spatial_pending_assertion)) /\
  ~ block_derivation two_processors A.Emp spatial_pending_assertion (sequential_block 1%positive store_pending)
    spatial_pending_assertion.
Proof.
  split.
  - apply store_pending_keeps; intros s h H. apply settled_star in H. destruct H as (a & b & [_ E] & Ha & Hb).
    rewrite E; unfold heap_override; rewrite (settled_pending _ _ Hb); reflexivity.
  - destruct (spatial_pending_models zeros) as (r & Er & H).
    eapply (store_pending_faults _ _ r empty_memory); [exact H |apply protocol_empty_satisfies |].
    unfold resource_memory; rewrite Er; exact (proj1 (spatial_empty_left (Generalized spatial_pending two_processors))).
Qed.

Definition second_mark := A.Barrier (EVal 2%Z).
Theorem postcondition_must_transfer :
  seq_derivation (settled two_processors (A.Spatial A.Emp A.Emp)) S.skip
    (settled two_processors (A.Spatial A.Emp second_mark)) /\
  ~ block_derivation two_processors A.Emp A.Emp (sequential_block 1%positive S.skip) second_mark.
Proof.
  split.
  - eapply SeqConsequence; [intros s h H; exact H |apply SeqSkip |].
    intros s h H; apply settled_star in H; apply settled_star.
    destruct H as (a & b & J & Ha & m & Mh & B & F & r & Er & H).
    exists a, b; split; [exact J |split; [exact Ha |]].
    exists m; split; [exact Mh |split; [exact B |split; [exact F |]]].
    exists r; split; [exact Er |split; [exact H |right; rewrite Er; right; reflexivity]].
  - intro Hd. destruct (block_premise_necessary _ _ _ _ _ _ (block_calculus_sound _ _ _ _ _ Hd)) as [_ H].
    assert (Hp : persistent_models two_processors zeros (empty_resource_value two_processors) A.Emp) by
      (split; [reflexivity |split; [reflexivity |intros i []]]).
    destruct (H zeros _ _ empty_memory Hp (protocol_empty_satisfies two_processors zeros)
       (proj1 (spatial_empty_right empty_generalized)) (fun _ f => f)) as [_ R].
    assert (B : block_run two_processors 1%positive (block_code 1%positive S.skip) zeros empty_memory zeros empty_memory).
    { apply block_run_sequential; [split; [left; reflexivity |split; [reflexivity |intros i []]] |].
      exists zeros, empty_heap; split; [constructor |split; [apply same_refl |split; [reflexivity |intros i []]]]. }
    destruct (R _ _ B) as (l & p & _ & _ & [_ [N |M]] & [_ U]).
    + apply N; right; reflexivity.
    + destruct (U 2%positive M) as [[] |E]; discriminate.
Qed.

(** Acquire needs its register to be fresh for the lock's resource. With the
    resource [x = 1 /\ emp], the loop ends with [x = 0]. *)
Definition ones : stack := fun _ => 1%Z.
Definition x_is_one := A.And (A.Pure (BEq (EVar 0) (EVal 1%Z))) A.Emp.
Lemma acquire_overwrites : exists m,
  execution two_processors 19 (spin_acquire 1%positive 1%positive 0) ones shared_memory
    halt (update (update ones 0 1%Z) 0 0%Z) m.
Proof.
  assert (Hi : two_processors 1%positive) by (left; reflexivity).
  eexists.
  eapply ExecuteNext; [apply StepSeq; eapply StepPrimitive; [reflexivity |apply PrimitiveAssign; exact Hi] |].
  eapply ExecuteNext; [apply StepSeqDone |].
  eapply ExecuteNext; [apply StepSeq, StepLoop |].
  eapply ExecuteNext; [apply StepSeq, StepChoiceRight |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeq; eapply StepPrimitive; [reflexivity |apply PrimitiveAssume; [exact Hi |reflexivity]] |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeqDone |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeq; eapply StepPrimitive; [reflexivity |apply PrimitiveLock; [exact Hi |reflexivity |intros i []]] |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeqDone |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeq, StepSeq; eapply StepPrimitive; [reflexivity |eapply PrimitiveLoad; [exact Hi |intros [_ N]; apply N; reflexivity |reflexivity]] |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeq, StepSeqDone |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeq; eapply StepPrimitive; [reflexivity |eapply PrimitiveStore; [exact Hi |reflexivity |reflexivity]] |].
  eapply ExecuteNext; [apply StepFlush; eapply FlushWrite with (i := 1%positive); [exact Hi |intros [_ N]; apply N; reflexivity |reflexivity] |].
  eapply ExecuteNext; [apply StepSeq, StepSeq, StepSeqDone |].
  eapply ExecuteNext; [apply StepSeq, StepSeq; eapply StepPrimitive; [reflexivity |apply PrimitiveUnlock; [exact Hi |reflexivity |split; [exact Hi |intros; reflexivity]]] |].
  eapply ExecuteNext; [apply StepSeq, StepSeqDone |].
  eapply ExecuteNext; [apply StepSeq, StepLoop |].
  eapply ExecuteNext; [apply StepSeq, StepChoiceLeft |].
  eapply ExecuteNext; [apply StepSeqDone |].
  eapply ExecuteNext; [eapply StepPrimitive; [reflexivity |apply PrimitiveAssume; [exact Hi |reflexivity]] |].
  apply ExecuteRefl.
Qed.

Theorem acquire_needs_fresh :
  ~ block_derivation two_processors (spin_invariant 1%positive x_is_one) A.Emp
    (spin_acquire 1%positive 1%positive 0) x_is_one.
Proof.
  intro Hd.
  assert (FI : invariant_fragment x_is_one) by (constructor; constructor).
  assert (Hp : persistent_models two_processors ones (empty_resource_value two_processors) A.Emp) by
      (split; [reflexivity |split; [reflexivity |intros i []]]).
  assert (HJ : persistent_full_satisfies two_processors ones shared_memory (spin_invariant 1%positive x_is_one)).
  { destruct (cell_resource two_processors 1%positive 0%Z shared_memory (ex_intro _ 1%positive (or_introl eq_refl)) (fun _ => eq_refl)
     (fun _ => eq_refl) (fun _ H => H) ones) as (r & Er & Hr).
    exists r; split; [exact Er |]. apply (spin_initialize _ _ _ FI).
    exists r, (empty_resource_value two_processors); split; [apply spatial_empty_right |split; [exact Hr |split; [reflexivity |exact Hp]]]. }
  destruct acquire_overwrites as [m R].
  destruct (proj2 (block_derivation_adequacy _ _ _ _ _ Hd _ _ _ _ _ _ _ _ Hp HJ
     (proj1 (spatial_empty_right (Generalized shared_memory two_processors))) (fun _ f => f) R) (ex_intro _ _ eq_refl))
    as (l & p & _ & _ & _ & Bad & _); discriminate Bad.
Qed.
