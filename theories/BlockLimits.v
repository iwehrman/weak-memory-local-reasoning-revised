From Stdlib Require Import List Arith Lia ZArith.
From WMLR Require Import Specifications Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing OperationalSemantics ProgramSteps
  Assertions AssertionSemantics PersistentAssertions PersistentRules Safety TemporalSafety
  InvariantFragment OwnedSafety NamedLockSyntax NamedLockAssertions
  BufferedPoolCandidate BufferedPoolCalculus
  AtomicBlocks BlockPoolSafety BlockPoolRules BlockPoolCalculus SpinLock SpinLockClient.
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

Inductive flicker_reaches s (h : heap) : C.command -> solo -> Prop :=
| FlickerStart : flicker_reaches s h flicker_body (Solo s h [])
| FlickerMiddle c h' b : (c = C.Seq halt (nl_store 1%positive 1%positive 0%Z) \/ c = nl_store 1%positive 1%positive 0%Z) ->
    (forall l, l <> 1%positive -> h' l = h l) -> h' 1%positive <> None -> (b = [] \/ b = [(1%positive, 1%Z)]) ->
    flicker_reaches s h c (Solo s h' b)
| FlickerEnd h' b : (forall l, l <> 1%positive -> h' l = h l) ->
    (b = [(1%positive, 1%Z); (1%positive, 0%Z)] \/ b = [(1%positive, 0%Z)] \/ (b = [] /\ h' 1%positive = Some 0%Z)) ->
    flicker_reaches s h halt (Solo s h' b).

Lemma flicker_reaches_step s h c a c' b : h 1%positive <> None -> flicker_reaches s h c a ->
  solo_step c a c' b -> flicker_reaches s h c' b.
Proof.
  intros Hdom H Hstep; destruct H as [|c h' b0 Hc Hh Hd Hb |h' b0 Hh Hb].
  - inversion Hstep; subst.
    match goal with H : solo_step (nl_store _ _ _) _ _ _ |- _ => inversion H; subst; clear H end.
    match goal with H : solo_prim _ _ _ |- _ => inversion H; subst; clear H end.
    match goal with H : eval_expr _ _ = Z.pos _ |- _ => cbn in H; injection H as <- end.
    apply FlickerMiddle; auto.
  - destruct Hc as [-> | ->].
    + inversion Hstep; subst.
      * destruct Hb as [Hb |Hb]; [discriminate Hb |injection Hb as -> -> ->]. apply FlickerMiddle; auto.
        -- intros l Hl; rewrite heap_update_other by exact Hl; auto.
        -- rewrite heap_update_same; discriminate.
      * match goal with H : solo_step halt _ _ _ |- _ => inversion H; subst; clear H end;
          [match goal with H : solo_prim _ _ _ |- _ => inversion H end |].
        destruct Hb as [Hb |Hb]; [discriminate Hb |injection Hb as -> -> ->]. apply FlickerMiddle; auto.
        -- intros l Hl; rewrite heap_update_other by exact Hl; auto.
        -- rewrite heap_update_same; discriminate.
      * apply FlickerMiddle; auto.
    + inversion Hstep; subst.
      * match goal with H : solo_prim _ _ _ |- _ => inversion H; subst; clear H end.
        match goal with H : eval_expr _ _ = Z.pos _ |- _ => cbn in H; injection H as <- end.
        apply FlickerEnd; [exact Hh |]. destruct Hb as [-> | ->]; auto.
      * destruct Hb as [Hb |Hb]; [discriminate Hb |injection Hb as -> -> ->]. apply FlickerMiddle; auto.
        -- intros l Hl; rewrite heap_update_other by exact Hl; auto.
        -- rewrite heap_update_same; discriminate.
  - inversion Hstep; subst; [match goal with H : solo_prim _ _ _ |- _ => inversion H end |].
    destruct Hb as [Hb |[Hb |[Hb _]]]; [injection Hb as -> -> -> |injection Hb as -> -> -> |discriminate Hb];
      (apply FlickerEnd; [intros l Hl; rewrite heap_update_other by exact Hl; auto |]); auto.
Qed.

Lemma flicker_reaches_steps s h c a c' b : h 1%positive <> None -> solo_steps c a c' b ->
  flicker_reaches s h c a -> flicker_reaches s h c' b.
Proof. intros Hd; induction 1; intros Hr; [exact Hr |eapply IHsolo_steps, flicker_reaches_step; eassumption]. Qed.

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

Theorem flicker_derived : block_derivation client_active zero_cell A.Emp flicker A.Emp.
Proof.
  apply BlockAtomic; split; [cbn; auto |]. intros s local pool whole Hemp HJ Hsp Hfree.
  destruct (zero_cell_read _ _ _ _ _ HJ Hsp Hemp) as [Hzero _].
  assert (Hd : shared_heap whole 1%positive <> None) by congruence. split.
  - intros (_ & _ & _ & r & u & Hrun & Hbad).
    pose proof (flicker_reaches_steps _ _ _ _ _ _ Hd Hrun (FlickerStart _ _)) as Hr.
    destruct Hr as [|c h' b Hc Hh Hd' Hb |h' b Hh Hb].
    + inversion Hbad; subst. match goal with H : solo_abort _ _ |- _ => inversion H; subst end.
      match goal with H : solo_fault _ _ |- _ => inversion H; subst end. cbn in *; congruence.
    + destruct Hc as [-> | ->]; inversion Hbad; subst.
      * match goal with H : solo_abort _ _ |- _ => inversion H; subst end.
        match goal with H : solo_fault _ _ |- _ => inversion H end.
      * match goal with H : solo_fault _ _ |- _ => inversion H; subst end.
        destruct Hb as [-> | ->]; cbn in *; congruence.
    + inversion Hbad; subst. match goal with H : solo_fault _ _ |- _ => inversion H end.
  - intros t whole' (_ & _ & _ & a & u & h & Hrun & Ht & Hh & Hb & Hf).
    pose proof (flicker_reaches_steps _ _ _ _ _ _ Hd Hrun (FlickerStart _ _)) as Hr.
    assert (Hsame : forall l, h l = shared_heap whole l).
    { intros l; inversion Hr as [|c h' b Hc Hh' Hd' Hb' |h' b Hh' Hb']; subst.
      - destruct Hc as [Hc |Hc]; discriminate Hc.
      - destruct Hb' as [Hb' |[Hb' |[_ Hb']]]; try discriminate Hb'.
        destruct (Pos.eq_dec l 1%positive) as [-> |Hl]; [congruence |auto]. }
    exists local, pool; split; [|split; [|split; [exact Hemp |split; auto]]].
    + eapply spatial_whole_equiv; [exact Hsp |]. split; [intros l; rewrite Hh; apply Hsame |split; [exact Hb |]].
      intros j; split; intros H; exfalso; [exact (Hf j H) |exact (Hfree j H)].
    + eapply persistent_full_agrees; [|exact HJ]. unfold zero_cell; rewrite nl_cell_fv; intros y [].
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
