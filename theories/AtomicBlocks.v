From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine Specifications OperationalSemantics ProgramSteps.
Import ListNotations.
Module C := Concurrent.
Module S := Sequential.

(** What one processor sees while it holds the global lock: its registers,
    the heap, and its own store buffer. *)
Record solo := Solo { solo_stack : stack; solo_heap : heap; solo_buffer : write_buffer }.

Definition solo_read (h : heap) (b : write_buffer) (address : value) : option value :=
  match address with
  | Z.pos loc => match buffer_lookup b loc with Some v => Some v | None => h loc end
  | _ => None
  end.

Inductive solo_prim : S.primitive -> solo -> solo -> Prop :=
| SoloAssign x rhs s h b : solo_prim (S.Assign x rhs) (Solo s h b) (Solo (update s x (eval_expr s rhs)) h b)
| SoloAssume condition s h b : eval_bexpr s condition = true ->
    solo_prim (S.Assume condition) (Solo s h b) (Solo s h b)
| SoloAssert condition s h b : eval_bexpr s condition = true ->
    solo_prim (S.Assert condition) (Solo s h b) (Solo s h b)
| SoloLoad x address s h b v : solo_read h b (eval_expr s address) = Some v ->
    solo_prim (S.Load x address) (Solo s h b) (Solo (update s x v) h b)
| SoloStore address rhs s h b loc old : eval_expr s address = Z.pos loc ->
    solo_read h b (Z.pos loc) = Some old ->
    solo_prim (S.Store address rhs) (Solo s h b) (Solo s h (b ++ [(loc, eval_expr s rhs)]))
| SoloFence s h : solo_prim S.Fence (Solo s h []) (Solo s h []).

Inductive solo_fault : S.primitive -> solo -> Prop :=
| SoloAssertFault condition s h b : eval_bexpr s condition = false ->
    solo_fault (S.Assert condition) (Solo s h b)
| SoloLoadFault x address s h b : solo_read h b (eval_expr s address) = None ->
    solo_fault (S.Load x address) (Solo s h b)
| SoloStoreFault address rhs s h b : solo_read h b (eval_expr s address) = None ->
    solo_fault (S.Store address rhs) (Solo s h b).

Inductive solo_step : C.command -> solo -> C.command -> solo -> Prop :=
| SoloPrimitive p annotation a b : solo_prim p a b -> solo_step (C.Prim (C.Common p) annotation) a halt b
| SoloFlush c s h loc v b : solo_step c (Solo s h ((loc, v) :: b)) c (Solo s (heap_update h loc v) b)
| SoloSeq first first' second a b : solo_step first a first' b ->
    solo_step (C.Seq first second) a (C.Seq first' second) b
| SoloSeqDone annotation next a : solo_step (C.Seq (C.skip annotation) next) a next a
| SoloChoiceLeft lhs rhs a : solo_step (C.Choice lhs rhs) a lhs a
| SoloChoiceRight lhs rhs a : solo_step (C.Choice lhs rhs) a rhs a
| SoloLoop body a : solo_step (C.Loop body) a (C.Choice halt (C.Seq body (C.Loop body))) a.

Inductive solo_steps : C.command -> solo -> C.command -> solo -> Prop :=
| SoloDone c a : solo_steps c a c a
| SoloMore c a c' b c'' d : solo_step c a c' b -> solo_steps c' b c'' d -> solo_steps c a c'' d.

Inductive solo_abort : C.command -> solo -> Prop :=
| SoloPrimitiveAbort p annotation a : solo_fault p a -> solo_abort (C.Prim (C.Common p) annotation) a
| SoloSeqAbort first second a : solo_abort first a -> solo_abort (C.Seq first second) a.

Lemma solo_steps_snoc c a c' b c'' d :
  solo_steps c a c' b -> solo_step c' b c'' d -> solo_steps c a c'' d.
Proof. induction 1; intros; [econstructor; [eassumption |constructor] |econstructor; eauto]. Qed.

(** The body of a block: straight sequential code on one fixed processor. *)
Fixpoint solo_body (i : processor) (c : C.command) : Prop :=
  match c with
  | C.Prim (C.Common S.Skip) _ => True
  | C.Prim (C.Common _) annotation => annotation = EVal (Z.pos i)
  | C.Prim _ _ | C.Parallel _ _ => False
  | C.Seq c1 c2 | C.Choice c1 c2 => solo_body i c1 /\ solo_body i c2
  | C.Loop body => solo_body i body
  end.

Definition block (i : processor) (body : C.command) : C.command := C.locked (EVal (Z.pos i)) body.

(** The whole block as one transition from an unlocked memory. Both ends
    have an empty own buffer, as LOCK and UNLOCK require. *)
Definition block_run active i body s m t m' : Prop :=
  active i /\ buffers m i = [] /\ lock_free m /\
  exists annotation u h,
    solo_steps body (Solo s (shared_heap m) []) (C.skip annotation) (Solo u h []) /\
    (forall x, t x = u x) /\ (forall loc, shared_heap m' loc = h loc) /\
    (forall j, buffers m' j = buffers m j) /\ lock_free m'.

Definition block_fault active i body s m : Prop :=
  active i /\ buffers m i = [] /\ lock_free m /\
  exists residual r, solo_steps body (Solo s (shared_heap m) []) residual r /\ solo_abort residual r.

Inductive block_step active : program_action -> C.command -> state -> C.command -> state -> Prop :=
| BlockPrimitive p annotation s m i final : eval_expr s annotation = Z.pos i ->
    primitive_step active (C.Common p) i (State s m) final ->
    block_step active (primitive_action (C.Common p) i) (C.Prim (C.Common p) annotation) (State s m) halt final
| BlockRun i body s m t m' : block_run active i body s m t m' ->
    block_step active (AcquireAction i) (block i body) (State s m) halt (State t m')
| BlockSeq action first first' second initial final : block_step active action first initial first' final ->
    block_step active action (C.Seq first second) initial (C.Seq first' second) final
| BlockSeqDone annotation next initial :
    block_step active OrdinaryAction (C.Seq (C.skip annotation) next) initial next initial
| BlockChoiceLeft lhs rhs initial : block_step active OrdinaryAction (C.Choice lhs rhs) initial lhs initial
| BlockChoiceRight lhs rhs initial : block_step active OrdinaryAction (C.Choice lhs rhs) initial rhs initial
| BlockLoop body initial : block_step active OrdinaryAction (C.Loop body) initial
    (C.Choice halt (C.Seq body (C.Loop body))) initial
| BlockParallelLeft action lhs lhs' rhs initial final : block_step active action lhs initial lhs' final ->
    block_step active action (C.Parallel lhs rhs) initial (C.Parallel lhs' rhs) final
| BlockParallelRight action lhs rhs rhs' initial final : block_step active action rhs initial rhs' final ->
    block_step active action (C.Parallel lhs rhs) initial (C.Parallel lhs rhs') final
| BlockParallelLeftDone annotation rhs initial :
    block_step active OrdinaryAction (C.Parallel (C.skip annotation) rhs) initial rhs initial
| BlockParallelRightDone lhs annotation initial :
    block_step active OrdinaryAction (C.Parallel lhs (C.skip annotation)) initial lhs initial.

Inductive block_abort active : C.command -> state -> Prop :=
| BlockPrimitiveAbort p annotation s m i : eval_expr s annotation = Z.pos i ->
    primitive_abort active (C.Common p) i (State s m) ->
    block_abort active (C.Prim (C.Common p) annotation) (State s m)
| BlockFault i body s m : block_fault active i body s m -> block_abort active (block i body) (State s m)
| BlockSeqAbort first second initial : block_abort active first initial ->
    block_abort active (C.Seq first second) initial
| BlockParallelLeftAbort lhs rhs initial : block_abort active lhs initial ->
    block_abort active (C.Parallel lhs rhs) initial
| BlockParallelRightAbort lhs rhs initial : block_abort active rhs initial ->
    block_abort active (C.Parallel lhs rhs) initial.

(** Static structure. LOCK and UNLOCK occur only as a block, and a thread
    with a block on processor [i] never runs beside a thread that may use [i]. *)
Fixpoint locks (c : C.command) (i : processor) : Prop :=
  match c with
  | C.Prim C.Lock annotation => annotation = EVal (Z.pos i)
  | C.Prim _ _ => False
  | C.Seq c1 c2 | C.Choice c1 c2 | C.Parallel c1 c2 => locks c1 i \/ locks c2 i
  | C.Loop body => locks body i
  end.

Fixpoint avoids (i : processor) (c : C.command) : Prop :=
  match c with
  | C.Prim (C.Common S.Skip) _ => True
  | C.Prim _ annotation => match annotation with EVal v => v <> Z.pos i | _ => False end
  | C.Seq c1 c2 | C.Choice c1 c2 | C.Parallel c1 c2 => avoids i c1 /\ avoids i c2
  | C.Loop body => avoids i body
  end.

Definition processors_apart left right : Prop :=
  (forall i, locks left i -> avoids i right) /\ (forall i, locks right i -> avoids i left).

Inductive structured : C.command -> Prop :=
| StructuredPrim p annotation : structured (C.Prim (C.Common p) annotation)
| StructuredBlock i body : solo_body i body -> structured (block i body)
| StructuredSeq c1 c2 : structured c1 -> structured c2 -> structured (C.Seq c1 c2)
| StructuredChoice c1 c2 : structured c1 -> structured c2 -> structured (C.Choice c1 c2)
| StructuredLoop c : structured c -> structured (C.Loop c)
| StructuredParallel c1 c2 : structured c1 -> structured c2 -> processors_apart c1 c2 ->
    disjoint (C.modifies c1) (C.fv c2) -> disjoint (C.modifies c2) (C.fv c1) ->
    structured (C.Parallel c1 c2).

(** Structural facts about block steps. *)
Theorem block_step_subset active action c S c' S' : block_step active action c S c' S' ->
  incl (C.fv c') (C.fv c) /\ incl (C.modifies c') (C.modifies c) /\
  (forall i, locks c' i -> locks c i) /\ (forall i, avoids i c -> avoids i c').
Proof.
  unfold incl; induction 1; cbn in *; repeat split; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat rewrite in_app_iff in *; intuition eauto.
Qed.

Lemma solo_step_unmodified c a c' b : solo_step c a c' b ->
  incl (C.fv c') (C.fv c) /\ incl (C.modifies c') (C.modifies c) /\
  forall x, ~ In x (C.modifies c) -> solo_stack b x = solo_stack a x.
Proof.
  unfold incl; induction 1; cbn in *; repeat split; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat rewrite in_app_iff in *; try solve [intuition eauto].
  destruct H; cbn in *; try reflexivity; apply update_other; intuition.
Qed.

Lemma solo_steps_unmodified c a c' b : solo_steps c a c' b ->
  incl (C.fv c') (C.fv c) /\ incl (C.modifies c') (C.modifies c) /\
  forall x, ~ In x (C.modifies c) -> solo_stack b x = solo_stack a x.
Proof.
  unfold incl; induction 1; [auto |].
  destruct (solo_step_unmodified _ _ _ _ H) as (F & M & U); destruct IHsolo_steps as (F' & M' & U').
  split; [auto |split; [auto |]]. intros x Hx; rewrite U' by auto; apply U, Hx.
Qed.

Theorem block_step_unmodified active action c S c' S' : block_step active action c S c' S' ->
  forall x, ~ In x (C.modifies c) -> registers S x = registers S' x.
Proof.
  induction 1; intros x Hx; cbn in Hx |- *; repeat rewrite in_app_iff in Hx; try reflexivity;
    try (apply IHblock_step; tauto).
  - exact (primitive_preserves_unmodified _ _ _ _ _ H0 x Hx).
  - destruct H as (_ & _ & _ & a & u & h & Hrun & Ht & _). rewrite Ht.
    symmetry; apply (proj2 (proj2 (solo_steps_unmodified _ _ _ _ Hrun))); tauto.
Qed.

Lemma structured_parallel_inv c1 c2 : structured (C.Parallel c1 c2) ->
  structured c1 /\ structured c2 /\ processors_apart c1 c2 /\
  disjoint (C.modifies c1) (C.fv c2) /\ disjoint (C.modifies c2) (C.fv c1).
Proof. intros H; inversion H; subst; auto. Qed.

Theorem block_step_structured active action c S c' S' : block_step active action c S c' S' ->
  structured c -> structured c'.
Proof.
  induction 1; intros Hc; try (inversion Hc; subst; assumption).
  - constructor.
  - constructor.
  - inversion Hc; subst; [inversion H |constructor; auto].
  - inversion Hc; subst. repeat constructor; assumption.
  - apply structured_parallel_inv in Hc; destruct Hc as (H1 & H2 & [P1 P2] & D1 & D2).
    destruct (block_step_subset _ _ _ _ _ _ H) as (F & M & L & A).
    constructor; auto; [split; auto | |]; intros x Hx Hy; [apply (D1 x) |apply (D2 x)]; auto.
  - apply structured_parallel_inv in Hc; destruct Hc as (H1 & H2 & [P1 P2] & D1 & D2).
    destruct (block_step_subset _ _ _ _ _ _ H) as (F & M & L & A).
    constructor; auto; [split; auto | |]; intros x Hx Hy; [apply (D1 x) |apply (D2 x)]; auto.
Qed.

(** A block behaves the same after changes it cannot see. *)
Definition solo_sees (xs : list ident) (a b : solo) : Prop :=
  agrees xs (solo_stack a) (solo_stack b) /\ (forall loc, solo_heap a loc = solo_heap b loc) /\
  solo_buffer a = solo_buffer b.

Lemma solo_read_sees xs a b v : solo_sees xs a b ->
  solo_read (solo_heap a) (solo_buffer a) v = solo_read (solo_heap b) (solo_buffer b) v.
Proof. intros (_ & Hh & Hb); destruct v; cbn; try reflexivity. rewrite Hb, Hh; reflexivity. Qed.

Lemma agrees_update_both xs s t x v : agrees xs s t -> agrees xs (update s x v) (update t x v).
Proof. intros H y Hy; unfold update; destruct (PeanoNat.Nat.eq_dec y x); auto. Qed.

Lemma agrees_incl xs ys s t : incl xs ys -> agrees ys s t -> agrees xs s t.
Proof. intros H A x Hx; apply A, H, Hx. Qed.

Lemma solo_prim_sees xs p a b a0 : solo_prim p a b -> incl (S.primitive_fv p) xs -> solo_sees xs a a0 ->
  exists b0, solo_prim p a0 b0 /\ solo_sees xs b b0.
Proof.
  intros Hstep Hfv Hsees; pose proof Hsees as (Hs & Hh & Hb); destruct a0 as [s0 h0 b0].
  destruct Hstep; cbn in *.
  - eexists; split; [constructor |]. split; [|split; assumption]; cbn.
    rewrite <- (eval_expr_agrees rhs s s0) by (eapply agrees_incl; [|exact Hs]; intros y Hy; apply Hfv; right; exact Hy).
    apply agrees_update_both, Hs.
  - eexists; split; [constructor |exact Hsees].
    rewrite <- (eval_bexpr_agrees condition s s0); [assumption |eapply agrees_incl; eassumption].
  - eexists; split; [constructor |exact Hsees].
    rewrite <- (eval_bexpr_agrees condition s s0); [assumption |eapply agrees_incl; eassumption].
  - eexists; split; [constructor |].
    + rewrite <- (eval_expr_agrees address s s0) by (eapply agrees_incl; [|exact Hs]; intros y Hy; apply Hfv; right; exact Hy).
      rewrite <- (solo_read_sees _ _ _ _ Hsees); exact H.
    + split; [apply agrees_update_both, Hs |split; assumption].
  - eexists; split; [econstructor |].
    + rewrite <- (eval_expr_agrees address s s0); [exact H |eapply agrees_incl; [|exact Hs]; intros y Hy; apply Hfv, in_or_app; auto].
    + rewrite <- (solo_read_sees _ _ _ _ Hsees); exact H0.
    + split; [exact Hs |split; [exact Hh |]]; cbn.
      rewrite Hb, (eval_expr_agrees rhs s s0); [reflexivity |eapply agrees_incl; [|exact Hs]; intros y Hy; apply Hfv, in_or_app; auto].
  - subst; eexists; split; [constructor |exact Hsees].
Qed.

Lemma solo_step_sees xs c a c' b a0 : solo_step c a c' b -> incl (C.fv c) xs -> solo_sees xs a a0 ->
  exists b0, solo_step c a0 c' b0 /\ solo_sees xs b b0.
Proof.
  intros Hstep; revert a0; induction Hstep; intros a0 Hfv Hsees; cbn in Hfv;
    try (exists a0; split; [constructor |exact Hsees]).
  - destruct (solo_prim_sees xs _ _ _ _ H (fun x Hx => Hfv x (in_or_app _ _ _ (or_introl Hx))) Hsees) as (b0 & Hb & Hs).
    exists b0; split; [constructor; exact Hb |exact Hs].
  - destruct a0 as [s0 h0 b0], Hsees as (Hs & Hh & Hb); cbn in *; subst.
    eexists; split; [constructor |]. split; [exact Hs |split; [|reflexivity]].
    intros l; cbn; unfold heap_update; destruct (Pos.eq_dec l loc); auto.
  - destruct (IHHstep a0 (fun x Hx => Hfv x (in_or_app _ _ _ (or_introl Hx))) Hsees) as (b0 & Hb & Hs).
    exists b0; split; [constructor; exact Hb |exact Hs].
Qed.

Lemma solo_steps_sees xs c a c' b a0 : solo_steps c a c' b -> incl (C.fv c) xs -> solo_sees xs a a0 ->
  exists b0, solo_steps c a0 c' b0 /\ solo_sees xs b b0.
Proof.
  intros Hsteps; revert a0; induction Hsteps; intros a0 Hfv Hsees; [exists a0; split; [constructor |exact Hsees] |].
  destruct (solo_step_sees _ _ _ _ _ _ H Hfv Hsees) as (b0 & Hb & Hs).
  destruct (IHHsteps b0) as (d0 & Hd & Hs'); [|exact Hs |].
  - intros x Hx; apply Hfv, (proj1 (solo_step_unmodified _ _ _ _ H)), Hx.
  - exists d0; split; [econstructor; eassumption |exact Hs'].
Qed.

Lemma solo_abort_sees xs c a a0 : solo_abort c a -> incl (C.fv c) xs -> solo_sees xs a a0 -> solo_abort c a0.
Proof.
  induction 1; intros Hfv Hsees; cbn in Hfv.
  - constructor. pose proof Hsees as (Hs & Hh & Hb); destruct a0 as [s0 h0 b0]; destruct H; cbn in *; constructor.
    + rewrite <- (eval_bexpr_agrees condition s s0); [assumption |].
      eapply agrees_incl; [|exact Hs]; intros y Hy; apply Hfv, in_or_app; auto.
    + rewrite <- (eval_expr_agrees address s s0), <- (solo_read_sees _ _ _ _ Hsees); [assumption |].
      eapply agrees_incl; [|exact Hs]; intros y Hy; apply Hfv; right; apply in_or_app; auto.
    + rewrite <- (eval_expr_agrees address s s0), <- (solo_read_sees _ _ _ _ Hsees); [assumption |].
      eapply agrees_incl; [|exact Hs]; intros y Hy; apply Hfv; repeat rewrite in_app_iff; auto.
  - constructor; apply IHsolo_abort; [|exact Hsees]. intros x Hx; apply Hfv, in_or_app; auto.
Qed.

Lemma solo_step_heap_grows c a c' b : solo_step c a c' b -> forall loc,
  solo_heap b loc = None -> solo_heap a loc = None.
Proof.
  induction 1; intros l Hl; cbn in *; auto.
  - destruct H; exact Hl.
  - unfold heap_update in Hl; destruct (Pos.eq_dec l loc); [discriminate |exact Hl].
Qed.

Lemma solo_steps_heap_grows c a c' b : solo_steps c a c' b -> forall loc,
  solo_heap b loc = None -> solo_heap a loc = None.
Proof. induction 1; intros l Hl; [exact Hl |eapply solo_step_heap_grows; eauto]. Qed.

Lemma solo_step_body i c a c' b : solo_step c a c' b -> solo_body i c -> solo_body i c'.
Proof. induction 1; cbn; tauto. Qed.
Lemma solo_steps_body i c a c' b : solo_steps c a c' b -> solo_body i c -> solo_body i c'.
Proof. induction 1; intros; [assumption |apply IHsolo_steps; eapply solo_step_body; eassumption]. Qed.

Lemma block_mentions i body : incl (C.fv body) (C.fv (block i body)) /\
  incl (C.modifies body) (C.modifies (block i body)) /\ locks (block i body) i.
Proof. unfold incl; cbn; repeat split; intros; repeat rewrite in_app_iff; auto. Qed.

Lemma buffer_lookup_in b loc v : buffer_lookup b loc = Some v -> In (loc, v) b.
Proof.
  induction b as [|[l w] b IH]; cbn; [discriminate |].
  destruct (buffer_lookup b loc) eqn:E; [intros H; injection H as ->; auto |].
  destruct (Pos.eq_dec loc l); [intros H; injection H as ->; subst; auto |discriminate].
Qed.
