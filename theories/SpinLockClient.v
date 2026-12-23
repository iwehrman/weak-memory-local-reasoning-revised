From Stdlib Require Import List Arith Lia ZArith.
From WMLR Require Import Specifications Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing OperationalSemantics ProgramSteps
  Assertions AssertionSemantics ConcreteAssertions RepairedAssertions PersistentAssertions PersistentRules
  AssertionDerivation AssertionSoundness Safety TemporalSafety
  InvariantFragment OwnedHeap NamedLockSyntax
  BufferedPoolCandidate BufferedPoolCalculus
  AtomicBlocks BlockPoolSafety BlockPoolRules BlockPoolCalculus SequentialBlocks SpinLock.
Import ListNotations.

(** Two cells kept equal under a spinlock. Every write below, the release
    included, is an ordinary buffered store, and there is no fence. *)
Definition at_cell c e : A.assertion := writer_points_to (EVal (Z.pos c)) e.
Definition equal_cells c d v : A.assertion := A.Exists v (A.Spatial (at_cell c (EVar v)) (at_cell d (EVar v))).
Definition prim actor p : C.command := C.Prim (C.Common p) (EVal (Z.pos actor)).
Definition next y : expr := EAdd (EVar y) (EVal 1%Z).
Definition critical actor c d y z : C.command :=
  C.Seq (prim actor (S.Load y (EVal (Z.pos c))))
  (C.Seq (prim actor (S.Load z (EVal (Z.pos d))))
  (C.Seq (prim actor (S.Assert (BEq (EVar y) (EVar z))))
  (C.Seq (prim actor (S.Store (EVal (Z.pos c)) (next y)))
         (prim actor (S.Store (EVal (Z.pos d)) (next y)))))).
Definition bump actor flag c d x y z : C.command :=
  C.Seq (spin_acquire actor flag x) (C.Seq (critical actor c d y z) (spin_release actor flag)).

Lemma at_cell_fv c e x : In x (A.fv (at_cell c e)) <-> In x (expr_fv e).
Proof. unfold at_cell; rewrite writer_points_to_fv; cbn; tauto. Qed.

Lemma equal_cells_closed c d v : A.fv (equal_cells c d v) = [].
Proof.
  destruct (A.fv (equal_cells c d v)) as [|x l] eqn:E; [reflexivity |]. exfalso.
  assert (H : In x (A.fv (equal_cells c d v))) by (rewrite E; left; reflexivity).
  unfold equal_cells in H; cbn [A.fv] in H; apply in_remove in H; destruct H as [H Hne].
  apply in_app_iff in H; destruct H as [H |H]; apply at_cell_fv in H; cbn in H; intuition congruence.
Qed.

Lemma equal_cells_fragment c d v : invariant_fragment (equal_cells c d v).
Proof. repeat constructor. Qed.

Lemma at_cell_value active s t (r : resource active) c e e' : eval_expr s e = eval_expr t e' ->
  persistent_models active s r (at_cell c e) -> persistent_models active t r (at_cell c e').
Proof.
  intros E H; destruct (writer_points_to_shape _ _ _ _ _ H) as (l & o & El & Ho & Hh & Hb & Hf & Hm).
  eapply writer_points_to_from_shape; [exact El |exact Ho |rewrite <- E; exact Hh |exact Hb |exact Hf |exact Hm].
Qed.

Lemma equal_cells_exclusive active c d v : exclusive active (equal_cells c d v).
Proof.
  intros s r (a & b & [[[Hdis _] _] _] & [v1 (a1 & a2 & [Ha _] & H1 & _)] & [v2 (b1 & b2 & [Hb _] & H2 & _)]).
  exfalso. destruct (writer_points_to_shape _ _ _ _ _ H1) as (l1 & o1 & E1 & _ & Hh1 & _).
  destruct (writer_points_to_shape _ _ _ _ _ H2) as (l2 & o2 & E2 & _ & Hh2 & _).
  cbn in E1, E2; injection E1 as <-; injection E2 as <-. apply (Hdis c).
  - apply (SpatialExchange.spatial_merge_domain _ _ _ (proj2 Ha)); left; left; eexists.
    unfold resource_memory in Hh1; rewrite Hh1; apply heap_update_same.
  - apply (SpatialExchange.spatial_merge_domain _ _ _ (proj2 Hb)); left; left; eexists.
    unfold resource_memory in Hh2; rewrite Hh2; apply heap_update_same.
Qed.

Lemma drained_mono active annotation P Q : persistent_entails active P Q ->
  persistent_entails active (drained annotation P) (drained annotation Q).
Proof. intros H s r Hd later Hl a out Ha Hc; apply H; exact (Hd later Hl a out Ha Hc). Qed.

Lemma entails_swap active P Q : persistent_entails active (A.Spatial P Q) (A.Spatial Q P).
Proof. intros s r (a & b & Hsp & HP & HQ); exists b, a; split; [apply spatial_comm, Hsp |auto]. Qed.

(** Inside the lock this is ordinary separation logic. The last line of the
    critical section is still waiting in the buffer when the proof ends. *)
Theorem critical_derived active J actor c d v y z : A.fv J = [] -> v <> y -> v <> z -> y <> z ->
  block_derivation active J (equal_cells c d v) (critical actor c d y z)
    (drained (EVal (Z.pos actor)) (equal_cells c d v)).
Proof.
  intros HJ Hvy Hvz Hyz.
  set (cv := at_cell c (EVar v)). set (dv := at_cell d (EVar v)).
  set (yv := A.Pure (BEq (EVar y) (EVar v))). set (zv := A.Pure (BEq (EVar z) (EVar v))).
  assert (Hcv : forall x, In x (A.fv cv) -> x = v) by (intros x H; apply at_cell_fv in H; cbn in H; intuition).
  assert (Hdv : forall x, In x (A.fv dv) -> x = v) by (intros x H; apply at_cell_fv in H; cbn in H; intuition).
  apply BlockExists.
  { rewrite HJ; intros []. }
  { cbn; intuition. }
  { unfold drained; cbn [A.fv]; rewrite equal_cells_closed; cbn; tauto. }
  eapply BlockSequence with (M := A.Spatial dv (A.And cv yv)).
  { eapply BlockConsequence with (P' := A.Spatial dv cv); [apply entails_swap | |intros s r H; exact H].
    apply BlockFrame; [apply BlockPrimitiveRule, BufferedLoad; [rewrite HJ; intros [] |cbn; intuition congruence] |].
    intros x [<- |[]] Hx; apply Hdv in Hx; congruence. }
  eapply BlockSequence with (M := A.Spatial (A.And cv yv) (A.And dv zv)).
  { eapply BlockConsequence with (P' := A.Spatial (A.And cv yv) dv); [apply entails_swap | |intros s r H; exact H].
    apply BlockFrame; [apply BlockPrimitiveRule, BufferedLoad; [rewrite HJ; intros [] |cbn; intuition congruence] |].
    intros x [<- |[]] Hx; cbn [A.fv] in Hx; apply in_app_iff in Hx; destruct Hx as [Hx |Hx];
      [apply Hcv in Hx; congruence |cbn in Hx; intuition congruence]. }
  eapply BlockSequence with (M := A.Spatial dv cv).
  { eapply BlockConsequence; [|apply BlockPrimitiveRule, BufferedAssert |intros s r H; exact H].
    intros s r (a & b & Hsp & [Ha Hy] & [Hb Hz]). split.
    - cbn in Hy, Hz |- *. apply Z.eqb_eq in Hy, Hz; apply Z.eqb_eq; congruence.
    - exists b, a; split; [apply spatial_comm, Hsp |auto]. }
  eapply BlockSequence.
  { apply BlockFrame; [apply BlockPrimitiveRule, BufferedStore |intros x []]. }
  eapply BlockConsequence; [apply entails_swap | |].
  { apply BlockFrame; [apply BlockPrimitiveRule, BufferedStore |intros x []]. }
  intros s r (a & b & Hsp & Ha & Hb).
  apply (drained_mono active _ (A.Spatial (at_cell c (next y)) (at_cell d (next y)))).
  - intros t q (a' & b' & Hsp' & Ha' & Hb'). exists (eval_expr t (next y)), a', b'; split; [exact Hsp' |split];
      (eapply at_cell_value; [|eassumption]); cbn; rewrite update_same; reflexivity.
  - apply (assertion_derivation_sound _ _ _ (drained_spatial active _ _ _)).
    exists a, b; split; [exact Hsp |split].
    + exact (assertion_derivation_sound _ _ _ (drained_store active _ _ _ _) _ _ Ha).
    + exact (assertion_derivation_sound _ _ _ (drained_store active _ _ _ _) _ _ Hb).
Qed.

Theorem bump_derived active actor flag c d v x y z : active actor -> v <> y -> v <> z -> y <> z ->
  block_derivation active (spin_invariant flag (equal_cells c d v)) A.Emp (bump actor flag c d x y z) A.Emp.
Proof.
  intros Ha H1 H2 H3.
  assert (HJ : A.fv (spin_invariant flag (equal_cells c d v)) = []).
  { destruct (A.fv (spin_invariant flag (equal_cells c d v))) as [|w l] eqn:E; [reflexivity |]. exfalso.
    assert (H : In w (A.fv (spin_invariant flag (equal_cells c d v)))) by (rewrite E; left; reflexivity).
    apply spin_invariant_fv in H; rewrite equal_cells_closed in H; exact H. }
  eapply BlockSequence; [apply spin_acquire_derived; [apply invariant_fragment_transferable, equal_cells_fragment |rewrite equal_cells_closed; intros []] |].
  eapply BlockSequence; [apply critical_derived; assumption |].
  apply spin_release_derived; [exact Ha |apply equal_cells_exclusive].
Qed.

(** Lock at 1, cells at 2 and 3; one thread per processor. *)
Definition client_active (i : processor) : Prop := i = 1%positive \/ i = 2%positive.
Definition client_invariant : A.assertion := spin_invariant 1 (equal_cells 2 3 6).
Definition client : C.command := C.Parallel (bump 1 1 2 3 0 1 2) (bump 2 1 2 3 3 4 5).
Definition client_heap : heap := fun loc =>
  if Pos.leb loc 3%positive then Some 0%Z else None.
Definition client_memory : memory := Memory client_heap empty_buffers no_blocked.

Theorem client_derived : block_derivation client_active client_invariant
  (A.Spatial A.Emp A.Emp) client (A.Spatial A.Emp A.Emp).
Proof.
  assert (HJ : forall x, ~ In x (A.fv client_invariant)).
  { intros x H; apply spin_invariant_fv in H; rewrite equal_cells_closed in H; exact H. }
  apply BlockParallelRule.
  - apply bump_derived; [left; reflexivity |discriminate..].
  - apply bump_derived; [right; reflexivity |discriminate..].
  - split; intros x Hx Hy; cbn in Hx, Hy; intuition (subst; discriminate).
  - intros x _; apply HJ.
  - intros x _; apply HJ.
  - split; intros i Hi; cbn in Hi |- *; intuition congruence.
Qed.

Lemma cell_full_resource loc v s : exists r : resource client_active,
  proj1_sig r = Generalized (Memory (heap_update empty_heap loc v) empty_buffers no_blocked) client_active /\
  forall e, eval_expr s e = v -> persistent_models client_active s r (at_cell loc e).
Proof.
  assert (Hwf : generalized_well_formed client_active
    (Generalized (Memory (heap_update empty_heap loc v) empty_buffers no_blocked) client_active)).
  { split; [split; [intros i [] |reflexivity] |split; [auto |]].
    intros Hn; exfalso; apply (Hn 1%positive); left; reflexivity. }
  exists (exist _ _ Hwf); split; [reflexivity |]. intros e He.
  eapply writer_points_to_from_shape with (owner := 1%positive);
    [reflexivity |left; reflexivity |rewrite He; reflexivity |reflexivity |intros i [] |left; reflexivity].
Qed.

Lemma heaps_spatial (a b r : resource client_active) ha hb h :
  proj1_sig a = Generalized (Memory ha empty_buffers no_blocked) client_active ->
  proj1_sig b = Generalized (Memory hb empty_buffers no_blocked) client_active ->
  proj1_sig r = Generalized (Memory h empty_buffers no_blocked) client_active ->
  (forall l, ha l = None \/ hb l = None) -> (forall l, h l = heap_override ha hb l) ->
  spatial (proj1_sig a) (proj1_sig b) (proj1_sig r).
Proof.
  intros -> -> -> Hd Hh; split; [split |intros i; cbn; tauto].
  - split; [|intros i []]. intros l [[v Hv] |[i [v []]]] [[w Hw] |[j [w []]]]; cbn in *. destruct (Hd l); congruence.
  - split; [exact Hh |split; [intros i; constructor |intros i; cbn; unfold no_blocked; tauto]].
Qed.

Lemma client_start s : persistent_full_satisfies client_active s client_memory client_invariant.
Proof.
  assert (Hwf : forall h, generalized_well_formed client_active (Generalized (Memory h empty_buffers no_blocked) client_active)).
  { intros h; split; [split; [intros i [] |reflexivity] |split; [auto |]].
    intros Hn; exfalso; apply (Hn 1%positive); left; reflexivity. }
  exists (exist _ _ (Hwf client_heap)); split; [reflexivity |].
  apply spin_initialize; [apply equal_cells_fragment |].
  destruct (cell_full_resource 1%positive 0%Z s) as (l & El & Hl).
  destruct (cell_full_resource 2%positive 0%Z (update s 6 0%Z)) as (c & Ec & Hc).
  destruct (cell_full_resource 3%positive 0%Z (update s 6 0%Z)) as (d & Ed & Hd).
  set (hcd := fun q => if Pos.eq_dec q 2%positive then Some 0%Z else if Pos.eq_dec q 3%positive then Some 0%Z else None).
  exists l, (exist _ _ (Hwf hcd)); split; [|split].
  - eapply heaps_spatial; [exact El |reflexivity |reflexivity | |]; intros q; unfold hcd, heap_override, heap_update, empty_heap, client_heap.
    + destruct (Pos.eq_dec q 1%positive) as [-> |]; auto.
    + destruct (Pos.eq_dec q 2%positive) as [-> |]; [reflexivity |]. destruct (Pos.eq_dec q 3%positive) as [-> |]; [reflexivity |].
      destruct (Pos.eq_dec q 1%positive) as [-> |]; [reflexivity |]. destruct (Pos.leb_spec q 3%positive); [lia |reflexivity].
  - apply Hl; reflexivity.
  - exists 0%Z, c, d; split; [|split; [apply Hc; reflexivity |apply Hd; reflexivity]].
    eapply heaps_spatial; [exact Ec |exact Ed |reflexivity | |]; intros q; unfold hcd, heap_override, heap_update, empty_heap;
      destruct (Pos.eq_dec q 2%positive) as [-> |]; auto; destruct (Pos.eq_dec q 3%positive); auto.
Qed.

(** No machine execution, however its steps and flushes interleave, lets a
    thread see one of the two writes without the other. *)
Theorem client_never_faults n s last t final : execution client_active n client s client_memory last t final ->
  ~ abort client_active last (State t final) /\
  (terminal last -> lock_free final /\ exists local pool,
    memory_spatial pool (resource_memory client_active local) final /\
    persistent_full_satisfies client_active t pool client_invariant).
Proof.
  intros Hrun.
  assert (Hempty : persistent_models client_active s (empty_resource_value client_active) (A.Spatial A.Emp A.Emp)).
  { exists (empty_resource_value client_active), (empty_resource_value client_active); split; [apply spatial_empty_left |].
    split; (split; [reflexivity |split; [reflexivity |intros i []]]). }
  destruct (block_derivation_adequacy _ _ _ _ _ client_derived n s client_memory last t final
    (empty_resource_value client_active) client_memory Hempty (client_start s)
    (proj1 (spatial_empty_right (Generalized client_memory client_active))) (fun i H => H) Hrun) as [Hok Hend].
  split; [exact Hok |]. intros Hlast; destruct (Hend Hlast) as (local & pool & Hsp & Hf & HJ & _).
  split; [exact Hf |exists local, pool; auto].
Qed.
