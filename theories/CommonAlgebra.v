From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Machine BufferRelations Separation RepairedSeparation
  GeneralizedFlushing Assertions AssertionSemantics ConcreteAssertions PersistentAssertions
  PersistentRules TemporalSafety OwnershipTransfer OwnedSafety OwnedCommonSplit CommonLaws
  AssertionUnits AssertionAlgebra AssertionLockAlgebra AssertionBarrierAlgebra
  AssertionAlgebraCounterexamples ExecutionExamples.
Import ListNotations.

(** Predicate combinators accept arbitrary predicates. Laws that need an
    assertion's insensitivity to extra marks use denotations of the full
    enlarged grammar, including wands. *)
Definition denote active s p : pred active := fun r => persistent_models active s r p.
Definition serial active (P Q : pred active) : pred active :=
  fun r => exists a b : resource active,
    repaired_temporal active (proj1_sig a) (proj1_sig b) (proj1_sig r) /\ P a /\ Q b.

Section Laws.
Variable active : processor_domain.
Local Notation "p '⋄' q" := (together active p q) (at level 40).
Variable s : stack.
Local Notation "'D' p" := (denote active s p) (at level 10).

Theorem common_inclusions P Q r :
  (P ⋄ Q) r -> apart active P Q r /\ serial active P Q r.
Proof. intros (a & b & [S T] & A & B). split; exists a,b; auto. Qed.

Theorem common_mono (P P' Q Q' : pred active) :
  (forall a, P a -> P' a) -> (forall b, Q b -> Q' b) ->
  forall r, (P ⋄ Q) r -> (P' ⋄ Q') r.
Proof. intros L R r (a & b & H & A & B). exists a,b; auto. Qed.

Definition closed (P : pred active) :=
  forall a b, resource_future active a b -> P a -> P b.

Theorem common_closed P Q : closed P -> closed Q -> closed (P ⋄ Q).
Proof.
  intros L R r t H (a & b & [S T] & A & B).
  destruct (resource_common_future_split _ _ _ _ _ H S T) as (u & v & U & V & W).
  exists u,v; split; [exact W |split; [exact (L a u U A) |exact (R b v V B)]].
Qed.

Theorem common_unit_right p r : (D p ⋄ D A.Emp) r <-> D p r.
Proof.
  transitivity (persistent_models active s r (A.Temporal p A.Emp)); [|apply assertion_unit_temporal_right].
  split.
  - intros H. exact (proj2 (common_inclusions _ _ _ H)).
  - intros (a & b & T & P & E). exists a,b; split; [split; [|exact T] |auto].
    exact (assertion_temporal_empty_right_spatial active _ _ _ E T).
Qed.

Theorem common_unit_left p r : (D A.Emp ⋄ D p) r <-> D p r.
Proof.
  split.
  - intros H. apply (proj1 (assertion_unit_temporal_left active p s r)).
    exact (proj2 (common_inclusions _ _ _ H)).
  - intro H. apply (proj2 (assertion_unit_temporal_left active p s r)) in H.
    destruct H as (a & b & T & E & P). exists a,b; split; [split; [|exact T] |auto].
    exact (assertion_temporal_empty_left_spatial active _ _ _ E T).
Qed.

Theorem common_lock_right p i r :
  (D p ⋄ D (A.Lock i)) r <-> D (A.Temporal p (A.Lock i)) r.
Proof.
  split; [intro H; exact (proj2 (common_inclusions _ _ _ H)) |].
  intros (a & b & T & P & L). exists a,b; split; [split; [|exact T] |auto].
  destruct (assertion_lock_shape _ _ _ _ L) as [E F].
  exact (assertion_temporal_bufferless_right_spatial active _ _ _ E F T).
Qed.

Theorem common_lock_left p i r :
  (D (A.Lock i) ⋄ D p) r <-> D (A.Temporal (A.Lock i) p) r.
Proof.
  split; [intro H; exact (proj2 (common_inclusions _ _ _ H)) |].
  intros (a & b & T & L & P). exists a,b; split; [split; [|exact T] |auto].
  destruct (assertion_lock_shape _ _ _ _ L) as [E F].
  exact (assertion_temporal_bufferless_left_spatial active _ _ _ E F T).
Qed.

Theorem common_lock p i r :
  ((D p ⋄ D (A.Lock i)) r <-> (D (A.Lock i) ⋄ D p) r) /\
  ((D p ⋄ D (A.Lock i)) r <-> D (A.Spatial p (A.Lock i)) r).
Proof.
  rewrite common_lock_right, common_lock_left. unfold denote.
  rewrite assertion_temporal_lock_right_spatial, assertion_temporal_lock_left_spatial.
  split; [apply assertion_spatial_commutative |reflexivity].
Qed.

Theorem common_lock_exclusive i j k :
  active k -> k <> i -> k <> j -> forall r,
  ~ (D (A.Lock (EVal (Z.pos i))) ⋄ D (A.Lock (EVal (Z.pos j)))) r.
Proof.
  intros K X Y r H.
  pose proof (assertion_lock_multiplication_common_blocker SpatialKind active i j k K X Y s r
    (proj1 (common_inclusions _ _ _ H))) as E. discriminate.
Qed.

Theorem common_same_lock i : two_active_processors active -> forall r,
  ~ (D (A.Lock (EVal (Z.pos i))) ⋄ D (A.Lock (EVal (Z.pos i)))) r.
Proof.
  intros K r H. pose proof (assertion_same_lock_exclusive SpatialKind active i K s r
    (proj1 (common_inclusions _ _ _ H))) as E. discriminate.
Qed.

Theorem common_barrier p i r :
  (D p ⋄ D (A.Barrier i)) r <-> D (A.Temporal p (A.Barrier i)) r.
Proof.
  split; [intro H; exact (proj2 (common_inclusions _ _ _ H)) |].
  intros (a & b & T & P & B). exists a,b; split; [split; [|exact T] |auto].
  eapply assertion_temporal_empty_right_spatial; [exact (proj1 B) |exact T].
Qed.

Theorem common_barrier_idempotent i r :
  (D (A.Barrier i) ⋄ D (A.Barrier i)) r <-> D (A.Barrier i) r.
Proof. rewrite common_barrier. exact (assertion_barrier_idempotent TemporalKind active i s r). Qed.

Theorem common_lock_barrier i j r :
  (D (A.Lock i) ⋄ D (A.Barrier j)) r <-> D (A.Spatial (A.Lock i) (A.Barrier j)) r.
Proof. rewrite common_barrier. apply assertion_lock_barrier_temporal_spatial. Qed.


(** The forward proof adds marks without changing addresses. In reverse
    use the temporal law just to obtain a drained barrier witness. Keep
    the input split for the two assertions, so it is still spatial. *)
Theorem common_barrier_distribution p q i r :
  serial active (D p ⋄ D q) (D (A.Barrier i)) r <->
  (D (A.Temporal p (A.Barrier i)) ⋄ D (A.Temporal q (A.Barrier i))) r.
Proof.
  split.
  - intros (mid & bar & T & (a & b & [S U] & P & Q) & B).
    pose proof (temporal_emp_memory_right _ _ _ _ (proj1 B) T) as [Eh [Eb Ek]].
    assert (F : forall j, complete (proj1_sig bar) j ->
      buffers (resource_memory active a) j = [] /\ buffers (resource_memory active b) j = []).
    { intros j J. pose proof (proj1 (proj2 (proj2 T)) j J) as E.
      rewrite (proj1 (proj2 (proj2 (proj1 (proj2 U)))) j) in E. apply app_eq_nil,E. }
    pose (u := assertion_add_marks active a bar).
    pose (v := assertion_add_marks active b bar).
    assert (V : repaired_temporal active (proj1_sig u) (proj1_sig v) (proj1_sig r)).
    { destruct U as [H [[C [Hh [Hb Hk]]] [Before M]]]. split; [exact H |]. split.
      - split; [exact C |]. split; [intro x; rewrite Eh; apply Hh |].
        split; [intro j; rewrite Eb; apply Hb |intro j; rewrite Ek; apply Hk].
      - split.
        + intros j [J|J]; [apply Before,J |exact (proj1 (F j J))].
        + intro j. rewrite (proj2 (proj2 (proj2 T)) j),(M j). unfold u,v; cbn; tauto. }
    exists u,v. split.
    + split; [apply (common_temporal_spatial active); [exact (proj1 (proj1 (proj1 S))) |exact V] |exact V].
    + split; apply assertion_barrier_suffix_add; try assumption;
        intros j J; [exact (proj1 (F j J)) |exact (proj2 (F j J))].
  - intros (a & b & C & P & Q).
    assert (H : persistent_models active s r (A.Temporal (A.Temporal p q) (A.Barrier i))).
    { apply assertion_barrier_distributes_temporal. exists a,b. exact (conj (proj2 C) (conj P Q)). }
    apply assertion_barrier_suffix_shape in H.
    destruct H as (_ & bar & B & F & M). exists r,bar. split.
    + apply assertion_empty_suffix_intro; [exact (proj1 B) |exact F |exact M].
    + split; [exists a,b |exact B]. split; [exact C |]. split;
        eapply assertion_barrier_suffix_elim; [exact P |exact Q].
Qed.
End Laws.

Theorem common_two_locks s :
  together two_processors (denote two_processors s (A.Lock (EVal 1%Z)))
    (denote two_processors s (A.Lock (EVal 2%Z))) algebra_both_blocked.
Proof.
  exists (algebra_lock_resource 1%positive (or_introl eq_refl)),
    (algebra_lock_resource 2%positive (or_intror eq_refl)).
  split; [exact algebra_lock_split |split; apply algebra_lock_models].
Qed.
