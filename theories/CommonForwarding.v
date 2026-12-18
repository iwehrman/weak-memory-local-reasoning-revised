From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  SpatialExchange PrivateOwnership Assertions AssertionSemantics ConcreteAssertions
  PersistentAssertions OperationalSemantics TemporalSafety InvariantFragment OwnedSafety
  OwnedResources OwnedHeapResources OwnedCalculus OwnedBufferedLoad AssertionExchange
  AssertionWriteAlgebra CommonLaws CommonAlgebra.
Import ListNotations.

(** Upper bound on the preconditions obtainable for the single instruction
    x := [1]_i with the two load axioms and only address-disjoint frames.
    Ignore postconditions and freshness, allow arbitrary
    predicates as tails, arbitrary semantic strengthening and arbitrary
    stack changes. The latter even covers existential introduction without
    its freshness test, since the instruction uses constant expressions.
    Every common split and every spatial split is address-disjoint. *)
Section Forwarding.
Variable active : processor_domain.
Variable i : processor.

Inductive disjoint_load_input : (stack -> pred active) -> Prop :=
| LoadWriteInput v (tail : stack -> pred active) :
    disjoint_load_input (fun s => apart active
      (denote active s (A.LeadsTo (EVal 1%Z) (EVal (Z.pos i)) v)) (tail s))
| LoadCellInput v (tail : stack -> pred active) :
    disjoint_load_input (fun s => apart active
      (denote active s (writer_points_to (EVal 1%Z) v)) (tail s))
| LoadFrameInput P (R : stack -> pred active) :
    disjoint_load_input P ->
    disjoint_load_input (fun s => apart active (R s) (P s))
| LoadStrengthenInput P (Q : stack -> pred active) :
    disjoint_load_input P -> (forall s r, Q s r -> P s r) -> disjoint_load_input Q
| LoadCasesInput (X : Type) (P : X -> stack -> pred active) :
    (forall x, disjoint_load_input (P x)) ->
    disjoint_load_input (fun s r => exists x, P x s r)
| LoadStackInput P (f : stack -> stack) :
    disjoint_load_input P -> disjoint_load_input (fun s => P (f s)).

(** Pull all the frames to one side. The remaining atom must be an
    isolated write, possibly attributed to a different marked processor. *)
Theorem disjoint_load_isolates P :
  disjoint_load_input P -> forall s r, P s r ->
  exists frame atom j v,
    memory_spatial frame (underlying atom) (resource_memory active r) /\
    write_atom active 1%Z (Z.pos j) v atom.
Proof.
  induction 1; intros s r Hpre.
  - destruct Hpre as (a & b & S & W & _).
    exists (resource_memory active b),(proj1_sig a),i,(eval_expr s v).
    split; [exact (proj1 (spatial_comm _ _ _ S)) |exact W].
  - destruct Hpre as (a & b & S & C & _).
    destruct (writer_points_to_shape _ _ _ _ _ C) as (l & j & E & J & X & Y & F & M).
    cbn in E; inversion E; subst l.
    exists (resource_memory active b),(proj1_sig a),j,(eval_expr s v).
    split; [exact (proj1 (spatial_comm _ _ _ S)) |].
    split; [exact J |right]. exact (conj X (conj Y (conj F M))).
  - destruct Hpre as (a & b & S & _ & B).
    destruct (IHdisjoint_load_input s b B) as (f & g & j & v & T & W).
    destruct (proj1 (memory_spatial_associative _ _ _ _)
      (ex_intro _ _ (conj T (proj1 S)))) as (f' & _ & U).
    exists f',g,j,v. auto.
  - apply (IHdisjoint_load_input s r),H0,Hpre.
  - destruct Hpre as [x A]. exact (H0 x s r A).
  - exact (IHdisjoint_load_input (f s) r Hpre).
Qed.

Definition old_cell := writer_points_to (EVal 1%Z) (EVal 7%Z).
Definition new_write := A.LeadsTo (EVal 1%Z) (EVal (Z.pos i)) (EVal 9%Z).
Definition history := A.Temporal old_cell new_write.

Theorem forwarding_uses_overlap (Hi : active i) :
  owned_derivation active A.Emp history
    (C.Prim (C.Common (S.Load 0 (EVal 1%Z))) (EVal (Z.pos i)))
    (A.And history (A.Pure (BEq (EVar 0) (EVal 9%Z)))) /\
  ~ disjoint_load_input (fun s => denote active s history).
Proof.
  split.
  - apply owned_derive_load_after_history_overlap; cbn; tauto.
  - intro H. pose (s := fun _ : ident => 0%Z).
    pose (a := assertion_revalue_cell active (exchange_bar active i Hi)
      1%positive 7%Z i (or_intror eq_refl)).
    pose (r := owned_enqueue_resource active a i 1%positive 9%Z Hi).
    assert (A : persistent_models active s a old_cell).
    { eapply writer_points_to_from_shape with (loc := 1%positive) (owner := i);
        [reflexivity |exact Hi |intros; reflexivity |intros; reflexivity
        |intros k K; contradiction |right; reflexivity]. }
    assert (B : persistent_models active s r history).
    { apply owned_enqueue_temporal_post; [exact A |intros j N [v V]; contradiction]. }
    destruct (disjoint_load_isolates _ H s r B) as (f & g & j & v & [[D _] [Heap [Buf _]]] & W).
    assert (Outside : ~ memory_domain f 1%positive).
    { intro F. apply (D _ F). exact (AssertionAlgebra.assertion_write_domain _ _ _ _ _ W). }
    assert (X : shared_heap (resource_memory active r) 1%positive = Some 7%Z)
      by apply heap_update_same.
    assert (Y : In (1%positive,9%Z) (buffers (resource_memory active r) i)).
    { change (In (1%positive,9%Z) (buffer_update empty_buffers i [(1%positive,9%Z)] i)).
      rewrite buffer_update_same. now left. }
    destruct W as [_ [[Empty _] |[_ [Empty _]]]].
    + apply Outside. left. exists 7%Z. rewrite Heap in X. unfold heap_override in X.
      rewrite Empty in X. exact X.
    + apply (interleaves_in _ _ _ _ (Buf i)) in Y. destruct Y as [Y|Y].
      * apply Outside. right. exists i,9%Z. exact Y.
      * rewrite Empty in Y. contradiction.
Qed.
End Forwarding.
