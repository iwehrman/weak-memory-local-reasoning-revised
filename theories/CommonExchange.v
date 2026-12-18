From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Machine BufferRelations Separation RepairedSeparation
  GeneralizedFlushing Assertions AssertionSemantics ConcreteAssertions PersistentAssertions PersistentRules TemporalSafety
  OwnedCommonSplit CommonLaws CommonAlgebra AssertionAlgebra AssertionUnits AssertionExchange.
Import ListNotations.

Section Exchange.
Variable active : processor_domain.
Local Notation "p '⋄' q" := (together active p q) (at level 40).
Local Notation "p '⊗' q" := (apart active p q) (at level 40).
Local Notation "p '▷' q" := (serial active p q) (at level 40).

(** T7 and T8 with a common outer split need no premise at all.
    For the spatial cases use the empty column entry of T9. *)
Theorem common_over_spatial s p q t r :
  let P := denote active s p in let Q := denote active s q in let R := denote active s t in
  ((P ⋄ (Q ⊗ R)) r -> ((P ⋄ Q) ⊗ R) r) /\
  (((P ⊗ Q) ⋄ R) r -> (P ⊗ (Q ⋄ R)) r).
Proof.
  intros P Q R. pose (E := denote active s A.Emp).
  split.
  - intros (a & bc & T & A & U).
    assert (V : ((P ⊗ E) ⋄ (Q ⊗ R)) r).
    { exists a,bc. split; [exact T |split; [|exact U]].
      apply (proj2 (assertion_unit_spatial_right active p s a)),A. }
    destruct (together_exchange _ _ _ _ _ _ V) as (ab & c & W & B & C).
    exists ab,c. split; [exact W |split; [exact B |apply (proj1 (common_unit_left active s t c)),C]].
  - intros (ab & c & T & U & C).
    assert (V : ((P ⊗ Q) ⋄ (E ⊗ R)) r).
    { exists ab,c. split; [exact T |split; [exact U |]].
      apply (proj2 (assertion_unit_spatial_left active t s c)),C. }
    destruct (together_exchange _ _ _ _ _ _ V) as (a & bc & W & A & B).
    exists a,bc. split; [exact W |split; [apply (proj1 (common_unit_right active s p a)),A |exact B]].
Qed.

(** For temporal exchange the outer disjointness restricts to either
    subpart. No units or closure requirements on the predicates. *)
Theorem common_over_temporal P Q R r :
  ((P ⋄ (Q ▷ R)) r -> ((P ⋄ Q) ▷ R) r) /\
  (((P ▷ Q) ⋄ R) r -> (P ▷ (Q ⋄ R)) r).
Proof.
  split.
  - intros (a & bc & [S T] & A & b & c & U & B & C).
    destruct (proj1 (repaired_temporal_resource_associative active a b c r)
      (ex_intro _ bc (conj U T))) as (ab & V & W).
    exists ab,c. split; [exact W |split; [|exact C]].
    exists a,b. split; [split; [|exact V] |auto].
    apply (common_temporal_spatial active); [|exact V].
    intros x X Y. apply (proj1 (proj1 (proj1 S)) x X), (temporal_memory_domain _ _ _ _ U). now left.
  - intros (ab & c & [S T] & (a & b & U & A & B) & C).
    destruct (proj2 (repaired_temporal_resource_associative active a b c r)
      (ex_intro _ ab (conj U T))) as (bc & V & W).
    exists a,bc. split; [exact W |split; [exact A |]].
    exists b,c. split; [split; [|exact V] |auto].
    apply (common_temporal_spatial active); [|exact V].
    intros x X Y. apply (proj1 (proj1 (proj1 S)) x); [|exact Y].
    apply (temporal_memory_domain _ _ _ _ U). now right.
Qed.

(** Reverse pairs, uniform reading. Even uniformity restricted to the
    existing assertion language forces the empty processor domain. *)
Definition uniformly_into_common (op : pred active -> pred active -> pred active) :=
  forall p q s r, op (denote active s p) (denote active s q) r ->
    (denote active s p ⋄ denote active s q) r.

Lemma uniform_spatial_empty : uniformly_into_common (apart active) -> forall i, ~ active i.
Proof.
  intros H. apply assertion_uniform_spatial_temporal_empty.
  intros p q s r A. exact (proj2 (common_inclusions _ _ _ _ (H p q s r A))).
Qed.

Lemma uniform_temporal_empty : uniformly_into_common (serial active) -> forall i, ~ active i.
Proof.
  intros H. apply assertion_uniform_temporal_spatial_empty.
  intros p q s r A. exact (proj1 (common_inclusions _ _ _ _ (H p q s r A))).
Qed.

Lemma inactive_empty (H : forall i, ~ active i) (r : resource active) : empty_atom (proj1_sig r).
Proof.
  destruct (assertion_empty_domain_resource active H r) as [[X [Y Z]] _].
  split; [exact X |split; [exact Y |intros i I; apply Z in I; exact I]].
Qed.

Definition reverse_exchange (op : pred active -> pred active -> pred active) :=
  forall P Q R r,
    (op P (Q ⋄ R) r -> (op P Q ⋄ R) r) /\
    (op (P ⋄ Q) R r -> (P ⋄ op Q R) r).

Lemma reverse_from_inclusion (op : pred active -> pred active -> pred active) :
  (forall P Q r, op P Q r -> (P ⋄ Q) r) ->
  (forall P Q r, (P ⋄ Q) r -> op P Q r) -> reverse_exchange op.
Proof.
  intros L M P Q R r. split; intro H; apply L in H.
  - apply (proj2 (together_assoc _ _ _ _ _)) in H.
    eapply common_mono; [apply M | |exact H]. auto.
  - apply (proj1 (together_assoc _ _ _ _ _)) in H.
    eapply common_mono; [|apply M |exact H]. auto.
Qed.

Theorem uniform_spatial_common :
  uniformly_into_common (apart active) -> reverse_exchange (apart active).
Proof.
  intro H. apply reverse_from_inclusion; [|intros P Q r C; exact (proj1 (common_inclusions _ _ _ _ C))].
  intros P Q r (a & b & S & A & B). exists a,b. split; [split; [exact S |] |auto].
  apply assertion_spatial_empty_buffers_temporal; [exact S | |];
    apply (proj1 (proj2 (inactive_empty (uniform_spatial_empty H) _))).
Qed.

Theorem uniform_temporal_common :
  uniformly_into_common (serial active) -> reverse_exchange (serial active).
Proof.
  intro H. apply reverse_from_inclusion; [|intros P Q r C; exact (proj2 (common_inclusions _ _ _ _ C))].
  intros P Q r (a & b & T & A & B). exists a,b. split; [split; [|exact T] |auto].
  exact (assertion_temporal_empty_right_spatial active _ _ _ (inactive_empty (uniform_temporal_empty H) b) T).
Qed.
End Exchange.

Section Literal.
Variable active : processor_domain.
Local Notation "p '⋄' q" := (together active p q) (at level 40).

(** One instance satisfies the literal premise at EVERY stack and
    resource, but falsifies both conclusions at the indicated state. *)
Definition literal_failure (op : pred active -> pred active -> pred active) p t s r :=
  let D := denote active s in
  (forall u a, op (denote active u p) (denote active u A.Emp) a ->
    (denote active u p ⋄ denote active u A.Emp) a) /\
  op (D p) (D A.Emp ⋄ D t) r /\
  ~ (op (D p) (D A.Emp) ⋄ D t) r /\
  op (D p ⋄ D A.Emp) (D t) r /\
  ~ (D p ⋄ op (D A.Emp) (D t)) r.

Lemma emp_middle (op : pred active -> pred active -> pred active) p t s r :
  (forall u f a, op (denote active u f) (denote active u A.Emp) a <-> denote active u f a) ->
  (forall u f a, op (denote active u A.Emp) (denote active u f) a <-> denote active u f a) ->
  (forall (P P' Q Q' : pred active), (forall a, P a -> P' a) -> (forall b, Q b -> Q' b) ->
    forall x, op P Q x -> op P' Q' x) ->
  op (denote active s p) (denote active s t) r ->
  ~ (denote active s p ⋄ denote active s t) r ->
  literal_failure op p t s r.
Proof.
  intros R L M H N. unfold literal_failure. cbn zeta.
  split; [intros u a U; apply common_unit_right, R, U |].
  split; [eapply M; [| |exact H]; [auto |intro b; apply common_unit_left] |].
  split; [intro W; apply N; eapply common_mono; [| |exact W]; [intro a; apply R |auto] |].
  split; [eapply M; [| |exact H]; [intro a; apply common_unit_right |auto] |].
  intro W; apply N; eapply common_mono; [| |exact W]; [auto |intro b; apply L].
Qed.

Theorem literal_spatial_common i (Hi : active i) s :
  literal_failure (apart active) (A.Pure BTrue) (A.Barrier (EVal (Z.pos i))) s
    (exchange_pending active i Hi).
Proof.
  apply emp_middle.
  - intros; apply assertion_unit_spatial_right.
  - intros; apply assertion_unit_spatial_left.
  - intros P P' Q Q' L R x (a & b & S & A & B). exists a,b; auto.
  - apply exchange_pending_spatial_bar.
  - intro H. apply (exchange_pending_not_temporal_bar active i Hi s).
    exact (proj2 (common_inclusions _ _ _ _ H)).
Qed.

Theorem literal_temporal_common i (Hi : active i) s :
  literal_failure (serial active) (A.Pure BTrue)
    (A.LeadsTo (EVal 1%Z) (EVal (Z.pos i)) (EVal 0%Z)) s (exchange_mixed active i Hi).
Proof.
  apply emp_middle.
  - intros; apply assertion_unit_temporal_right.
  - intros; apply assertion_unit_temporal_left.
  - intros P P' Q Q' L R x (a & b & T & A & B). exists a,b; auto.
  - apply exchange_mixed_temporal_write.
  - intro H. apply (exchange_mixed_not_spatial_write active i Hi s).
    exact (proj1 (common_inclusions _ _ _ _ H)).
Qed.
End Literal.
