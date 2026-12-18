From Stdlib Require Import List Bool ZArith.
From WMLR Require Import Expressions Machine BufferRelations Separation GeneralizedFlushing
  Assertions AssertionSemantics ConcreteAssertions PersistentAssertions PersistentRules
  SpatialExchange TemporalSafety InvariantFragment AssertionAlgebra AssertionLockAlgebra AssertionCellAlgebra
  AssertionDerivation AssertionLogicalRules CommonLaws CommonAlgebra.
Import ListNotations.

Section Addresses.
Variable active : processor_domain.

Definition domain_exact (P : pred active) :=
  forall a b, P a -> P b -> forall x,
    memory_domain (resource_memory active a) x <-> memory_domain (resource_memory active b) x.

Theorem exact_abbreviation P Q :
  domain_exact P -> domain_exact Q ->
  forall r, (apart active P Q r /\ serial active P Q r) <-> together active P Q r.
Proof.
  intros EP EQ r. split; [|apply common_inclusions].
  intros [(a & b & S & Pa & Qb) (u & v & T & Pu & Qv)].
  exists u,v. split; [|auto]. apply common_characterization. split; [exact T |].
  intros x X Y. apply (proj1 (proj1 (proj1 S)) x).
  - apply (EP u a Pu Pa x),X.
  - apply (EQ v b Qv Qb x),Y.
Qed.

Lemma lock_empty_domain s r i : persistent_models active s r (A.Lock i) ->
  forall x, ~ memory_domain (resource_memory active r) x.
Proof.
  intros L x. destruct (assertion_lock_shape _ _ _ _ L) as [H B].
  intros [[v V]|[j [v V]]]; [rewrite H in V; discriminate |rewrite B in V; contradiction].
Qed.

Lemma separate_parts s r k p q : persistent_models active s r (separate k p q) ->
  exists a b, persistent_models active s a p /\ persistent_models active s b q /\
    forall x, memory_domain (resource_memory active r) x <->
              memory_domain (resource_memory active a) x \/ memory_domain (resource_memory active b) x.
Proof.
  destruct k; intros (a & b & H & P & Q); exists a,b; split; try exact P; split; try exact Q.
  - exact (spatial_merge_domain _ _ _ (proj2 (proj1 H))).
  - exact (temporal_memory_domain _ _ _ _ H).
  - exact (temporal_memory_domain _ _ _ _ (proj2 H)).
Qed.

Lemma write_address s r e i v : persistent_models active s r (A.LeadsTo e i v) ->
  forall x, memory_domain (resource_memory active r) x -> eval_expr s e = Z.pos x.
Proof.
  intros A x D.
  change (write_atom active (eval_expr s e) (eval_expr s i) (eval_expr s v) (proj1_sig r)) in A.
  destruct (eval_expr s e) as [|l|]; try contradiction.
  destruct (eval_expr s i) as [|j|]; try contradiction.
  destruct A as [_ [[H [F _]] |[H [F _]]]];
    destruct D as [[w W]|[k [w W]]]; unfold resource_memory in W.
  - rewrite H in W. discriminate.
  - rewrite F in W. unfold buffer_update in W. destruct (Pos.eq_dec k j); [|contradiction].
    destruct W as [E|E]; [inversion E; reflexivity |contradiction].
  - rewrite H in W. unfold heap_update, empty_heap in W. destruct (Pos.eq_dec x l); congruence.
  - rewrite F in W. contradiction.
Qed.

Lemma addresses_sound p xs : addresses p xs ->
  forall s r, persistent_models active s r p ->
  forall x, memory_domain (resource_memory active r) x ->
    exists e, In e xs /\ eval_expr s e = Z.pos x.
Proof.
  induction 1; intros s r P x D.
  - exfalso; exact (assertion_empty_domain _ P x D).
  - exfalso; exact (assertion_empty_domain _ (proj1 P) x D).
  - exfalso; exact (lock_empty_domain _ _ _ P x D).
  - exists e; split; [now left |exact (write_address _ _ _ _ _ P x D)].
  - apply (alternative_points_to_writer active e v s r) in P.
    exists e; split; [now left |].
    destruct (writer_points_to_shape _ _ _ _ _ P) as (l & i & E & _).
    rewrite (assertion_cell_domain _ _ _ _ _ _ P E x D); exact E.
  - exists e; split; [now left |].
    destruct (writer_points_to_shape _ _ _ _ _ P) as (l & i & E & _).
    rewrite (assertion_cell_domain _ _ _ _ _ _ P E x D); exact E.
  - destruct (separate_parts _ _ _ _ _ P) as (a & b & A & B & M).
    apply M in D; destruct D as [X|Y].
    + destruct (IHaddresses1 s a A x X) as (e & I & E). exists e; split; [apply in_or_app; auto |exact E].
    + destruct (IHaddresses2 s b B x Y) as (e & I & E). exists e; split; [apply in_or_app; auto |exact E].
  - exact (IHaddresses s r (proj1 P) x D).
  - exact (IHaddresses s r (proj2 P) x D).
  - destruct P as [A|B].
    + destruct (IHaddresses1 s r A x D) as (e & I & E). exists e; split; [apply in_or_app; auto |exact E].
    + destruct (IHaddresses2 s r B x D) as (e & I & E). exists e; split; [apply in_or_app; auto |exact E].
Qed.

Theorem address_introduction p q bs : address_guard p q bs ->
  persistent_entails active (guarded bs (A.Temporal p q)) (A.Strong p q).
Proof.
  intros G s r H.
  assert (K : (forall b, In b bs -> eval_bexpr s b = true) /\
      persistent_models active s r (A.Temporal p q)).
  { destruct bs; [split; [intros b I; contradiction |exact H] |].
    split; [apply (proj1 (assertion_pure_assumptions active _ s r)),(proj1 H) |exact (proj2 H)]. }
  destruct K as [N (a & b & T & P & Q)]. exists a,b; split; [|auto].
  apply common_characterization. split; [exact T |]. intros x A B.
  destruct G as [p q X|p q Y|p q xs ys X Y].
  - destruct (addresses_sound _ _ X _ _ P _ A) as (e & I & _); contradiction.
  - destruct (addresses_sound _ _ Y _ _ Q _ B) as (e & I & _); contradiction.
  - destruct (addresses_sound _ _ X _ _ P _ A) as (e & I & E).
    destruct (addresses_sound _ _ Y _ _ Q _ B) as (f & J & F).
    specialize (N (BNot (BEq e f)) ltac:(apply in_flat_map; exists e; split; [exact I |apply in_map_iff; exists f; auto])).
    cbn [eval_bexpr] in N; rewrite E,F,Z.eqb_refl in N; discriminate.
Qed.

Inductive exact_fragment : A.assertion -> Prop :=
| ExactEmp : exact_fragment A.Emp
| ExactBarrier i : exact_fragment (A.Barrier i)
| ExactLock i : exact_fragment (A.Lock i)
| ExactWrite e i v : exact_fragment (A.LeadsTo e i v)
| ExactPointsTo e v : exact_fragment (A.points_to e v)
| ExactCell e v : exact_fragment (writer_points_to e v)
| ExactSeparate k p q : exact_fragment p -> exact_fragment q -> exact_fragment (separate k p q)
| ExactGuard p b : exact_fragment p -> exact_fragment (A.And p (A.Pure b)).

Lemma exact_fragment_fixed p : exact_fragment p -> fixed_addresses active p.
Proof.
  induction 1; try apply fixed_lock; try apply fixed_cell; try apply fixed_write.
  - intros s a b A _ x D. exfalso; exact (assertion_empty_domain _ A x D).
  - intros s a b A _ x D. exfalso; exact (assertion_empty_domain _ (proj1 A) x D).
  - intros s a b A B x D. exact (fixed_cell active e v s a b
      (alternative_points_to_writer _ _ _ _ _ A) (alternative_points_to_writer _ _ _ _ _ B) x D).
  - intros s a b A B x D.
    destruct (separate_parts _ _ _ _ _ A) as (u & v & U & V & M).
    destruct (separate_parts _ _ _ _ _ B) as (w & z & W & Z & N).
    apply N; apply M in D; destruct D as [X|Y].
    + left. exact (IHexact_fragment1 s u w U W x X).
    + right. exact (IHexact_fragment2 s v z V Z x Y).
  - intros s a c [A _] [C _]; exact (IHexact_fragment s a c A C).
Qed.

Theorem exact_fragment_sound p : exact_fragment p -> forall s, domain_exact (denote active s p).
Proof.
  intros H s a b A B x; split; [exact (exact_fragment_fixed _ H s a b A B x)
    |exact (exact_fragment_fixed _ H s b a B A x)].
Qed.

Corollary exact_fragment_introduction p q : exact_fragment p -> exact_fragment q ->
  persistent_entails active (A.And (A.Spatial p q) (A.Temporal p q)) (A.Strong p q).
Proof.
  intros P Q s r. exact (proj1 (exact_abbreviation _ _ (exact_fragment_sound _ P s)
    (exact_fragment_sound _ Q s) r)).
Qed.
End Addresses.
