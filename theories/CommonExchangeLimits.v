From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Machine BufferRelations Separation StableCompatibility
  RepairedSeparation Assertions AssertionSemantics ConcreteAssertions PersistentAssertions
  PersistentRules TemporalSafety TemporalFence RegionalResources AssertionUnits AssertionExchange CommonLaws CommonAlgebra.

Section Limits.
Variable active : processor_domain.
Variable i : processor.
Variable Hi : active i.
Variable s : stack.
Local Notation "'D' p" := (denote active s p) (at level 10).
Local Notation "p '⋄' q" := (together active p q) (at level 40).
Local Notation "p '⊛' q" := (apart active p q) (at level 40).
Local Notation "p '▷' q" := (serial active p q) (at level 40).
Local Abbreviation B := (A.Barrier (EVal (Z.pos i))).
Local Abbreviation T := (A.Pure BTrue).
Local Abbreviation w := (exchange_pending active i Hi).

Lemma pending_bar_first : (D B ⋄ D T) w.
Proof.
  exists (exchange_bar active i Hi),w.
  assert (S : spatial (proj1_sig (exchange_bar active i Hi)) (proj1_sig w) (proj1_sig w)).
  { apply spatial_comm. split; [exact (proj1 (spatial_empty_right (proj1_sig w))) |].
    intro j; cbn; unfold no_blocked; tauto. }
  split; [split; [exact S |] |split; [apply marked_emp_barrier,bare_resource_models |reflexivity]].
  destruct S as [[C [H [_ K]]] M].
  split; [apply spatial_compatible_stable,C |]. split.
  - split; [apply spatial_compatible_temporal,C |]. split; [exact H |]. split; [|exact K].
    intro j; reflexivity.
  - split; [intros; reflexivity |exact M].
Qed.

(** P = S = emp, Q = bar, R = true. *)
Theorem common_over_serial_refuted :
  ((D A.Emp ▷ D B) ⋄ (D T ▷ D A.Emp)) w /\
  ~ ((D A.Emp ⋄ D T) ▷ (D B ⋄ D A.Emp)) w.
Proof.
  split.
  - eapply common_mono; [| |exact pending_bar_first].
    + intro a; exact (proj2 (assertion_unit_temporal_left active B s a)).
    + intro a; exact (proj2 (assertion_unit_temporal_right active T s a)).
  - intros (a & b & H & L & R). apply (exchange_pending_not_temporal_bar active i Hi s).
    exists a,b; split; [exact H |]. split; [apply (proj1 (common_unit_left _ _ _ _)),L
      |apply (proj1 (common_unit_right _ _ _ _)),R].
Qed.

(** P = S = emp, Q = true, R = bar. *)
Theorem converse_common_exchange_refuted :
  ((D A.Emp ⋄ D B) ⊛ (D T ⋄ D A.Emp)) w /\
  ~ ((D A.Emp ⊛ D T) ⋄ (D B ⊛ D A.Emp)) w.
Proof.
  split.
  - destruct pending_bar_first as (a & b & [H _] & L & R).
    exists a,b; split; [exact H |]. split; [apply (proj2 (common_unit_left _ _ _ _)),L
      |apply (proj2 (common_unit_right _ _ _ _)),R].
  - intros (a & b & [_ H] & L & R). apply (exchange_pending_not_temporal_bar active i Hi s).
    exists a,b; split; [exact H |]. split; [apply (proj1 (assertion_unit_spatial_left _ _ _ _)),L
      |apply (proj1 (assertion_unit_spatial_right _ _ _ _)),R].
Qed.

(** A bare pure formula makes no footprint promise. Even a trivially true
    one cannot be assigned the empty set by an address analysis. *)
Theorem bare_pure_introduction_refuted :
  let W := A.LeadsTo (EVal 1%Z) (EVal (Z.pos i)) (EVal 0%Z) in
  let m := exchange_mixed active i Hi in
  (D T ▷ D W) m /\ ~ (D T ⋄ D W) m.
Proof.
  intros W m. split; [apply exchange_mixed_temporal_write |].
  intro H; apply (exchange_mixed_not_spatial_write active i Hi s).
  exact (proj1 (common_inclusions _ _ _ _ H)).
Qed.
End Limits.

(** A complete table. These are the audit's three labels, interpreted
    here with the common split for StrongKind. *)
From WMLR Require Import AssertionAlgebra.
Section Table.
Variable active : processor_domain.
Variable s : stack.
Local Notation "'D' p" := (denote active s p) (at level 10).
Definition product_of k :=
  match k with
  | SpatialKind => apart active
  | TemporalKind => serial active
  | StrongKind => together active
  end.

Definition full_exchange outer inner :=
  forall p q r t x,
  product_of outer (product_of inner (D p) (D q)) (product_of inner (D r) (D t)) x ->
  product_of inner (product_of outer (D p) (D r)) (product_of outer (D q) (D t)) x.

Lemma product_units k p a :
  (product_of k (D A.Emp) (D p) a <-> D p a) /\
  (product_of k (D p) (D A.Emp) a <-> D p a).
Proof.
  destruct k; split; [apply assertion_unit_spatial_left |apply assertion_unit_spatial_right
    |apply assertion_unit_temporal_left |apply assertion_unit_temporal_right
    |apply common_unit_left |apply common_unit_right].
Qed.

Lemma product_mono k (P Q P' Q' : pred active) :
  (forall a, P a -> P' a) -> (forall b, Q b -> Q' b) ->
  forall x, product_of k P Q x -> product_of k P' Q' x.
Proof.
  destruct k; intros L R x (a & b & H & A & B); exists a,b; auto.
Qed.

Lemma full_exchange_swap outer inner :
  full_exchange outer inner -> forall p q x,
    product_of outer (D p) (D q) x -> product_of inner (D q) (D p) x.
Proof.
  intros F p q x H.
  eapply product_mono; [| |apply (F A.Emp p q A.Emp x)].
  - intro a; exact (proj1 (proj1 (product_units outer q a))).
  - intro a; exact (proj1 (proj2 (product_units outer p a))).
  - eapply product_mono; [| |exact H].
    + intro a; exact (proj2 (proj1 (product_units inner p a))).
    + intro a; exact (proj2 (proj2 (product_units inner q a))).
Qed.

Lemma spatial_self_exchange : full_exchange SpatialKind SpatialKind.
Proof.
  intros p q r t x H.
  apply (proj2 (assertion_spatial_associative active p r (A.Spatial q t) s x)).
  destruct (proj1 (assertion_spatial_associative active p q (A.Spatial r t) s x) H)
    as (a & b & S & P & B).
  exists a,b; split; [exact S |]. split; [exact P |].
  apply (proj1 (assertion_spatial_associative active r q t s b)).
  destruct (proj2 (assertion_spatial_associative active q r t s b) B)
    as (c & d & U & (e & f & V & Q & R) & T).
  exists c,d; split; [exact U |]. split; [|exact T].
  exists f,e; split; [apply spatial_comm,V |auto].
Qed.

Theorem full_exchange_table i (Hi : active i) outer inner :
  full_exchange outer inner <->
  (outer = StrongKind \/ outer = SpatialKind) /\ inner = SpatialKind.
Proof.
  split.
  - intros F. pose proof (full_exchange_swap _ _ F) as Swap.
    pose proof (pending_bar_first active i Hi s) as H.
    pose proof (proj1 (common_inclusions _ _ _ _ H)) as S.
    pose proof (proj2 (common_inclusions _ _ _ _ H)) as T.
    pose proof (exchange_mixed_temporal_write active i Hi s) as M.
    destruct outer,inner; try solve [auto].
    all: exfalso.
    all: try solve [apply (exchange_pending_not_temporal_bar active i Hi s);
      first [exact (Swap _ _ _ S) |exact (Swap _ _ _ H) |exact (Swap _ _ _ T)
      |exact (proj2 (common_inclusions _ _ _ _ (Swap _ _ _ S)))
      |exact (proj2 (common_inclusions _ _ _ _ (Swap _ _ _ H)))]].
    all: apply (exchange_mixed_not_spatial_write active i Hi s);
      destruct (Swap (A.Pure BTrue) (A.LeadsTo (EVal 1%Z) (EVal (Z.pos i)) (EVal 0%Z)) _ M)
        as (a & b & U & A & B); exists b,a; split; [apply spatial_comm; first [exact U |exact (proj1 U)] |auto].
  - intros [[-> | ->] ->]; [intros p q r t x; apply together_exchange |apply spatial_self_exchange].
Qed.
End Table.
