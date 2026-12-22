From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine Separation Assertions AssertionSemantics
  PersistentAssertions Specifications OwnedSafety AssertionDerivation AssertionLogicalRules
  CommonAddresses TemporalFrameApart OwnedCalculus.
Import ListNotations.

(** The certificates that introduce a strong temporal conjunction also
    discharge the side condition of [frame-tm]. *)
Theorem address_guard_apart active R J bs : address_guard R J bs ->
  address_apart active (guarded bs R) J.
Proof.
  intros G s a b HR HJ x A B.
  assert (K : (forall c, In c bs -> eval_bexpr s c = true) /\ persistent_models active s a R).
  { destruct bs; [split; [intros c I; contradiction |exact HR] |].
    split; [apply (proj1 (assertion_pure_assumptions active _ s a)),(proj1 HR) |exact (proj2 HR)]. }
  destruct K as [N P].
  destruct G as [p q X|p q Y|p q xs ys X Y].
  - destruct (addresses_sound _ _ _ X _ _ P _ A) as (e & I & _); contradiction.
  - destruct (addresses_sound _ _ _ Y _ _ HJ _ B) as (e & I & _); contradiction.
  - destruct (addresses_sound _ _ _ X _ _ P _ A) as (e & I & E).
    destruct (addresses_sound _ _ _ Y _ _ HJ _ B) as (f & K & F).
    specialize (N (BNot (BEq e f)) ltac:(apply in_flat_map; exists e; split; [exact I |apply in_map_iff; exists f; auto])).
    cbn [eval_bexpr] in N; rewrite E,F,Z.eqb_refl in N; discriminate.
Qed.

(** With distinct constant addresses the inequalities hold outright, and the
    frame needs no guard. *)
Corollary address_guard_apart_valid active R J bs : address_guard R J bs ->
  (forall s b, In b bs -> eval_bexpr s b = true) -> address_apart active R J.
Proof.
  intros G V s a b HR HJ. apply (address_guard_apart active R J bs G s a b); [|exact HJ].
  destruct bs; [exact HR |]. split; [|exact HR].
  apply (proj2 (assertion_pure_assumptions active _ s a)). exact (V s).
Qed.

(** Older private history is carried across any command, a whole critical
    section included, when it is guarded apart from the invariant. *)
Theorem owned_derive_history_across active J P c Q R bs : address_guard R J bs ->
  frame_variable_condition c (guarded bs R) -> owned_derivation active J P c Q ->
  owned_derivation active J (A.Temporal (guarded bs R) P) c (A.Temporal (guarded bs R) Q).
Proof.
  intros G V D. apply OwnedFrameTM; [right; apply address_guard_apart,G |exact D |exact V].
Qed.
