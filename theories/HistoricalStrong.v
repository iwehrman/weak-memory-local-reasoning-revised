From WMLR Require Import Assertions AssertionSemantics.

(** The two-witness formula is retained only to state comparisons and
    counterexamples to the dissertation's assertion abbreviation. *)
Definition historical_strong (p q : A.assertion) := A.And (A.Spatial p q) (A.Temporal p q).
