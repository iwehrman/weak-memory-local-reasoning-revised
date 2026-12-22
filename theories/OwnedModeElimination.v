From Stdlib Require Import List.
From WMLR Require Import Languages Assertions AssertionSemantics Specifications
  InvariantFragment OwnedSafety CommandGuards OwnedCalculus.
Module C := Concurrent.

Theorem owned_derive_temporal_frame_unlock_free active invariant pre command post frame :
  owned_derivation active invariant pre command post ->
  unlock_free command -> frame_variable_condition command frame ->
  owned_derivation active invariant (A.Temporal frame pre) command (A.Temporal frame post).
Proof.
  intros HD Hfree Hvariables; apply OwnedFrameTM; [left |..]; assumption.
Qed.

Corollary owned_temporal_frame_unlock_free_valid active invariant pre command post frame :
  invariant_fragment invariant -> two_active_processors active ->
  owned_derivation active invariant pre command post ->
  unlock_free command -> frame_variable_condition command frame ->
  owned_valid active invariant (A.Temporal frame pre) command (A.Temporal frame post).
Proof.
  intros HJ Htwo HD Hfree HV; apply owned_calculus_sound; [exact HJ |exact Htwo |].
  apply owned_derive_temporal_frame_unlock_free; assumption.
Qed.
