From WMLR Require Import Languages.
Module C := Concurrent.

(** Inspect the whole syntax, including unreachable branches and loop
    bodies. This guard concerns temporal framing, not reachability. *)
Fixpoint unlock_free (command : C.command) : Prop :=
  match command with
  | C.Prim C.Unlock _ => False
  | C.Prim _ _ => True
  | C.Seq first second | C.Choice first second | C.Parallel first second =>
      unlock_free first /\ unlock_free second
  | C.Loop body => unlock_free body
  end.
