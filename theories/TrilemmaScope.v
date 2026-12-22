From Stdlib Require Import Bool.

(** The trilemma needs a history that the transfer makes false. In this small
    logic unrestricted temporal framing, consequence, the right unit, a
    transfer to emp and overlapping history coexist, because overlap is
    confined to a cell that is never given away. *)

(* z is transferable. Private x keeps the later of two values. *)
Definition state := (bool * option bool)%type.
Definition pred := state -> Prop.
Definition later (x y : option bool) := match y with Some _ => y | None => x end.
Definition seq (P Q : pred) : pred := fun s =>
  exists a b x y, P (a,x) /\ Q (b,y) /\ (a = true -> b = false) /\
    s = (orb a b, later x y).
Definition emp : pred := fun s => s = (false,None).
Definition z : pred := fun s => s = (true,None).
Definition run (s t : state) := fst s = true /\ t = (false,snd s).
Definition triple (P Q : pred) := forall s, P s -> fst s = true /\ Q (false,snd s).
Lemma frame R P Q : triple P Q -> triple (seq R P) (seq R Q).
Proof.
  intros H s (a & b & x & y & A & B & D & ->).
  destruct (H _ B) as [E F]. cbn in E,F. subst b.
  destruct a; [discriminate (D eq_refl)|].
  split; [reflexivity|]. exists false,false,x,y. auto.
Qed.

Lemma unit_right R s : seq R emp s -> R s.
Proof.
  intros (a & b & x & y & A & B & D & ->). unfold emp in B.
  injection B as -> ->. destruct a; exact A.
Qed.

Lemma consequence (P P' Q Q' : pred) : (forall s, P s -> P' s) ->
  triple P' Q' -> (forall s, Q' s -> Q s) -> triple P Q.
Proof. intros L H R s A. destruct (H _ (L _ A)); auto. Qed.

Lemma adequate P Q s t : triple P Q -> P s -> run s t -> Q t.
Proof. intros H A [_ ->]. exact (proj2 (H _ A)). Qed.

Example overlap_and_transfer_coexist : triple z emp /\ run (true,None) (false,None) /\
  seq (fun s => s = (false,Some false)) (fun s => s = (false,Some true)) (false,Some true).
Proof.
  split; [intros s ->; split; reflexivity|].
  split; [split;reflexivity|]. exists false,false,(Some false),(Some true). auto.
Qed.
