From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Machine BufferRelations Separation StableCompatibility RepairedSeparation
  Assertions AssertionSemantics ConcreteAssertions PersistentAssertions TemporalSafety InvariantFragment
  OwnedSafety ExecutionExamples.
Import ListNotations.
Local Open Scope Z_scope.

(** The order that strong temporal conjunction records between two cells is
    visible in the heap; spatial conjunction loses it. *)

(** Cell l held 0 and processor 1 has since written 1, perhaps still buffered. *)
Definition hist (l : location) := A.Temporal (writer_points_to (EVal (Z.pos l)) (EVal 0))
  (A.LeadsTo (EVal (Z.pos l)) (EVal 1) (EVal 1)).

Lemma hist_shape active s (r : resource active) l : persistent_models active s r (hist l) ->
  (forall x, x <> l -> shared_heap (resource_memory active r) x = None) /\
  ((shared_heap (resource_memory active r) l = Some 0 /\
    buffers (resource_memory active r) 1%positive <> []) \/
   (shared_heap (resource_memory active r) l = Some 1 /\ complete (proj1_sig r) 1%positive)).
Proof.
  intros (c & w & [_ [[_ [Hh [Hb _]]] [_ Hm]]] & Hc & Hw).
  destruct (writer_points_to_shape _ _ _ _ _ Hc) as (k & o & E & _ & Ch & Cb & _).
  cbn in E; injection E as <-.
  change (write_atom active (Z.pos l) 1 1 (proj1_sig w)) in Hw.
  destruct Hw as [_ [(Wh & Wb & _) |(Wh & Wb & _ & Wm)]]; unfold resource_memory in *.
  - split; [|left; split].
    + intros x N. rewrite Hh. unfold heap_override. rewrite Wh, Ch.
      unfold heap_update. destruct (Pos.eq_dec x l); [contradiction |reflexivity].
    + rewrite Hh. unfold heap_override. rewrite Wh, Ch. unfold heap_update.
      destruct (Pos.eq_dec l l); [reflexivity |contradiction].
    + rewrite Hb, Cb, Wb. unfold buffer_update. cbn. discriminate.
  - split; [|right; split].
    + intros x N. rewrite Hh. unfold heap_override. rewrite Wh, Ch.
      unfold heap_update. destruct (Pos.eq_dec x l); [contradiction |reflexivity].
    + rewrite Hh. unfold heap_override. rewrite Wh. unfold heap_update.
      destruct (Pos.eq_dec l l); [reflexivity |contradiction].
    + apply Hm. right. exact Wm.
Qed.

(** Ordered: whoever sees the flag in the heap sees the data there too. *)
Theorem order_observed active s (r : resource active) d f : d <> f ->
  persistent_models active s r (A.Strong (hist d) (hist f)) ->
  shared_heap (resource_memory active r) f = Some 1 ->
  shared_heap (resource_memory active r) d = Some 1.
Proof.
  intros N (a & b & [_ [_ [[_ [Hh _]] [Hbar _]]]] & Ha & Hb) E.
  destruct (hist_shape _ _ _ _ Ha) as [Ao A].
  destruct (hist_shape _ _ _ _ Hb) as [Bo B].
  unfold resource_memory in *. rewrite Hh in E |- *. unfold heap_override in *.
  rewrite (Bo d N). destruct B as [[B _] |[B M]].
  - rewrite B in E; discriminate.
  - destruct A as [[_ A] |[A _]]; [exfalso; apply A, Hbar, M |exact A].
Qed.

(** Unordered: the flag can be flushed while the data is still buffered. *)
Definition res (h : heap) (ws : write_buffer) (marks : Prop) (Hm : marks \/ forall x, h x = None) :
  resource two_processors.
Proof.
  refine (exist _ (Generalized (Memory h (buffer_update empty_buffers 1%positive ws) no_blocked)
    (fun i => marks /\ two_processors i)) _).
  split.
  - split; [intros i H; contradiction |]. intros i Hnot. cbn. unfold buffer_update.
    destruct (Pos.eq_dec i 1%positive); [subst; exfalso; apply Hnot; left; reflexivity |reflexivity].
  - split; [intros i H; exact (proj2 H) |].
    intros Hnone x. cbn. destruct Hm as [Hm |Hm]; [|apply Hm].
    exfalso. apply (Hnone 1%positive). split; [exact Hm |left; reflexivity].
Defined.

Definition hcell l v := heap_update empty_heap l v.
Definition cell0 l := res (hcell l 0) [] True (or_introl I).
Definition late l := res empty_heap [(l,1)] False (or_intror (fun _ => eq_refl)).
Definition done l := res (hcell l 1) [] True (or_introl I).
Definition pendingD l := res (hcell l 0) [(l,1)] True (or_introl I).
Definition bad d f := res (fun x => if Pos.eq_dec x d then Some 0 else hcell f 1 x) [(d,1)] True (or_introl I).

Lemma cell0_models s l : persistent_models two_processors s (cell0 l) (writer_points_to (EVal (Z.pos l)) (EVal 0)).
Proof.
  eapply writer_points_to_from_shape with (loc := l) (owner := 1%positive); try reflexivity.
  - left; reflexivity.
  - intro i. unfold resource_memory. cbn. unfold buffer_update. destruct (Pos.eq_dec i 1); reflexivity.
  - intros i H; exact H.
  - split; [exact I |left; reflexivity].
Qed.

Ltac bufs := unfold resource_memory in *; cbn in *; unfold buffer_update, hcell, heap_update, empty_heap, empty_buffers, heap_override in *.

Lemma pendingD_models s l : persistent_models two_processors s (pendingD l) (hist l).
Proof.
  exists (cell0 l), (late l). split; [|split; [apply cell0_models |]].
  - assert (St : stable_compatible two_processors (resource_memory two_processors (cell0 l))
      (resource_memory two_processors (late l))).
    { split; [intros i H; contradiction |]. split.
      - intros i _ x [v H]. bufs. destruct (Pos.eq_dec i 1); contradiction.
      - intros i j _ _ _ x [v H]. bufs. destruct (Pos.eq_dec i 1); contradiction. }
    split; [exact St |]. split.
    + split; [apply stable_implies_original_compatible, St |]. split; [intro x; reflexivity |].
      split; [intro i; bufs; destruct (Pos.eq_dec i 1); reflexivity |intro i; cbn; unfold no_blocked; tauto].
    + split; [intros i [H _]; contradiction |intro i; cbn; tauto].
  - split; [left; reflexivity |left]. split; [intros; reflexivity |].
    split; [intros; reflexivity |intros i H; contradiction].
Qed.

Lemma done_models s l : persistent_models two_processors s (done l) (hist l).
Proof.
  exists (cell0 l), (done l). split; [|split; [apply cell0_models |]].
  - assert (St : stable_compatible two_processors (resource_memory two_processors (cell0 l))
      (resource_memory two_processors (done l))).
    { split; [intros i H; contradiction |]. split.
      - intros i _ x [v H]. bufs. destruct (Pos.eq_dec i 1); contradiction.
      - intros i j _ _ _ x [v H]. bufs. destruct (Pos.eq_dec i 1); contradiction. }
    split; [exact St |]. split.
    + split; [apply stable_implies_original_compatible, St |].
      split; [intro x; bufs; destruct (Pos.eq_dec x l); reflexivity |].
      split; [intro i; bufs; destruct (Pos.eq_dec i 1); reflexivity |intro i; cbn; unfold no_blocked; tauto].
    + split; [intros i _; bufs; destruct (Pos.eq_dec i 1); reflexivity |intro i; cbn; tauto].
  - split; [left; reflexivity |right]. split; [intros; reflexivity |].
    split; [intro i; bufs; destruct (Pos.eq_dec i 1); reflexivity |].
    split; [intros i H; exact H |split; [exact I |left; reflexivity]].
Qed.

Theorem spatial_order_lost s d f : d <> f ->
  persistent_models two_processors s (bad d f) (A.Spatial (hist d) (hist f)) /\
  shared_heap (resource_memory two_processors (bad d f)) f = Some 1 /\
  shared_heap (resource_memory two_processors (bad d f)) d = Some 0.
Proof.
  intro N. split; [|split].
  - exists (pendingD d), (done f). split; [|split; [apply pendingD_models |apply done_models]].
    split; [|intro i; cbn; tauto]. split; [split |split; [|split]].
    + intros x [[v H] |[i [v H]]] [[w K] |[j [w K]]]; bufs.
      * destruct (Pos.eq_dec x d), (Pos.eq_dec x f); congruence.
      * destruct (Pos.eq_dec j 1); contradiction.
      * destruct (Pos.eq_dec i 1); [|contradiction]. destruct H as [H |[]]. injection H as <- _.
        destruct (Pos.eq_dec d f); congruence.
      * destruct (Pos.eq_dec j 1); contradiction.
    + intros i H; contradiction.
    + intro x. bufs. destruct (Pos.eq_dec x d), (Pos.eq_dec x f); subst; try reflexivity; try contradiction; try congruence.
    + intro i. bufs. destruct (Pos.eq_dec i 1); repeat constructor.
    + intro i; cbn; unfold no_blocked; tauto.
  - bufs. destruct (Pos.eq_dec f d) as [E |_]; [exfalso; apply N; symmetry; exact E |]. destruct (Pos.eq_dec f f) as [_ |E]; [reflexivity |contradiction].
  - bufs. destruct (Pos.eq_dec d d) as [_ |E]; [reflexivity |contradiction].
Qed.
