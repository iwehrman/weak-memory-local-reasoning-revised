From Stdlib Require Import List Arith Lia ZArith.
From WMLR Require Import Specifications Expressions Languages Machine BufferRelations Separation
  RepairedSeparation StableCompatibility GeneralizedFlushing FrameDecomposition OperationalSemantics ProgramSteps
  Assertions AssertionSemantics ConcreteAssertions RepairedAssertions PersistentAssertions PersistentRules
  AssertionSubstitution AssertionDerivation AssertionSoundness AssertionResourceEquivalence Safety TemporalSafety
  InvariantFragment SpatialExchange PrivateOwnership OwnershipProtocol OwnedSafety FlushAttribution
  AssertionRearrangements AssertionClientRules AssertionDerivedRules OwnedLoopRules
  NamedLockSyntax NamedLockAssertions
  BufferedPoolCandidate BufferedPoolResources BufferedPoolCalculus
  AtomicBlocks BlockPoolSafety BlockPoolRules BlockPoolCalculus SequentialLogic SequentialBlocks.
Import ListNotations.

(** The usual x86 spinlock. Acquire repeats an atomic exchange; release is
    one ordinary store, with no fence and no use of the machine's lock. *)
Definition exchange_body actor flag x : C.command := C.Seq (nl_load actor flag x) (nl_store actor flag 1%Z).
Definition exchange actor flag x : C.command := block actor (exchange_body actor flag x).
Definition spin_acquire actor flag x : C.command := C.Seq
  (C.Prim (C.Common (S.Assign x (EVal 1%Z))) (EVal (Z.pos actor)))
  (C.while_do (EVal (Z.pos actor)) (nl_is x 1%Z) (exchange actor flag x)).
Definition spin_release actor flag : C.command := nl_store actor flag 0%Z.

(** [drained p I]: once [p]'s earlier writes have reached memory, [I] holds. *)
Definition drained annotation I : A.assertion := A.TemporalWandRight I (A.Barrier annotation).
Definition spin_free flag I : A.assertion :=
  let n := fresh (A.fv I) in
  A.Exists n (A.Temporal (A.Spatial (nl_cell flag 1%Z) (drained (EVar n) I))
    (A.LeadsTo (EVal (Z.pos flag)) (EVar n) (EVal 0%Z))).

(** Either somebody holds the lock, or its resource was left behind just
    before a store of 0 that may still be waiting in the releaser's buffer. *)
Definition spin_invariant flag I : A.assertion := A.Or (nl_cell flag 1%Z) (spin_free flag I).

Lemma spin_invariant_fv flag I x : In x (A.fv (spin_invariant flag I)) -> In x (A.fv I).
Proof.
  unfold spin_invariant, spin_free, drained; cbn [A.fv]. rewrite !nl_cell_fv; cbn [app expr_fv].
  intros H; apply in_remove in H; destruct H as [H Hne].
  repeat rewrite in_app_iff in H; cbn in H; intuition congruence.
Qed.

(** ** The exchange, in sequential separation logic *)
Definition exchange_code flag x : S.command :=
  S.Seq (S.Prim (S.Load x (EVal (Z.pos flag)))) (S.Prim (S.Store (EVal (Z.pos flag)) (EVal 1%Z))).

(** What acquiring asks of a block's body: with the flag at 0 or 1, it
    leaves the flag at 1 and the old value in [x]. *)
Definition bit (v : value) : Prop := v = 0%Z \/ v = 1%Z.
Definition flag_cell flag v : heap_assertion := hcell (EVal (Z.pos flag)) (EVal v).
Definition test_and_set flag x c : Prop := forall v, bit v ->
  seq_derivation (flag_cell flag v) c (fun s h => flag_cell flag 1%Z s h /\ s x = v).

Lemma flag_load flag x v :
  seq_derivation (flag_cell flag v) (S.Prim (S.Load x (EVal (Z.pos flag)))) (fun s h => flag_cell flag v s h /\ s x = v).
Proof.
  eapply SeqConsequence; [|apply (SeqLoad x _ flag v (fun s => s x = v)) |].
  - intros s h (l & El & Hs); cbn in El, Hs; injection El as <-.
    split; [split; [reflexivity |exact Hs] |apply update_same].
  - intros s h [Hs Hx]; split; [exists flag; split; [reflexivity |exact Hs] |exact Hx].
Qed.

Lemma flag_set flag x v : seq_derivation (fun s h => flag_cell flag v s h /\ s x = v)
  (S.Prim (S.Store (EVal (Z.pos flag)) (EVal 1%Z))) (fun s h => flag_cell flag 1%Z s h /\ s x = v).
Proof.
  apply (seq_pure_frame (flag_cell flag v) _ _ (fun s => s x = v)); try apply hcell_extensional.
  - eapply seq_weaken; [apply SeqStore |intros s h H; exists v; exact H].
  - intros s t _ E Hs; rewrite E by intros []; exact Hs.
Qed.

(** [{flag |-> v} x := [flag]; [flag] := 1 {flag |-> 1 /\ x = v}] *)
Theorem exchange_test_and_set flag x : test_and_set flag x (exchange_code flag x).
Proof. intros v _; eapply SeqSequence; [apply flag_load |apply flag_set]. Qed.

(** Another body that will do: write only if the lock was free. *)
Definition careful_exchange_code flag x : S.command :=
  S.Seq (S.Prim (S.Load x (EVal (Z.pos flag))))
    (S.if_then_else (BEq (EVar x) (EVal 0%Z)) (S.Prim (S.Store (EVal (Z.pos flag)) (EVal 1%Z))) (S.Prim S.Skip)).
Theorem careful_exchange_test_and_set flag x : test_and_set flag x (careful_exchange_code flag x).
Proof.
  intros v Hv; eapply SeqSequence; [apply flag_load |apply SeqChoice].
  - eapply SeqSequence; [apply SeqAssume |eapply seq_weaken; [apply flag_set |intros s h [_ H]; exact H]].
  - eapply SeqSequence; [apply SeqAssume |eapply seq_weaken; [apply SeqSkip |]].
    intros s h [Hb [Hc Hx]]; split; [|exact Hx].
    destruct Hv as [-> | ->]; [cbn in Hb; rewrite Hx in Hb; discriminate Hb |exact Hc].
Qed.

(** Framing on the rest of the heap. *)
Lemma test_and_set_whole flag x c (H : test_and_set flag x c) v (Hv : bit v) s (h : heap) : h flag = Some v ->
  seq_derivation (same s h) c (fun t k => t x = v /\ forall a, k a = heap_update h flag 1%Z a).
Proof.
  intros He; eapply SeqConsequence; [|apply SeqFrame with (R := fun _ k => forall a, k a = without h flag a);
    [apply (H v Hv) |intros t u k _ Hk; exact Hk] |].
  - intros t k [Ht Hk]; exists (without h flag), (heap_update empty_heap flag v).
    split; [eapply joined_equiv; [apply joined_without, He |exact Hk] |split; [reflexivity |]].
    exists flag; split; [reflexivity |intros a; reflexivity].
  - intros t k (a & b & [_ J] & Ha & (p & El & Hb) & Ht); cbn in El, Hb; injection El as <-; split; [exact Ht |].
    intros p; rewrite J; unfold heap_override; rewrite Ha, Hb; unfold without, heap_update, empty_heap.
    destruct (Pos.eq_dec p flag); reflexivity.
Qed.

(** ** Facts about [drained] *)
Definition single_mark active o (Ho : active o) : resource active.
Proof.
  refine (exist _ (Generalized empty_memory (fun j => j = o)) _).
  split; [split; [intros i [] |reflexivity] |]. split; [intros i ->; exact Ho |reflexivity].
Defined.

Lemma drained_use active s (r : resource active) annotation I o : persistent_models active s r (drained annotation I) ->
  eval_expr s annotation = Z.pos o -> active o -> buffers (resource_memory active r) o = [] ->
  exists out : resource active, resource_memory active out = resource_memory active r /\ persistent_models active s out I.
Proof.
  intros H E Ho He. set (bar := single_mark active o Ho).
  assert (Hcomp : repaired_temporal active (proj1_sig r) (proj1_sig bar)
    (Generalized (resource_memory active r) (fun j => complete (proj1_sig r) j \/ j = o))).
  { split.
    - split; [intros j _ [] |]. split; [intros j _ l _ [w Hw]; discriminate Hw |].
      intros j k _ _ _ l _ [w Hw]; exact Hw.
    - split; [split |split].
      + split; [intros j _ [] |]. split; [intros j _ l _ [w Hw]; discriminate Hw |].
        intros j k _ _ _ l _ [w Hw]; exact Hw.
      + split; [intros l; reflexivity |]. split; [intros j; cbn; symmetry; apply app_nil_r |intros j; cbn; unfold no_blocked; tauto].
      + intros j ->; exact He.
      + intros j; reflexivity. }
  assert (Hwf : generalized_well_formed active
    (Generalized (resource_memory active r) (fun j => complete (proj1_sig r) j \/ j = o))).
  { eapply temporal_well_formed; [exact (proj2_sig r) |exact (proj2_sig bar) |exact (proj2 Hcomp)]. }
  exists (exist _ _ Hwf); split; [reflexivity |].
  refine (H r (GeneralizedRefl _ _) bar (exist _ _ Hwf) _ Hcomp).
  change (barrier_atom active (eval_expr s annotation) (proj1_sig bar)). rewrite E.
  split; [split; [reflexivity |split; [reflexivity |intros j []]] |right; reflexivity].
Qed.

Lemma flush_domain_back active i a b : flush_at active i a b ->
  forall loc, memory_domain b loc -> memory_domain a loc.
Proof. intros H; apply (flush_domain_subset _ _ _ (flush_at_forget _ _ _ _ H)). Qed.

(** An unblocked processor's buffer can always be emptied. *)
Lemma drain_future active i : active i -> forall n (r : resource active),
  length (buffers (resource_memory active r) i) = n -> lock_free (resource_memory active r) ->
  exists r', resource_future active r r' /\ buffers (resource_memory active r') i = [] /\
    lock_free (resource_memory active r') /\
    forall loc, memory_domain (resource_memory active r') loc -> memory_domain (resource_memory active r) loc.
Proof.
  intros Hi; induction n; intros r Hlen Hf.
  - exists r; split; [constructor |]. destruct (buffers (resource_memory active r) i); [auto |discriminate].
  - destruct (buffers (resource_memory active r) i) as [|[loc v] rest] eqn:E; [discriminate |].
    destruct (indexed_flush_resource active i r _ (FlushAt active i _ loc v rest Hi (Hf i) E)) as (r1 & Er & Hstep & _).
    destruct (IHn r1) as (r2 & Hfut & He & Hf2 & Hd).
    + unfold resource_memory; rewrite Er; cbn; rewrite buffer_update_same; injection Hlen; auto.
    + unfold resource_memory; rewrite Er; exact Hf.
    + exists r2; split; [econstructor; eassumption |]. split; [exact He |split; [exact Hf2 |]].
      intros l Hl; apply Hd in Hl; unfold resource_memory in Hl; rewrite Er in Hl.
      eapply flush_domain_back; [|exact Hl]. constructor; [exact Hi |apply Hf |exact E].
Qed.

Definition exclusive active I : Prop := persistent_entails active (A.Spatial I I) (A.Pure BFalse).

Lemma drained_exclusive active I s s' (a b : resource active) p q i j :
  exclusive active I -> agrees (A.fv I) s' s ->
  persistent_models active s a (drained p I) -> eval_expr s p = Z.pos i -> active i ->
  persistent_models active s' b (drained q I) -> eval_expr s' q = Z.pos j -> active j ->
  lock_free (resource_memory active a) -> lock_free (resource_memory active b) ->
  disjoint (memory_domain (resource_memory active a)) (memory_domain (resource_memory active b)) -> False.
Proof.
  intros Hex Hag Ha Ep Hi Hb Eq Hj Hfa Hfb Hdis.
  destruct (drain_future active i Hi _ a eq_refl Hfa) as (a1 & Fa & Ea & Hfa1 & Da).
  destruct (drain_future active j Hj _ b eq_refl Hfb) as (b1 & Fb & Eb & Hfb1 & Db).
  destruct (drained_use _ _ _ _ _ _ (persistent_assertion_flushing_closed _ _ _ _ _ Fa Ha) Ep Hi Ea) as (a2 & Ma & Ia).
  destruct (drained_use _ _ _ _ _ _ (persistent_assertion_flushing_closed _ _ _ _ _ Fb Hb) Eq Hj Eb) as (b2 & Mb & Ib).
  apply (proj1 (future_satisfies_agrees _ _ I s' s Hag b2)) in Ib.
  set (m := Memory (heap_override (shared_heap (resource_memory active a2)) (shared_heap (resource_memory active b2)))
    (fun k => buffers (resource_memory active a2) k ++ buffers (resource_memory active b2) k) no_blocked).
  assert (Hsp : spatial (proj1_sig a2) (proj1_sig b2)
    (Generalized m (fun k => complete (proj1_sig a2) k \/ complete (proj1_sig b2) k))).
  { split; [|intros k; reflexivity]. split.
    - split; [intros l Hl Hr; apply (Hdis l) |intros k Hk _].
      + apply Da; rewrite <- Ma; exact Hl.
      + apply Db; rewrite <- Mb; exact Hr.
      + apply (Hfa1 k); rewrite <- Ma; exact Hk.
    - split; [intros l; reflexivity |]. split.
      + intros k; apply interleaves_app.
      + intros k; cbn; unfold no_blocked; split; [contradiction |].
        intros [H |H]; [apply (Hfa1 k); rewrite <- Ma; exact H |apply (Hfb1 k); rewrite <- Mb; exact H]. }
  pose (r := exist _ _ (spatial_well_formed _ _ _ _ (proj2_sig a2) (proj2_sig b2) Hsp)).
  discriminate (Hex s r (ex_intro _ a2 (ex_intro _ b2 (conj Hsp (conj Ia Ib))))).
Qed.

(** ** Reading the free state *)
Lemma cell_shape active s (r : resource active) flag v : persistent_models active s r (nl_cell flag v) ->
  (forall l, shared_heap (resource_memory active r) l = heap_update empty_heap flag v l) /\
  (forall i, buffers (resource_memory active r) i = []) /\ lock_free (resource_memory active r).
Proof.
  intros H; destruct (writer_points_to_shape _ _ _ _ _ H) as (loc & o & E & _ & Hh & Hb & Hf & _).
  cbn in E; injection E as <-; auto.
Qed.

Lemma cell_domain active s (r : resource active) flag v : persistent_models active s r (nl_cell flag v) ->
  forall l, memory_domain (resource_memory active r) l <-> l = flag.
Proof.
  intros H l; destruct (cell_shape _ _ _ _ _ H) as (Hh & Hb & _). split.
  - intros [[w Hw] |[i [w Hw]]]; [|rewrite Hb in Hw; contradiction].
    rewrite Hh in Hw; unfold heap_update in Hw; destruct (Pos.eq_dec l flag); [assumption |discriminate].
  - intros ->; left; exists v; rewrite Hh; apply heap_update_same.
Qed.

Lemma cell_resource active flag v m : (exists o, active o) ->
  (forall l, shared_heap m l = heap_update empty_heap flag v l) -> (forall i, buffers m i = []) -> lock_free m ->
  forall s, persistent_full_satisfies active s m (nl_cell flag v).
Proof.
  intros (o & Ho) Hh Hb Hf s.
  assert (Hwf : generalized_well_formed active (Generalized m active)).
  { split; [split; [intros i Hi; exfalso; exact (Hf i Hi) |intros i _; apply Hb] |].
    split; [auto |intros Hnone; exfalso; exact (Hnone o Ho)]. }
  exists (exist _ _ Hwf); split; [reflexivity |].
  eapply writer_points_to_from_shape; [reflexivity |exact Ho |exact Hh |exact Hb |exact Hf |exact Ho].
Qed.

Lemma spin_free_shape active s (r : resource active) flag I : persistent_models active s r (spin_free flag I) ->
  exists o (a1 a2 a b : resource active), active o /\
    repaired_temporal active (proj1_sig a) (proj1_sig b) (proj1_sig r) /\
    spatial (proj1_sig a1) (proj1_sig a2) (proj1_sig a) /\
    persistent_models active s a1 (nl_cell flag 1%Z) /\
    persistent_models active (update s (fresh (A.fv I)) (Z.pos o)) a2 (drained (EVar (fresh (A.fv I))) I) /\
    (pending_atom o flag 0%Z (proj1_sig b) \/ flushed_atom o flag 0%Z (proj1_sig b)).
Proof.
  intros [v (a & b & Hcomp & (a1 & a2 & Hsp & Hcell & Hd) & Hw)].
  change (write_atom active (Z.pos flag) (update s (fresh (A.fv I)) v (fresh (A.fv I))) 0%Z (proj1_sig b)) in Hw.
  rewrite update_same in Hw. destruct v as [|o |]; try contradiction. destruct Hw as [Ho Hw].
  exists o, a1, a2, a, b; split; [exact Ho |split; [exact Hcomp |split; [exact Hsp |split; [|split; [exact Hd |exact Hw]]]]].
  apply (proj1 (future_satisfies_agrees _ _ (nl_cell flag 1%Z) (update s (fresh (A.fv I)) (Z.pos o)) s
    ltac:(rewrite nl_cell_fv; intros y []) a1)), Hcell.
Qed.

(** ** Acquire *)
Lemma emp_right_equiv pool e whole : memory_spatial pool e whole -> (forall l, shared_heap e l = None) ->
  (forall j, buffers e j = []) -> lock_free e -> memory_equiv whole pool.
Proof.
  intros [_ [Hh [Hb Hk]]] Eh Eb Ef. split; [|split].
  - intros l; rewrite Hh; unfold heap_override; rewrite Eh; reflexivity.
  - intros j; specialize (Hb j); rewrite Eb in Hb. apply interleaves_comm in Hb; apply interleaves_nil_left, Hb.
  - intros j; rewrite Hk; split; [intros [H |H]; [exact H |exfalso; exact (Ef j H)] |auto].
Qed.

(** Any test-and-set of the flag tries the lock, as long as it leaves the
    registers of [I] alone. This proof divides the memory between the lock and
    the new holder once, for every such body. *)
Section Body.
Variables (active : processor_domain) (actor flag : processor) (x : ident) (I : A.assertion) (c : S.command).
Hypotheses (HS : test_and_set flag x c) (HF : forall y, In y (A.fv I) -> ~ In y (S.modifies c)).
Lemma body_no_fault s m v : bit v -> shared_heap m flag = Some v ->
  ~ block_fault active actor (block_code actor c) s m.
Proof. intros V E; exact (proj1 (block_from_sequential active actor _ _ _ s m (test_and_set_whole flag x c HS v V s _ E) (same_refl _ _))). Qed.
Lemma body_run s m v t m' : bit v -> shared_heap m flag = Some v ->
  block_run active actor (block_code actor c) s m t m' ->
  (t x = v /\ agrees (A.fv I) s t) /\ (forall loc, shared_heap m' loc = heap_update (shared_heap m) flag 1%Z loc) /\
  (forall j, buffers m' j = buffers m j) /\ lock_free m'.
Proof.
  intros V E R. pose proof R as (Hi & He & Hf & _).
  apply block_run_sequential in R; [|split; auto].
  destruct R as (u & h & R & [Et Eh] & Eb & Ef).
  destruct (proj2 (seq_sound _ _ _ (test_and_set_whole flag x c HS v V s _ E) _ _ (same_refl _ _)) _ _ R) as [Ex Ek].
  split; [split |split; [|auto]].
  - rewrite Et; exact Ex.
  - intros y Hy; rewrite Et. symmetry. eapply run_unmodified; [exact R |auto].
  - intros l; rewrite Eh; apply Ek.
Qed.

Theorem spin_body : transferable active actor I ->
  block_premise active (spin_invariant flag I) A.Emp actor (block_code actor c) (nl_loop_invariant x I).
Proof.
  intros HI; split; [apply block_code_body |]. intros s local pool whole Hemp (r & Er & HJ) Hsp Hfree.
  assert (Emem : resource_memory active r = pool) by (unfold resource_memory; rewrite Er; reflexivity).
  assert (Emark : forall j, complete (proj1_sig r) j <-> active j) by (intros j; rewrite Er; reflexivity).
  destruct Hemp as (Lh & Lb & Lf).
  destruct (emp_right_equiv _ _ _ Hsp Lh Lb Lf) as (Wh & Wb & Wk).
  (* The lock looks taken, and the body leaves its 1 there. *)
  assert (Hfail : shared_heap whole flag = Some 1%Z ->
    ~ block_fault active actor (block_code actor c) s whole /\
    forall t whole', block_run active actor (block_code actor c) s whole t whole' ->
      exists local' pool', memory_spatial pool' (resource_memory active local') whole' /\
        persistent_full_satisfies active t pool' (spin_invariant flag I) /\
        persistent_models active t local' (nl_loop_invariant x I) /\
        buffered_update active (AcquireAction actor) local pool local' pool').
  { intros Hone; split; [eapply body_no_fault; [right; reflexivity |exact Hone] |]. intros t whole' Hrun.
    destruct (body_run _ _ _ _ _ (or_intror eq_refl) Hone Hrun) as (Ht & Hh & Hb & Hf).
    exists local, pool; split.
    - eapply spatial_whole_equiv; [exact Hsp |]. split; [|split; [exact Hb |]].
      + intros l; rewrite Hh; unfold heap_update; destruct (Pos.eq_dec l flag); [subst; auto |reflexivity].
      + intros j; split; intros H; exfalso; [exact (Hf j H) |exact (Hfree j H)].
    - split; [eapply persistent_full_agrees; [intros y Hy; apply (proj2 Ht), (spin_invariant_fv flag), Hy |exists r; auto] |].
      split; [|split; auto]. right; split; [split; [exact Lh |split; [exact Lb |exact Lf]] |].
      cbn; rewrite (proj1 Ht); reflexivity. }
  destruct HJ as [Hheld |Hfreed].
  - apply Hfail. destruct (cell_shape _ _ _ _ _ Hheld) as (Hh & _). rewrite Wh, <- Emem, Hh; apply heap_update_same.
  - destruct (spin_free_shape _ _ _ _ _ Hfreed) as (o & a1 & a2 & a & b & Ho & [_ [[_ [Rh [Rb Rk]]] [Rm _]]] &
      [[[Sd _] [Ah [Ab Ak]]] _] & Hcell & Hdrained & Hwrite).
    destruct (cell_shape _ _ _ _ _ Hcell) as (Ch & Cb & Cf).
    pose proof (cell_domain _ _ _ _ _ Hcell) as Cd.
    assert (Hnone : shared_heap (resource_memory active a2) flag = None).
    { destruct (shared_heap (resource_memory active a2) flag) eqn:E; [|reflexivity]. exfalso; apply (Sd flag);
        [apply Cd; reflexivity |left; eexists; exact E]. }
    fold (resource_memory active r) in Rh, Rb, Rk. fold (resource_memory active a) (resource_memory active b) in Rh, Rb, Rk, Rm.
    fold (resource_memory active a) (resource_memory active a1) (resource_memory active a2) in Ah, Ab, Ak.
    destruct Hwrite as [(Bh & _ & _) |(Bh & Bb & Bk & Bm)]; fold (resource_memory active b) in Bh.
    + apply Hfail. rewrite Wh, <- Emem, Rh; unfold heap_override; rewrite Bh, Ah; unfold heap_override.
      rewrite Hnone, Ch; apply heap_update_same.
    + (* The release has reached memory, and so has everything before it. *)
      fold (resource_memory active b) in Bb, Bk.
      assert (Hzero : shared_heap whole flag = Some 0%Z).
      { rewrite Wh, <- Emem, Rh; unfold heap_override; rewrite Bh, heap_update_same; reflexivity. }
      split; [eapply body_no_fault; [left; reflexivity |exact Hzero] |]. intros t whole' Hrun.
      destruct (body_run _ _ _ _ _ (or_introl eq_refl) Hzero Hrun) as (Ht & Hh & Hb & Hf).
      assert (Eo : buffers (resource_memory active a2) o = []).
      { pose proof (Rm o Bm) as E; specialize (Ab o); rewrite E in Ab; inversion Ab; auto. }
      destruct (drained_use _ _ _ _ _ o Hdrained (update_same _ _ _) Ho Eo) as (out & Mout & HIout).
      apply (proj1 (future_satisfies_agrees _ _ I _ s
        (fun y Hy => update_other _ _ _ _ (fun E => fresh_not_in _ (eq_ind_r (fun z => In z (A.fv I)) Hy E))) out)) in HIout.
      assert (Of : lock_free (resource_memory active out)).
      { rewrite Mout; intros j Hj; apply (Hfree j); rewrite Wk, <- Emem, Rk; left; rewrite Ak; right; exact Hj. }
      destruct Hrun as (Hactor & _).
      pose (local' := remark_resource active out (fun j => j = actor)
        (fun j E => eq_ind_r active Hactor E) (ex_intro _ actor eq_refl)).
      assert (Ml : resource_memory active local' = resource_memory active a2) by exact Mout.
      assert (HIlocal : persistent_models active s local' I).
      { exact (HI s out local' eq_refl (fun j => iff_refl _) HIout). }
      pose (pool' := Memory (heap_update empty_heap flag 1%Z) empty_buffers no_blocked).
      rewrite Mout in Of.
      assert (Pb : forall j, buffers pool j = buffers (resource_memory active a2) j).
      { intros j; rewrite <- Emem, Rb, Bb, app_nil_r. specialize (Ab j); rewrite Cb in Ab.
        apply interleaves_nil_left, Ab. }
      exists local', pool'; split; [|split; [|split]].
      * rewrite Ml. split; [split |split; [|split]].
        -- intros l [[w Hw] |[j [w []]]] Hl. cbn in Hw; unfold heap_update in Hw.
            destruct (Pos.eq_dec l flag); [|discriminate]. apply (Sd l); [apply Cd; assumption |exact Hl].
        -- intros j [].
        -- intros l; rewrite Hh; unfold heap_update at 1. rewrite Wh, <- Emem, Rh; unfold heap_override.
            rewrite Bh, Ah; unfold heap_override. cbn. unfold heap_update, empty_heap.
            destruct (Pos.eq_dec l flag) as [-> |Hne]; [rewrite Hnone; reflexivity |].
            rewrite Ch; unfold heap_update, empty_heap; destruct (Pos.eq_dec l flag); [contradiction |].
            destruct (shared_heap (resource_memory active a2) l); reflexivity.
        -- intros j; rewrite Hb, Wb, Pb; apply (interleaves_app [] (buffers (resource_memory active a2) j)).
        -- intros j; split; [intros H; exfalso; exact (Hf j H) |intros [[] |H]; exfalso; exact (Of j H)].
      * eapply persistent_full_agrees; [intros y Hy; apply (proj2 Ht), (spin_invariant_fv flag), Hy |].
        destruct (cell_resource active flag 1%Z pool' (ex_intro _ actor Hactor)
          (fun _ => eq_refl) (fun _ => eq_refl) (fun _ H => H) s) as (q & Eq & Hq).
        exists q; split; [exact Eq |left; exact Hq].
      * left; split; [|cbn; rewrite (proj1 Ht); reflexivity].
        apply (proj1 (future_satisfies_agrees _ _ I s t (proj2 Ht) local')), HIlocal.
      * constructor; [|intros j Hj; right; exact Hj]. rewrite Ml; intros l Hl; left.
        assert (Hal : memory_domain (resource_memory active a) l).
        { apply (spatial_merge_domain _ _ _ (conj Ah (conj Ab Ak))). destruct Hl as [[[w Hw] |[j [w []]]] |Hl]; [left |right; exact Hl].
          cbn in Hw; unfold heap_update in Hw; destruct (Pos.eq_dec l flag); [apply Cd; assumption |discriminate]. }
        destruct Hal as [[w Hw] |[j [w Hw]]].
        -- left; rewrite <- Emem. unfold heap_domain; rewrite Rh; unfold heap_override.
            destruct (shared_heap (resource_memory active b) l); [eexists; reflexivity |exists w; exact Hw].
        -- right; exists j, w; rewrite <- Emem, Rb; apply in_or_app; left; exact Hw.
Qed.

End Body.

Theorem spin_attempt_derived active actor flag x I c : test_and_set flag x c ->
  (forall y, In y (A.fv I) -> ~ In y (S.modifies c)) -> transferable active actor I ->
  block_derivation active (spin_invariant flag I) A.Emp (sequential_block actor c) (nl_loop_invariant x I).
Proof. intros; apply BlockAtomic, spin_body; assumption. Qed.

(** ** Release *)
Theorem release_premise active actor flag I : active actor -> exclusive active I ->
  buffered_atomic_premise active (spin_invariant flag I) (drained (EVal (Z.pos actor)) I)
    (S.Store (EVal (Z.pos flag)) (EVal 0%Z)) (EVal (Z.pos actor)) A.Emp.
Proof.
  intros Hactor Hex; split; [exact Logic.I |]. intros s local pool whole Hlocal (r & Er & HJ) Hsp Hfree.
  assert (Emem : resource_memory active r = pool) by (unfold resource_memory; rewrite Er; reflexivity).
  destruct (spatial_free_parts _ _ _ Hsp Hfree) as [Pf Lf].
  destruct HJ as [Hheld |Hfreed].
  2: { exfalso. destruct (spin_free_shape _ _ _ _ _ Hfreed) as (o & a1 & a2 & a & b & Ho & [_ [[_ Hmerge] _]] & [Hsa _] & _ & Hdrained & _).
    fold (resource_memory active r) (resource_memory active a) (resource_memory active b) in Hmerge.
    fold (resource_memory active a) (resource_memory active a1) (resource_memory active a2) in Hsa.
    destruct Hmerge as (Rh & Rb & Rk).
    eapply (drained_exclusive active I s _ local a2); [exact Hex | |exact Hlocal |reflexivity |exact Hactor
      |exact Hdrained |apply update_same |exact Ho |exact Lf | |].
    - intros y Hy; apply update_other; intros E; subst y; exact (fresh_not_in _ Hy).
    - intros j Hj; apply (Pf j); rewrite <- Emem; apply Rk; left; apply (proj2 (proj2 (proj2 Hsa))); right; exact Hj.
    - intros l Hl Hr. apply (proj1 (proj1 Hsp) l); [|exact Hl].
      assert (Hal : memory_domain (resource_memory active a) l) by (apply (spatial_merge_domain _ _ _ (proj2 Hsa)); auto).
      rewrite <- Emem. destruct Hal as [[w Hw] |[j [w Hw]]].
      + left; unfold heap_domain; rewrite Rh; unfold heap_override.
        destruct (shared_heap (resource_memory active b) l); [eexists; reflexivity |exists w; exact Hw].
      + right; exists j, w; rewrite Rb; apply in_or_app; left; exact Hw. }
  destruct (cell_shape _ _ _ _ _ Hheld) as (Ch & Cb & Cf). pose proof (cell_domain _ _ _ _ _ Hheld) as Cd.
  rewrite Emem in Ch, Cb, Cf, Cd.
  pose proof Hsp as [[Hdis _] [Wh [Wb Wk]]].
  assert (Hlnone : shared_heap (resource_memory active local) flag = None).
  { destruct (shared_heap (resource_memory active local) flag) eqn:E; [|reflexivity].
    exfalso; apply (Hdis flag); [apply Cd; reflexivity |left; eexists; exact E]. }
  assert (Hone : shared_heap whole flag = Some 1%Z).
  { rewrite Wh; unfold heap_override; rewrite Hlnone, Ch; apply heap_update_same. }
  split.
  - intros Hbad; inversion Hbad; subst. match goal with H : primitive_abort _ _ _ _ |- _ => inversion H; subst end.
    match goal with H : local_read _ _ _ = None |- _ => cbn in H end.
    destruct (buffer_lookup (buffers whole i) flag); congruence.
  - intros action next t whole' Hstep; inversion Hstep; subst.
    match goal with H : primitive_step _ _ _ _ _ |- _ => inversion H; subst end.
    match goal with H : eval_expr _ (EVal (Z.pos actor)) = _ |- _ => cbn in H; injection H as <- end.
    match goal with H : eval_expr _ (EVal (Z.pos flag)) = _ |- _ => cbn in H; injection H as <- end.
    cbn [eval_expr].
    set (whole' := enqueue whole actor flag 0%Z).
    assert (Hwf0 : memory_well_formed active whole).
    { eapply raw_spatial_well_formed; [|exact (proj1 (proj2_sig local)) |exact Hsp].
      exact (proj1 (proj2_sig r)). }
    assert (Hwf : memory_well_formed active whole') by (apply update_buffers_well_formed; assumption).
    assert (Wlocal : generalized_well_formed active (Generalized empty_memory (complete (proj1_sig local)))).
    { split; [split; [intros j [] |reflexivity] |split; [exact (proj1 (proj2 (proj2_sig local))) |reflexivity]]. }
    assert (Wa : generalized_well_formed active (Generalized whole active)).
    { split; [exact Hwf0 |split; [auto |intros Hnone; exfalso; exact (Hnone actor Hactor)]]. }
    assert (Wb0 : generalized_well_formed active
      (Generalized (Memory empty_heap (buffer_update empty_buffers actor [(flag, 0%Z)]) no_blocked) (fun _ => False))).
    { split; [split; [intros j [] |] |split; [intros j [] |reflexivity]].
      intros j Hj; cbn; apply buffer_update_other; intros ->; contradiction. }
    assert (Wr : generalized_well_formed active (Generalized whole' active)).
    { split; [exact Hwf |split; [auto |intros Hnone; exfalso; exact (Hnone actor Hactor)]]. }
    pose (local' := exist _ _ Wlocal : resource active).
    exists local', whole'. split; [|split; [exact Hfree |split; [|split]]].
    + exact (proj1 (spatial_empty_right (Generalized whole' active))).
    + exists (exist _ _ Wr); split; [reflexivity |]. right. exists (Z.pos actor).
      exists (exist _ _ Wa), (exist _ _ Wb0); split; [|split].
      * assert (Hcompat : stable_compatible active whole (Memory empty_heap (buffer_update empty_buffers actor [(flag, 0%Z)]) no_blocked)).
        { split; [intros j _ [] |split; [intros j _ l _ [w Hw]; discriminate Hw |]].
          intros j k Hj Hk Hne l [w Hw] [w' Hw']; cbn in Hw'. unfold buffer_update in Hw'.
          destruct (Pos.eq_dec k actor) as [-> |]; [|contradiction]. destruct Hw' as [E |[]]; injection E as <- <-.
          specialize (Wb j). apply (interleaves_in _ _ _ _ Wb) in Hw. destruct Hw as [Hw |Hw].
          - rewrite Cb in Hw; contradiction.
          - apply (Hdis flag); [apply Cd; reflexivity |right; exists j, w; exact Hw]. }
        split; [exact Hcompat |]. split; [|split; [intros j [] |intros j; cbn; tauto]].
        split; [apply stable_implies_original_compatible, Hcompat |]. split; [intros l; reflexivity |split].
        -- intros j; cbn; unfold buffer_update; destruct (Pos.eq_dec j actor); [subst; reflexivity |symmetry; apply app_nil_r].
        -- intros j; cbn; unfold no_blocked; tauto.
      * exists r, local; split; [|split].
        -- split; [exact Hsp |].
           intros j; cbn; rewrite Er; cbn; split; [auto |intros [H |H]; [exact H |exact (proj1 (proj2 (proj2_sig local)) j H)]].
        -- apply (proj1 (future_satisfies_agrees _ _ (nl_cell flag 1%Z) t _ ltac:(rewrite nl_cell_fv; intros y []) r)), Hheld.
        -- intros later Hlater bar out Hbar Hcomp.
           apply (proj1 (future_satisfies_agrees _ _ I t _ (agrees_update_irrelevant _ _ _ _ (fresh_not_in _)) out)).
           refine (Hlocal later Hlater bar out _ Hcomp).
           change (barrier_atom active (update t (fresh (A.fv I)) (Z.pos actor) (fresh (A.fv I))) (proj1_sig bar)) in Hbar.
           rewrite update_same in Hbar; exact Hbar.
      * change (write_atom active (Z.pos flag) (update t (fresh (A.fv I)) (Z.pos actor) (fresh (A.fv I))) 0%Z
          (Generalized (Memory empty_heap (buffer_update empty_buffers actor [(flag, 0%Z)]) no_blocked) (fun _ => False))).
        rewrite update_same; split; [exact Hactor |left; split; [reflexivity |split; [reflexivity |intros j []]]].
    + split; [reflexivity |split; [reflexivity |intros j []]].
    + constructor; [|auto]. intros l [Hl |[[w Hw] |[j [w []]]]]; [|discriminate Hw].
      apply (spatial_merge_domain _ _ _ (proj2 Hsp)). destruct Hl as [[w Hw] |[j [w Hw]]]; [left; exists w; exact Hw |].
      cbn in Hw; unfold buffer_update in Hw; destruct (Pos.eq_dec j actor); [subst; apply in_app_iff in Hw; destruct Hw as [Hw |[E |[]]] |].
      * right; eexists; eexists; exact Hw.
      * injection E as <- <-; left; exists 1%Z; exact Hone.
      * right; eexists; eexists; exact Hw.
Qed.

(** ** The lock rule, derived *)
Theorem spin_release_derived active actor flag I : active actor -> exclusive active I ->
  block_derivation active (spin_invariant flag I) (drained (EVal (Z.pos actor)) I) (spin_release actor flag) A.Emp.
Proof. intros; apply BlockPrimitiveRule, BufferedAtomic, release_premise; assumption. Qed.

Theorem exchange_derived active actor flag x I : transferable active actor I -> ~ In x (A.fv I) ->
  block_derivation active (spin_invariant flag I) A.Emp (exchange actor flag x) (nl_loop_invariant x I).
Proof.
  intros HI Hx; apply (spin_attempt_derived active actor flag x I (exchange_code flag x)); [apply exchange_test_and_set | |exact HI].
  intros y Hy [<- |[]]; exact (Hx Hy).
Qed.

Lemma block_assertion_consequence active J P P' c Q' Q : assertion_derivation active P P' ->
  block_derivation active J P' c Q' -> assertion_derivation active Q' Q -> block_derivation active J P c Q.
Proof.
  intros HP H HQ; eapply BlockConsequence; [|exact H |];
    intros s r; apply assertion_derivation_sound; assumption.
Qed.

Lemma block_assume active J P condition annotation :
  block_derivation active J P (C.Prim (C.Common (S.Assume condition)) annotation) (A.And P (A.Pure condition)).
Proof.
  eapply block_assertion_consequence; [|apply BlockPrimitiveRule, BufferedAssume |apply AssertRefl].
  apply AssertPureCases with (b := condition); [apply AssertOrRight |].
  eapply AssertTrans; [apply AssertAndRight |apply AssertOrLeft].
Qed.

Theorem block_while active J P condition annotation body :
  block_derivation active J (A.And P (A.Pure condition)) body P ->
  block_derivation active J P (C.while_do annotation condition body) (A.And P (A.Pure (BNot condition))).
Proof.
  intros H; eapply BlockSequence; [apply BlockLoopRule; eapply BlockSequence; [apply block_assume |exact H] |apply block_assume].
Qed.

Theorem spin_acquire_derived active actor flag x I : transferable active actor I -> ~ In x (A.fv I) ->
  block_derivation active (spin_invariant flag I) A.Emp (spin_acquire actor flag x) I.
Proof.
  intros HI Hx. assert (HJ : ~ In x (A.fv (spin_invariant flag I))) by (intros H; apply Hx, (spin_invariant_fv flag), H).
  eapply BlockSequence with (M := nl_loop_invariant x I).
  - eapply block_assertion_consequence; [|apply BlockPrimitiveRule, BufferedAssign, HJ |apply AssertRefl].
    unfold assertion_subst, nl_loop_invariant, nl_is; cbn [substitute_assertion substitute_expression substitute_boolean].
    eapply AssertTrans; [|apply AssertOrRight]. destruct (Nat.eq_dec x x); [|contradiction].
    apply AssertAndIntro; [apply AssertRefl |apply assert_derive_pure_fact]. intros s; reflexivity.
  - eapply block_assertion_consequence; [apply AssertRefl |apply block_while |apply nl_assert_loop_finish].
    eapply block_assertion_consequence; [apply nl_assert_loop_continue |apply exchange_derived; assumption |apply AssertRefl].
Qed.

(** What a critical section must establish before its release. A resource
    already in memory qualifies, and so does one behind the holder's writes. *)
Lemma drained_intro active P annotation I :
  assertion_derivation active (A.Temporal P (A.Barrier annotation)) I ->
  assertion_derivation active P (drained annotation I).
Proof. apply AssertTemporalWandRightIntro. Qed.

Lemma drained_release active annotation I : assertion_derivation active I (drained annotation I).
Proof.
  apply drained_intro. eapply AssertTrans; [apply (AssertSeparateMono active SepTemporal); [apply AssertRefl |apply AssertBarrierEmp] |].
  apply (AssertUnitRight active SepTemporal Forward).
Qed.

Lemma drained_spatial active annotation P Q : assertion_derivation active
  (A.Spatial (drained annotation P) (drained annotation Q)) (drained annotation (A.Spatial P Q)).
Proof.
  apply drained_intro. eapply AssertTrans; [apply (AssertBarrierDistribute active SepSpatial Forward) |].
  apply (AssertSeparateMono active SepSpatial); apply AssertTemporalWandRightElim, AssertRefl.
Qed.

Lemma drained_store active address old value actor : assertion_derivation active
  (A.Temporal (writer_points_to address old) (A.LeadsTo address (EVal (Z.pos actor)) value))
  (drained (EVal (Z.pos actor)) (writer_points_to address value)).
Proof.
  apply drained_intro, assert_derive_cell_write_drained.
Qed.

(** ** Any number of independent locks *)
Fixpoint spin_pool (locks : nl_family) : A.assertion :=
  match locks with
  | [] => A.Emp
  | (flag, inv) :: rest => A.Spatial (spin_invariant flag inv) (spin_pool rest)
  end.

Theorem spin_pool_focus active locks flag I : In (flag, I) locks -> exists rest,
  (forall x, In x (A.fv rest) -> In x (A.fv (spin_pool locks))) /\
  assertion_derivation active (spin_pool locks) (A.Spatial (spin_invariant flag I) rest) /\
  assertion_derivation active (A.Spatial (spin_invariant flag I) rest) (spin_pool locks).
Proof.
  induction locks as [|[head HI] tail IH]; cbn [In]; [contradiction |intros [E |Hin]].
  - injection E as -> ->; exists (spin_pool tail); split; [|split; apply AssertRefl].
    intros x H; cbn [spin_pool A.fv]; apply in_or_app; auto.
  - destruct (IH Hin) as (rest & HF & Hout & Hback). exists (A.Spatial (spin_invariant head HI) rest); split; [|split].
    + intros x H; cbn [spin_pool A.fv] in *; apply in_app_iff in H; apply in_or_app; destruct H; auto.
    + eapply AssertTrans; [apply (AssertSeparateMono active SepSpatial); [apply AssertRefl |exact Hout] |apply assert_derive_spatial_rotate].
    + eapply AssertTrans; [apply assert_derive_spatial_rotate |].
      apply (AssertSeparateMono active SepSpatial); [apply AssertRefl |exact Hback].
Qed.

Lemma spin_family active locks flag I P c Q : In (flag, I) locks ->
  block_derivation active (spin_invariant flag I) P c Q -> frame_variable_condition c (spin_pool locks) ->
  block_derivation active (spin_pool locks) P c Q.
Proof.
  intros Hin H Hvars; destruct (spin_pool_focus active locks flag I Hin) as (rest & HF & Hout & Hback).
  eapply BlockInvariantFrame with (R := rest); [| |exact H |intros x Hx Hr; exact (Hvars x Hx (HF x Hr))];
    intros s r; apply assertion_derivation_sound; assumption.
Qed.

Lemma exchange_modifies actor flag x : C.modifies (spin_acquire actor flag x) = [x; x].
Proof. reflexivity. Qed.

(** The two lock rules, for a family of locks held in one shared resource. *)
Theorem spin_acquire_family active locks actor flag x I : In (flag, I) locks -> transferable active actor I ->
  ~ In x (A.fv I) -> ~ In x (A.fv (spin_pool locks)) ->
  block_derivation active (spin_pool locks) A.Emp (spin_acquire actor flag x) I.
Proof.
  intros Hin HI Hx Hp; eapply spin_family; [exact Hin |apply spin_acquire_derived; assumption |].
  intros y Hy; rewrite exchange_modifies in Hy; destruct Hy as [<- |[<- |[]]]; exact Hp.
Qed.

Theorem spin_release_family active locks actor flag I : In (flag, I) locks -> active actor ->
  exclusive active I ->
  block_derivation active (spin_pool locks) (drained (EVal (Z.pos actor)) I) (spin_release actor flag) A.Emp.
Proof.
  intros Hin Ha Hex; eapply spin_family; [exact Hin |apply spin_release_derived; assumption |intros y []].
Qed.

(** An unlocked lock beside its resource, all in memory, is a correct start. *)
Theorem spin_initialize active flag I : invariant_fragment I ->
  persistent_entails active (A.Spatial (nl_cell flag 0%Z) I) (spin_invariant flag I).
Proof.
  intros HI s r (z & ri & Hsp & Hz & Hi). right.
  destruct (writer_points_to_shape _ _ _ _ _ Hz) as (loc & o & E & Ho & Zh & Zb & Zf & Zm). cbn in E; injection E as <-.
  destruct (invariant_fragment_shape _ HI _ _ _ Hi) as [Ib If].
  pose proof (cell_domain _ _ _ _ _ Hz) as Zd.
  destruct Hsp as [[[Hdis _] [Rh [Rb Rk]]] Rm].
  fold (resource_memory active z) (resource_memory active ri) (resource_memory active r) in Hdis, Rh, Rb, Rk.
  assert (Hnone : shared_heap (resource_memory active ri) flag = None).
  { destruct (shared_heap (resource_memory active ri) flag) eqn:E; [|reflexivity].
    exfalso; apply (Hdis flag); [apply Zd; reflexivity |left; eexists; exact E]. }
  assert (Wc : generalized_well_formed active (Generalized (Memory (heap_update empty_heap flag 1%Z) empty_buffers no_blocked) (fun j => j = o))).
  { split; [split; [intros j [] |reflexivity] |split; [intros j ->; exact Ho |intros Hn; exfalso; exact (Hn o eq_refl)]]. }
  pose (cell := exist _ _ Wc : resource active).
  set (am := Memory (heap_override (heap_update empty_heap flag 1%Z) (shared_heap (resource_memory active ri))) empty_buffers no_blocked).
  assert (Hsa : spatial (proj1_sig cell) (proj1_sig ri) (Generalized am (fun j => j = o \/ complete (proj1_sig ri) j))).
  { split; [split |intros j; reflexivity].
    - split; [|intros j []]. intros l [[w Hw] |[j [w []]]] Hl. cbn in Hw; unfold heap_update in Hw.
      destruct (Pos.eq_dec l flag); [|discriminate]. apply (Hdis l); [apply Zd; assumption |exact Hl].
    - split; [intros l; reflexivity |split].
      + intros j; specialize (Ib j); unfold resource_memory in Ib; rewrite Ib; constructor.
      + intros j; cbn; unfold no_blocked; split; [contradiction |intros [[] |H]; exact (If j H)]. }
  pose (a := exist _ _ (spatial_well_formed _ _ _ _ (proj2_sig cell) (proj2_sig ri) Hsa) : resource active).
  assert (Hsame : forall w p, ~ In (fresh (A.fv I)) (A.fv p) -> agrees (A.fv p) s (update s (fresh (A.fv I)) w)).
  { intros w p Hp; apply agrees_update_irrelevant, Hp. }
  exists (Z.pos o), a, z; split; [|split].
  - assert (Hc : stable_compatible active am (resource_memory active z)).
    { split; [intros j [] |split; [intros j _ l [w []] |intros j k _ _ _ l [w []]]]. }
    split; [exact Hc |]. split; [|split; [reflexivity |]].
    + split; [apply stable_implies_original_compatible, Hc |]. split; [|split].
      * intros l. transitivity (shared_heap (resource_memory active r) l); [reflexivity |]. rewrite Rh.
        change (heap_override (shared_heap (resource_memory active z)) (shared_heap (resource_memory active ri)) l =
          heap_override (heap_override (heap_update empty_heap flag 1%Z) (shared_heap (resource_memory active ri)))
            (shared_heap (resource_memory active z)) l).
        unfold heap_override. rewrite Zh; unfold heap_update, empty_heap; destruct (Pos.eq_dec l flag) as [-> |];
          [rewrite Hnone; reflexivity |reflexivity].
      * intros j; specialize (Rb j); rewrite Zb, Ib in Rb. apply interleaves_nil_left in Rb.
        unfold resource_memory in Zb. rewrite Zb. exact Rb.
      * intros j; split; [intros H; right; apply Rk in H; destruct H as [H |H]; [exact H |exfalso; exact (If j H)] |].
        intros [[] |H]; apply Rk; left; exact H.
    + intros j; split.
      * intros H; apply Rm in H; destruct H as [H |H]; [right; exact H |left; right; exact H].
      * intros [[-> |H] |H]; apply Rm; auto.
  - exists cell, ri; split; [exact Hsa |split].
    + eapply writer_points_to_from_shape; [reflexivity |exact Ho |reflexivity |reflexivity |intros j [] |reflexivity].
    + apply (assertion_derivation_sound _ _ _ (drained_release active (EVar (fresh (A.fv I))) I)).
      apply (proj1 (future_satisfies_agrees _ _ I _ _ (Hsame (Z.pos o) I (fresh_not_in _)) ri)), Hi.
  - change (write_atom active (Z.pos flag) (update s (fresh (A.fv I)) (Z.pos o) (fresh (A.fv I))) 0%Z (proj1_sig z)).
    rewrite update_same; split; [exact Ho |right]. split; [exact Zh |split; [exact Zb |split; [exact Zf |exact Zm]]].
Qed.
