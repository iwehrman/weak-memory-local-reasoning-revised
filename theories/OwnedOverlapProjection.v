From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations OrderedBuffers Separation
  StableCompatibility RepairedSeparation RepairedFlushing GeneralizedFlushing FrameDecomposition
  OperationalSemantics ProgramSteps Assertions Specifications AssertionSemantics PersistentAssertions
  PrivateOwnership SpatialExchange TemporalSafety InvariantFragment OwnedSafety OwnedResources OwnedFraming
  OwnedShareOverlapResources OwnedHeapResources CommandGuards.
Import ListNotations.

(** An external frame can mask a fault. Test safety with only its blocked
    processors present, keeping the pool and the local resource unchanged.
    [release f] is just the data part of f here, not an execution step. *)
Definition token_only f := Memory empty_heap empty_buffers (blocked f).

Definition token_frame active (f : resource active) : resource active.
Proof.
  refine (exist _ (Generalized (token_only (resource_memory active f)) no_blocked) _).
  split; [split; [exact (proj1 (proj1 (proj2_sig f))) |intros; reflexivity] |].
  split; [intros i H; contradiction |intros; reflexivity].
Defined.

Lemma token_domain f x : ~ memory_domain (token_only f) x.
Proof. intros [[v H] |[i [v H]]]; [discriminate |contradiction]. Qed.

Lemma frame_partition active f : memory_repaired active (release f) (token_only f) f.
Proof.
  apply memory_spatial_in_repaired. split.
  - split; [intros x _; apply token_domain |intros i H; contradiction].
  - split; [intro x; reflexivity |]. split.
    + intro i. change (interleaves (buffers f i) [] (buffers f i)).
      exact (proj1 (proj2 (proj2 (proj1 (spatial_empty_right (Generalized f no_blocked))))) i).
    + intro i; cbn; unfold no_blocked; tauto.
Qed.

Lemma project_status active J s pool f small whole phase :
  memory_repaired active (release f) small whole ->
  (pool_status active J s pool whole phase <-> pool_status active J s pool small phase).
Proof.
  intros [_ [_ [_ K]]]. cbn in K; unfold no_blocked in K.
  destruct phase; cbn [pool_status]; unfold lock_free,lock_held; firstorder.
Qed.

Lemma project_environment active J s local pool frame whole phase :
  owned_environment active OverlapMode J s local pool frame whole phase ->
  let f := resource_memory active frame in
  spatial_compatible pool (release f) /\
  exists small, owned_environment active DisjointMode J s local pool
    (token_frame active frame) small phase /\ memory_repaired active (release f) small whole.
Proof.
  intros [W _ (combined & [I _] & O) _ Status] f.
  pose proof (frame_partition active f) as Part.
  split.
  - exact (proj1 (repaired_spatial_parts _ _ _ _ _ Part
      (proj1 (repaired_spatial_parts _ _ _ _ _ I (proj1 O))))).
  - destruct (proj2 (memory_repaired_associative active (release f) (token_only f)
      (resource_memory active local) (resource_memory active combined))
      (ex_intro _ f (conj Part I))) as (x & Hx & Hdata).
    destruct (share_pool_reassociate _ _ _ _ _ _ Hdata O) as (small & Outer & R).
    exists small; split; [|exact R].
    destruct (repaired_pool_environment active J s local pool (token_frame active frame)
      small phase W (ex_intro _ x (conj Hx Outer))
      (proj1 (project_status _ _ _ _ _ _ _ _ R) Status)).
    constructor; try assumption. intros a D _; exact (token_domain _ _ D).
Qed.

Lemma restore_partition active f local x combined :
  memory_repaired active (token_only f) local x ->
  memory_repaired active (release f) x combined ->
  memory_repaired active f local combined.
Proof.
  intros [[K _] [H [B L]]] [[_ [D E]] [U [V W]]].
  assert (Heap : forall a, shared_heap x a = shared_heap local a).
  { intro a; rewrite H; unfold heap_override; destruct (shared_heap local a); reflexivity. }
  assert (Buf : forall i, buffers x i = buffers local i).
  { intro i; apply interleaves_nil_left,ordered_interleaves,B. }
  split.
  - split; [exact K |]. split.
    + intros i Hi a Ha [v Hv]. apply (D i Hi a Ha). exists v. rewrite Heap; exact Hv.
    + intros i j Hi Hj N a Ha [v Hv]. apply (E i j Hi Hj N a Ha). exists v. rewrite Buf; exact Hv.
  - split; [intro a; rewrite U; unfold heap_override; rewrite Heap; reflexivity |].
    split; [intro i; rewrite <- Buf; apply V |].
    intro i; rewrite W,L; cbn; unfold no_blocked; tauto.
Qed.

Lemma restore_environment active J s local pool frame small whole phase :
  let f := resource_memory active frame in
  spatial_compatible pool (release f) ->
  owned_environment active DisjointMode J s local pool (token_frame active frame) small phase ->
  memory_repaired active (release f) small whole ->
  owned_environment active OverlapMode J s local pool frame whole phase.
Proof.
  intros f Compat [W _ (x & [I _] & O) _ Status] R.
  apply repaired_pool_environment; [exact W | |exact (proj2 (project_status _ _ _ _ _ _ _ _ R) Status)].
  destruct (proj1 (memory_repaired_associative active (release f) pool (resource_memory active x) whole)
    (ex_intro _ small (conj (memory_spatial_in_repaired active _ _ _ O) R))) as (y & A & B).
  assert (Comm : memory_spatial pool (release f) y).
  { apply memory_spatial_comm. split; [|exact (repaired_merge_interleaves active _ _ _ A)].
    destruct Compat as [D K]; split; intros a H G; [apply (D a) |apply (K a)]; assumption. }
  destruct (proj2 (memory_repaired_associative active pool (release f) (resource_memory active x) whole)
    (ex_intro _ y (conj (memory_spatial_in_repaired active _ _ _ Comm) B))) as (z & C & P).
  exists z. split; [exact (restore_partition _ _ _ _ _ I C) |].
  split; [|exact (repaired_merge_interleaves active _ _ _ P)].
  apply (proj2 (compatible_merge_right _ _ _ _ (repaired_merge_interleaves active _ _ _ C))).
  exact (conj Compat (proj1 O)).
Qed.

Lemma project_blocked active f small whole :
  memory_repaired active (release f) small whole ->
  forall i, blocked whole i <-> blocked small i.
Proof. intros [_ [_ [_ K]]] i; rewrite K; cbn; unfold no_blocked; tauto. Qed.

Lemma project_empty active f small whole :
  memory_repaired active f small whole ->
  forall i, buffers whole i = [] -> buffers small i = [].
Proof.
  intros [_ [_ [B _]]] i E. pose proof (ordered_interleaves _ _ _ (B i)) as H.
  rewrite E in H. inversion H; reflexivity.
Qed.

Lemma project_read active f small whole i a v :
  active i -> memory_repaired active f small whole ->
  local_read small i a = Some v -> local_read whole i a = Some v.
Proof. destruct a; intros; try discriminate; eapply repaired_read_right; eassumption. Qed.

Lemma project_missing active f small whole i a :
  active i -> memory_repaired active f small whole ->
  local_read whole i a = None -> local_read small i a = None.
Proof.
  intros Hi R E. destruct (local_read small i a) eqn:U; [|reflexivity].
  rewrite (project_read _ _ _ _ _ _ _ Hi R U) in E; discriminate.
Qed.

Lemma project_abort active f c initial :
  abort active c initial -> forall small,
  memory_repaired active (release f) small (memory_state initial) ->
  abort active c (State (registers initial) small).
Proof.
  induction 1; intros small R; cbn in *.
  - eapply CommandAbort; [exact H |]. inversion H0; subst; constructor; try assumption.
    + intro K. apply (proj2 (project_blocked _ _ _ _ R i)) in K. contradiction.
    + eapply project_missing; eassumption.
    + eapply project_missing; eassumption.
  - apply SeqAbort,IHabort,R.
  - apply ParallelLeftAbort,IHabort,R.
  - apply ParallelRightAbort,IHabort,R.
Qed.

Lemma project_acquire active f small whole i :
  memory_repaired active (release f) small whole ->
  memory_repaired active (release f) (acquire active small i) (acquire active whole i).
Proof.
  intros [[_ S] [H [B K]]]. split; [split; [intros j A; contradiction |exact S] |].
  split; [exact H |]. split; [exact B |]. intro j; cbn; unfold no_blocked; tauto.
Qed.

Lemma unlock_free_step active action c initial next final :
  program_step active action c initial next final -> unlock_free c ->
  unlock_free next /\ (forall i, action <> ReleaseAction i).
Proof.
  induction 1; cbn [unlock_free halt Concurrent.skip]; intros F.
  { inversion H0; subst; cbn [unlock_free] in F; try contradiction; split; try exact I; intros; discriminate. }
  all: try specialize (IHprogram_step ltac:(tauto)); intuition discriminate.
Qed.

(** The small state need not execute every step of the large state in
    general. Safety in the small state rules out reads supplied only by
    the external data. Waiting at fences and acquires is harmless, and a
    release projects too: only putting the data back needs care there. *)
Lemma project_step active f action c initial next final :
  program_step active action c initial next final ->
  forall small, memory_repaired active (release f) small (memory_state initial) ->
  ~ abort active c (State (registers initial) small) ->
  exists small', program_step active action c (State (registers initial) small)
    next (State (registers final) small') /\
    memory_repaired active (release f) small' (memory_state final).
Proof.
  induction 1; intros small R N; cbn [memory_state registers] in *.
  - inversion H0; subst; cbn [registers memory_state] in *.
    8: { exists (release small); split.
      - eapply ProgramPrimitive; [exact H |]. constructor;
          [assumption |eapply project_empty; eassumption |].
        match goal with A : lock_held _ _ _ |- _ => destruct A as [Hi K] end.
        split; [exact Hi |]. intro j. rewrite <- (project_blocked _ _ _ _ R j). apply K.
      - destruct R as [[_ S] [Hh [Hb K]]].
        split; [split; [intros j A; contradiction |exact S] |].
        split; [exact Hh |]. split; [exact Hb |]. intro j; cbn; unfold no_blocked; tauto. }
    + exists small; split; [eapply ProgramPrimitive; [exact H |constructor; assumption] |exact R].
    + exists small; split; [eapply ProgramPrimitive; [exact H |constructor; assumption] |exact R].
    + exists small; split; [eapply ProgramPrimitive; [exact H |constructor; assumption] |exact R].
    + assert (U : ~ blocked small i).
      { intro K; apply (proj2 (project_blocked _ _ _ _ R i)) in K; contradiction. }
      destruct (local_read small i (eval_expr s address)) as [v'|] eqn:L.
      * assert (E : v' = v) by (pose proof (project_read active _ _ _ i _ _ ltac:(assumption) R L); congruence).
        subst v'. exists small; split; [eapply ProgramPrimitive; [exact H |constructor; assumption] |exact R].
      * exfalso. apply N. eapply CommandAbort; [exact H |constructor; assumption].
    + destruct (local_read small i (Z.pos loc)) as [v'|] eqn:L.
      * exists (enqueue small i loc (eval_expr s rhs)); split.
        -- eapply ProgramPrimitive; [exact H |eapply PrimitiveStore; eassumption].
        -- eapply repaired_enqueue_read_right; eassumption.
      * exfalso. apply N. eapply CommandAbort; [exact H |]. constructor; [assumption |].
        match goal with E : eval_expr s address = _ |- _ => rewrite E; exact L end.
    + exists small. split; [|exact R]. eapply ProgramPrimitive; [exact H |].
      constructor; [assumption |eapply project_empty; eassumption].
    + exists (acquire active small i); split; [|apply project_acquire,R].
      eapply ProgramPrimitive; [exact H |]. constructor; [assumption |eapply project_empty; eassumption |].
      intros j K. apply (proj2 (project_blocked _ _ _ _ R j)) in K.
      match goal with A : lock_free _ |- _ => exact (A j K) end.
  - destruct (IHprogram_step small R (fun A => N (SeqAbort _ _ _ _ A))) as (m & S & M).
    exists m; split; [apply ProgramSeq,S |exact M].
  - exists small; split; [constructor |exact R].
  - exists small; split; [apply ProgramChoiceLeft |exact R].
  - exists small; split; [apply ProgramChoiceRight |exact R].
  - exists small; split; [constructor |exact R].
  - destruct (IHprogram_step small R (fun A => N (ParallelLeftAbort _ _ _ _ A))) as (m & S & M).
    exists m; split; [apply ProgramParallelLeft,S |exact M].
  - destruct (IHprogram_step small R (fun A => N (ParallelRightAbort _ _ _ _ A))) as (m & S & M).
    exists m; split; [apply ProgramParallelRight,S |exact M].
  - exists small; split; [apply ProgramParallelLeftDone |exact R].
  - exists small; split; [apply ProgramParallelRightDone |exact R].
Qed.

(** An acquire empties the pool. Only a release could create new pool
    addresses conflicting with data that was projected away. *)
Lemma pool_compatible_after active action phase phase' local pool local' pool' f :
  (forall i, action <> ReleaseAction i) ->
  owned_update active action phase phase' local pool local' pool' ->
  spatial_compatible pool f -> spatial_compatible pool' f.
Proof.
  intros Free [Transfer _ _] C. destruct action; cbn [action_transfer] in Transfer.
  - rewrite (proj1 (proj2 Transfer)); exact C.
  - rewrite (proj1 (proj2 Transfer)); exact C.
  - rewrite (proj1 (proj2 (proj2 Transfer))). split.
    + intros x D; exact (False_ind _ (token_domain empty_memory x D)).
    + intros i H; contradiction.
  - exfalso; eapply Free; reflexivity.
Qed.

Definition overlap_safe active := safe_in active OverlapMode.
Definition overlap_valid active := valid_in active OverlapMode.

Theorem owned_safe_disjoint_overlap active J n c s local post :
  unlock_free c ->
  owned_safe active J n c s local post ->
  overlap_safe active J n c s local post.
Proof.
  revert c s local. induction n; intros c s local F Safe; [exact I |].
  intros later Future. destruct (Safe later Future) as [Done Run]. split; [exact Done |].
  intros pool frame whole phase Env.
  destruct (project_environment _ _ _ _ _ _ _ _ Env) as (Compat & small & E & R).
  destruct (Run _ _ _ _ E) as [N Step]. split.
  - intro A. apply N. exact (project_abort _ _ _ _ A _ R).
  - intros action next t whole' S.
    destruct (unlock_free_step _ _ _ _ _ _ S F) as [F' NR].
    destruct (project_step _ _ _ _ _ _ _ S _ R N) as (small' & P & R').
    destruct (Step _ _ _ _ P) as (local' & pool' & phase' & E' & U & Safe').
    exists local',pool',phase'. split.
    + exact (restore_environment _ _ _ _ _ _ _ _ _
        (pool_compatible_after _ _ _ _ _ _ _ _ _ NR U Compat) E' R').
    + split; [exact U |apply IHn; assumption].
Qed.

Corollary owned_valid_disjoint_overlap active J P c Q :
  unlock_free c -> owned_valid active J P c Q ->
  overlap_valid active J P c Q.
Proof. intros F V s r H n; apply owned_safe_disjoint_overlap; [exact F |apply V,H]. Qed.

Corollary owned_valid_temporal_frame_unlock_free active J P c Q R :
  invariant_fragment J -> unlock_free c -> frame_variable_condition c R ->
  owned_valid active J P c Q ->
  owned_valid active J (A.Temporal R P) c (A.Temporal R Q).
Proof.
  intros H F V Valid. apply owned_valid_overlap_disjoint,owned_temporal_frame_valid;
    [exact H |apply owned_valid_disjoint_overlap; assumption |exact V].
Qed.
