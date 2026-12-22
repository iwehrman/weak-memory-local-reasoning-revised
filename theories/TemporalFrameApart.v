From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations OrderedBuffers Separation
  StableCompatibility RepairedSeparation RepairedFlushing GeneralizedFlushing FrameDecomposition
  OperationalSemantics ProgramSteps Assertions Specifications AssertionSemantics PersistentAssertions
  PrivateOwnership SpatialExchange TemporalSafety InvariantFragment OwnedSafety OwnedResources OwnedFraming
  OwnedShareOverlapResources OwnedHeapResources CommandGuards OwnedOverlapProjection.
Import ListNotations.

(** [address_apart R J]: at any stack, a model of R and a model of J occupy
    different addresses. A pool released by [unlock] is a model of J, so it
    cannot collide with a temporal frame that is apart from J. *)
Definition address_apart active R J := forall s (a b : resource active),
  persistent_models active s a R -> persistent_models active s b J ->
  BufferRelations.disjoint (memory_domain (resource_memory active a)) (memory_domain (resource_memory active b)).

(** project_step with the unlock case included. *)
Lemma project_step_any active f action c initial next final :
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

Lemma overlap_of_disjoint active J s local pool frame whole phase :
  owned_environment active DisjointMode J s local pool frame whole phase ->
  owned_environment active OverlapMode J s local pool frame whole phase.
Proof. intros [A B C D E]; constructor; try assumption; exact I. Qed.

Theorem temporal_frame_apart_safe active J n c s local post retained big R :
  invariant_fragment J -> address_apart active R J ->
  owned_safe active J n c s local post ->
  frame_variable_condition c R ->
  persistent_models active s retained R ->
  repaired_temporal active (proj1_sig retained) (proj1_sig local) (proj1_sig big) ->
  owned_safe active J n c s big (A.Temporal R post).
Proof.
  intros HJ Hap. revert c s local retained big. induction n;
    intros c s local retained big Hsafe Hvars HR Hinner; [exact I |].
  intros later Hfuture.
  destruct (resource_temporal_future_split _ _ _ _ _ Hfuture Hinner)
    as (retained0 & local0 & HRf & HPf & Hinner0).
  assert (HR0 : persistent_models active s retained0 R).
  { eapply persistent_assertion_flushing_closed; eassumption. }
  pose proof (owned_safe_future _ _ _ _ _ _ _ _ _ HPf Hsafe) as Hsafe0.
  pose proof (repaired_temporal_in_spatiotemporal active _ _ _ Hinner0) as Hrep0.
  split.
  { intros Hdone; exists retained0, local0; split; [exact Hinner0 |].
    split; [exact HR0 |eapply owned_safe_terminal; eassumption]. }
  intros pool frame whole phase Henv.
  pose proof (overlap_of_disjoint _ _ _ _ _ _ _ _ Henv) as Hov.
  destruct (owned_environment_unframe _ OverlapMode _ _ _ _ _ _ _ _ _ Hrep0 I Hov)
    as (grouped & Hgroup & Hsmall).
  destruct (project_environment _ _ _ _ _ _ _ _ Hsmall) as (Compat & small & E & Rp).
  assert (Nab : ~ abort active c (State s small)).
  { eapply owned_safe_no_abort; eassumption. }
  split.
  { intro A. apply Nab. exact (project_abort _ _ _ _ A _ Rp). }
  intros action next t whole' Hstep.
  destruct (project_step_any _ _ _ _ _ _ _ Hstep _ Rp Nab) as (small' & P & Rp').
  destruct (owned_safe_program_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsafe0 E P)
    as (local' & pool' & phase' & E' & Hupd & Hsafe').
  assert (Hagrees : agrees (A.fv R) s t).
  { intros x Hfv; apply (step_preserves_unmodified _ _ _ _ _ (program_step_erases _ _ _ _ _ _ Hstep) x).
    intros Hmod; exact (Hvars x Hmod Hfv). }
  assert (HRt : persistent_models active t retained0 R).
  { apply (proj1 (future_satisfies_agrees _ _ R s t Hagrees retained0)), HR0. }
  assert (Compat' : spatial_compatible pool' (release (resource_memory active grouped))).
  { split; [|intros i _ K; exact K].
    intros x Hp Hg.
    apply (resource_repaired_domain _ _ _ _ Hgroup x) in Hg. destruct Hg as [Hf |Hr].
    - destruct (owned_footprint _ _ _ _ _ _ _ _ Hupd x (or_introl Hp)) as [Hp0 |Hl].
      + destruct (owned_composition _ _ _ _ _ _ _ _ _ Henv) as (comb & Hc & [[Hd _] _]).
        apply (Hd x Hp0), (resource_repaired_domain _ _ _ _ Hc x); left; exact Hf.
      + apply (owned_mode _ _ _ _ _ _ _ _ _ Henv x Hf).
        apply (resource_repaired_domain _ _ _ _ Hrep0 x); right; exact Hl.
    - pose proof (owned_pool_status _ _ _ _ _ _ _ _ _ E') as St. destruct phase'.
      + destruct St as [_ (r & Er & Hr')]. apply (Hap t retained0 r HRt Hr' x Hr).
        unfold resource_memory. rewrite Er. exact Hp.
      + destruct St as [_ ->]. exact (token_domain empty_memory x Hp). }
  pose proof (restore_environment _ _ _ _ _ _ _ _ _ Compat' E' Rp') as Hsmall'.
  destruct (owned_environment_reframe _ OverlapMode _ _ _ _ _ _ _ _ _ Hgroup I Hsmall')
    as (big' & Hrep' & Hov').
  assert (Hinner' : repaired_temporal active (proj1_sig retained0) (proj1_sig local') (proj1_sig big')).
  { exact (owned_temporal_reconstruction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      HJ Hinner0 Hrep' Hov Hov' Hsmall Hsmall' Hupd Hstep). }
  pose proof (owned_update_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hgroup Hrep0 Hrep' Hsmall Hupd) as Hupd'.
  exists big', pool', phase'. split; [|split; [exact Hupd' |]].
  - destruct Hov' as [A B C _ F]. constructor; try assumption.
    intros x Hf Hb.
    destruct (owned_footprint _ _ _ _ _ _ _ _ Hupd' x (or_intror Hb)) as [Hp0 |Hl].
    + destruct (owned_composition _ _ _ _ _ _ _ _ _ Henv) as (comb & Hc & [[Hd _] _]).
      apply (Hd x Hp0), (resource_repaired_domain _ _ _ _ Hc x); left; exact Hf.
    + exact (owned_mode _ _ _ _ _ _ _ _ _ Henv x Hf Hl).
  - eapply IHn; [exact Hsafe' | |exact HRt |exact Hinner'].
    intros x Hmod Hfv; apply (Hvars x); [|exact Hfv].
    eapply step_modifies_subset; [exact (program_step_erases _ _ _ _ _ _ Hstep) |exact Hmod].
Qed.

(** Temporal framing across ANY command, releases included. *)
Theorem temporal_frame_apart active J P c Q R :
  invariant_fragment J -> address_apart active R J -> frame_variable_condition c R ->
  owned_valid active J P c Q ->
  owned_valid active J (A.Temporal R P) c (A.Temporal R Q).
Proof.
  intros HJ Hap Hv V s big (r & l & T & HR & HP) n.
  exact (temporal_frame_apart_safe active J n c s l Q r big R HJ Hap (V s l HP n) Hv HR T).
Qed.

(** The side condition of [frame-tm]. Neither case contains the other. *)
Definition temporal_frame_condition active c R J := unlock_free c \/ address_apart active R J.

Theorem temporal_frame_valid active J P c Q R :
  invariant_fragment J -> temporal_frame_condition active c R J -> frame_variable_condition c R ->
  owned_valid active J P c Q ->
  owned_valid active J (A.Temporal R P) c (A.Temporal R Q).
Proof.
  intros HJ [F |A] Hv V.
  - apply owned_valid_temporal_frame_unlock_free; assumption.
  - apply temporal_frame_apart; assumption.
Qed.
