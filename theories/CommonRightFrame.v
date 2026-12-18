From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations OrderedBuffers Separation
  StableCompatibility RepairedSeparation GeneralizedFlushing FrameDecomposition ResidualUniqueness
  OperationalSemantics ProgramSteps Assertions AssertionSemantics ConcreteAssertions
  PersistentAssertions Safety RepairedSafety Specifications HeapRules LockRules OwnershipProtocol
  OwnershipHeap PrivateOwnership SpatialExchange TemporalSafety InvariantFragment
  OwnedSafety OwnedAdequacy OwnedResources OwnedFraming OwnedCommonSplit RegionalResources OwnedHeapResources OwnedHeap.
Import ListNotations.

Module C := Concurrent.

Fixpoint store_free (c : C.command) : Prop :=
  match c with
  | C.Prim (C.Common (Sequential.Store _ _)) _ => False
  | C.Prim _ _ => True
  | C.Seq p q | C.Choice p q | C.Parallel p q => store_free p /\ store_free q
  | C.Loop p => store_free p
  end.

Lemma store_free_step active action c initial next final :
  program_step active action c initial next final -> store_free c ->
  store_free next /\ forall i, buffers (memory_state final) i = buffers (memory_state initial) i.
Proof.
  induction 1; cbn [store_free halt C.skip]; intros F.
  { inversion H0; subst; cbn [store_free] in F; contradiction || (split; [exact I |intro; reflexivity]). }
  all: try specialize (IHprogram_step ltac:(tauto)); intuition.
Qed.

Lemma fixed_frame_buffers active mode J s t local local' pool pool' frame whole whole' phase phase' :
  invariant_fragment J ->
  owned_environment active mode J s local pool frame whole phase ->
  owned_environment active mode J t local' pool' frame whole' phase' ->
  (forall i, buffers whole' i = buffers whole i) ->
  forall i, buffers (resource_memory active local') i = buffers (resource_memory active local) i.
Proof.
  intros H A B E i.
  pose proof (owned_environment_buffer_merge _ _ _ _ _ _ _ _ _ H B i) as M.
  rewrite E in M. exact (ordered_residual_unique _ _ _ M _
    (owned_environment_buffer_merge _ _ _ _ _ _ _ _ _ H A i)).
Qed.

Lemma preserve_right_order active (u u' v w w' : resource active) :
  repaired_temporal active (proj1_sig u) (proj1_sig v) (proj1_sig w) ->
  spatial (proj1_sig u') (proj1_sig v) (proj1_sig w') ->
  (forall i, buffers (resource_memory active u') i = buffers (resource_memory active u) i) ->
  (forall i, buffers (resource_memory active w') i = buffers (resource_memory active w) i) ->
  repaired_temporal active (proj1_sig u') (proj1_sig v) (proj1_sig w').
Proof.
  unfold resource_memory. intros [_ [[_ [_ [B _]]] [M _]]] [[S [H [_ K]]] L] E F.
  split; [apply spatial_compatible_stable,S |]. split.
  - split; [apply spatial_compatible_temporal,S |]. split; [exact H |]. split; [|exact K].
    intro i; rewrite F,E; apply B.
  - split; [|exact L]. intros i Hi; rewrite E; apply M,Hi.
Qed.

Theorem owned_common_frame_post_right active mode invariant n command s local
    post retained big frame_assertion finish :
  (forall t u v r, spatial (proj1_sig u) (proj1_sig v) (proj1_sig r) ->
    repaired_temporal active (proj1_sig v) (proj1_sig u) (proj1_sig r) ->
    persistent_models active t u frame_assertion -> persistent_models active t v post -> persistent_models active t r finish) ->
  invariant_fragment invariant -> store_free command ->
  safe_in active mode invariant n command s local post ->
  frame_variable_condition command frame_assertion ->
  persistent_models active s retained frame_assertion ->
  spatial (proj1_sig retained) (proj1_sig local) (proj1_sig big) ->
  repaired_temporal active (proj1_sig local) (proj1_sig retained) (proj1_sig big) ->
  safe_in active mode invariant n command s big finish.
Proof.
  intros Hfinish Hfragment; revert command s local retained big; induction n;
    intros command s local retained big F Hsafe Hvariables HR Hsp Htm; [exact I |].
  intros later Hfuture.
  apply spatial_comm in Hsp.
  destruct (resource_common_future_split _ _ _ _ _ Hfuture Hsp Htm)
    as (local0 & retained0 & HPfuture & HRfuture & Hsp0 & Htm0).
  apply spatial_comm in Hsp0.
  assert (HR0 : persistent_models active s retained0 frame_assertion).
  { eapply persistent_assertion_flushing_closed; eassumption. }
  pose proof (owned_safe_future _ _ _ _ _ _ _ _ _ HPfuture Hsafe) as Hsafe0.
  pose proof (spatial_in_repaired active _ _ _ Hsp0) as Hrepair0.
  split.
  - intros Hdone.
    assert (HQ : persistent_models active s local0 post) by
      (eapply owned_safe_terminal; eassumption).
    exact (Hfinish s retained0 local0 later Hsp0 Htm0 HR0 HQ).
  - intros pool frame whole phase Henv.
    assert (HRP : mode_compatible active mode retained0 local0).
    { destruct mode; [exact I |exact (proj1 (proj1 (proj1 Hsp0)))]. }
    destruct (owned_environment_unframe _ _ _ _ _ _ _ _ _ _ _ Hrepair0 HRP Henv)
      as (grouped & Hgroup & Hsmall).
    split; [eapply owned_safe_no_abort; eassumption |].
    intros action next t whole' Hstep.
    destruct (owned_safe_program_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsafe0 Hsmall Hstep)
      as (local' & pool' & phase' & Hsmall' & Hupdate & Hsafe').
    pose proof (proj1 (owned_mode_parts _ _ _ _ _ _ Hrepair0
      (owned_mode _ _ _ _ _ _ _ _ _ Henv))) as HFR.
    destruct (owned_environment_reframe _ _ _ _ _ _ _ _ _ _ _ Hgroup HFR Hsmall')
      as (big' & Hrepair' & Henv').
    destruct (store_free_step _ _ _ _ _ _ Hstep F) as [F' E].
    assert (Hsp' : spatial (proj1_sig retained0) (proj1_sig local') (proj1_sig big')).
    { eapply owned_spatial_reconstruction; eassumption. }
    pose proof (preserve_right_order _ _ local' _ _ big' Htm0 (spatial_comm _ _ _ Hsp')
      (fixed_frame_buffers _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfragment Hsmall Hsmall' E)
      (fixed_frame_buffers _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfragment Henv Henv' E)) as Htm'.
    exists big',pool',phase'; split; [exact Henv' |]. split.
    + exact (owned_update_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hgroup Hrepair0 Hrepair' Hsmall Hupdate).
    + eapply IHn; [exact F' |exact Hsafe' | | |exact Hsp' |exact Htm'].
      * intros x Hmod Hfv; apply (Hvariables x); [|exact Hfv].
        eapply step_modifies_subset; [exact (program_step_erases _ _ _ _ _ _ Hstep) |exact Hmod].
      * assert (Hagrees : agrees (A.fv frame_assertion) s t).
        { intros x Hfv; apply (step_preserves_unmodified _ _ _ _ _ (program_step_erases _ _ _ _ _ _ Hstep) x).
          intros Hmod; exact (Hvariables x Hmod Hfv). }
        apply (proj1 (future_satisfies_agrees _ _ frame_assertion s t Hagrees retained0)),HR0.
Qed.

Theorem common_frame_right active mode J R P c Q :
  invariant_fragment J -> store_free c -> frame_variable_condition c R ->
  valid_in active mode J P c Q ->
  valid_in active mode J (A.Strong P R) c (A.Strong Q R).
Proof.
  intros HJ F V H s r (u & v & [S T] & A & B) n.
  eapply owned_common_frame_post_right with (retained := v) (local := u)
    (frame_assertion := R) (post := Q);
    [|exact HJ |exact F |apply H,A |exact V |exact B |apply spatial_comm,S |exact T].
  intros t a b out X Y L M. exists b,a. split; [split; [apply spatial_comm,X |exact Y] |auto].
Qed.

Section Loads.
Variable active : processor_domain.
Variable mode : ownership_mode.
Variable J : A.assertion.

Theorem small_load e v i x :
  ~ In x (A.fv J) -> ~ In x (expr_fv e ++ expr_fv i ++ expr_fv v) ->
  valid_in active mode J (A.LeadsTo e i v) (C.Prim (C.Common (Sequential.Load x e)) i)
    (A.And (A.LeadsTo e i v) (A.Pure (BEq (EVar x) v))).
Proof.
  intros H X; repeat rewrite in_app_iff in X.
  apply owned_load_from_read; [exact H |cbn [A.fv]; repeat rewrite in_app_iff; tauto |tauto |].
  intros s r P actor E.
  destruct (spatial_write_access _ _ _ _ _ _ _ _ (persistent_spatial_emp_right _ _ _ _ P) E)
    as (l & L & V & _). exists l; auto.
Qed.

Lemma extend_small_load p e v i x tail :
  invariant_fragment J -> ~ In x (A.fv tail) ->
  valid_in active mode J p (C.Prim (C.Common (Sequential.Load x e)) i)
    (A.And p (A.Pure (BEq (EVar x) v))) ->
  valid_in active mode J (A.Strong p tail) (C.Prim (C.Common (Sequential.Load x e)) i)
    (A.And (A.Strong p tail) (A.Pure (BEq (EVar x) v))).
Proof.
  intros H X Small s r (a & b & [S T] & A & B) n.
  eapply owned_common_frame_post_right with (retained := b) (local := a)
    (frame_assertion := tail) (post := (A.And p (A.Pure (BEq (EVar x) v))));
    [|exact H |exact I |apply Small,A | |exact B |apply spatial_comm,S |exact T].
  - intros t u w out U V L [M E]. split; [|exact E].
    exists w,u. split; [split; [apply spatial_comm,U |exact V] |auto].
  - intros y [E|F]; [subst; exact X |contradiction].
Qed.

Theorem tailed_load_from_small e v i tail x :
  invariant_fragment J -> ~ In x (A.fv J) ->
  ~ In x (expr_fv e ++ expr_fv i ++ expr_fv v ++ A.fv tail) ->
  valid_in active mode J (A.Strong (A.LeadsTo e i v) tail)
    (C.Prim (C.Common (Sequential.Load x e)) i) (A.And (A.Strong (A.LeadsTo e i v) tail) (A.Pure (BEq (EVar x) v))).
Proof.
  intros H Hj X; repeat rewrite in_app_iff in X.
  apply extend_small_load; [exact H |tauto |].
  apply small_load; [exact Hj |repeat rewrite in_app_iff; tauto].
Qed.

Theorem tailed_load_any_from_small e v i tail x :
  invariant_fragment J -> ~ In x (A.fv J) -> ~ In x (expr_fv e ++ expr_fv v ++ A.fv tail) ->
  valid_in active mode J (A.Strong (writer_points_to e v) tail)
    (C.Prim (C.Common (Sequential.Load x e)) i) (A.And (A.Strong (writer_points_to e v) tail) (A.Pure (BEq (EVar x) v))).
Proof.
  intros H Hj X; repeat rewrite in_app_iff in X.
  apply extend_small_load; [exact H |tauto |].
  apply owned_load_cell_valid; [exact Hj |rewrite in_app_iff; tauto].
Qed.
End Loads.
