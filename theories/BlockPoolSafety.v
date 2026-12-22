From Stdlib Require Import List Arith ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation GeneralizedFlushing FrameDecomposition OperationalSemantics ProgramSteps
  Assertions AssertionSemantics PersistentAssertions PersistentRules Specifications Safety TemporalSafety
  InvariantFragment OwnedSafety OwnedInterference BufferedPoolCandidate BufferedPoolResources
  BufferedPoolRules BufferedPoolInterference AtomicBlocks.
Import ListNotations.

(** The buffered-pool judgment over programs with atomic blocks. The
    resources, the shared invariant and the mark budget are those of
    BufferedPoolCandidate; only the program transitions change. *)
Fixpoint block_safe active invariant n command s (local : resource active) post : Prop :=
  match n with
  | O => True
  | S remaining => forall later, resource_future active local later ->
      (terminal command -> persistent_models active s later post) /\
      forall pool frame whole, buffered_environment active DisjointMode invariant s later pool frame whole ->
        ~ block_abort active command (State s whole) /\
        (forall action next t whole',
          block_step active action command (State s whole) next (State t whole') ->
          exists local' pool',
            buffered_environment active DisjointMode invariant t local' pool' frame whole' /\
            buffered_update active action later pool local' pool' /\
            block_safe active invariant remaining next t local' post) /\
        (forall actor whole', flush_at active actor whole whole' ->
          exists local' frame' pool',
            buffered_flush_update active actor later frame pool local' frame' pool' /\
            buffered_environment active DisjointMode invariant s local' pool' frame' whole' /\
            block_safe active invariant remaining command s local' post)
  end.

Definition block_valid active invariant pre command post : Prop :=
  structured command /\ forall s local, persistent_models active s local pre ->
    forall n, block_safe active invariant n command s local post.

Lemma block_skip_impossible active action annotation a next b :
  ~ block_step active action (C.skip annotation) a next b.
Proof. intros H; inversion H; subst; match goal with H : primitive_step _ _ _ _ _ |- _ => inversion H end. Qed.

Lemma lock_not_structured annotation : ~ structured (C.Prim C.Lock annotation).
Proof. intros H; inversion H. Qed.

Theorem block_step_stack_agrees active action c a c' b : block_step active action c a c' b ->
  forall variables s, incl (C.fv c) variables -> agrees variables s (registers a) ->
  exists t, block_step active action c (State s (memory_state a)) c' (State t (memory_state b)) /\
    agrees variables t (registers b).
Proof.
  induction 1; intros variables other HV Hagree; cbn [C.fv] in HV;
    try (exists other; split; [constructor |exact Hagree]);
    try (destruct (IHblock_step variables other) as (t & Ht & Ha); [intros x Hx; apply HV, in_or_app; auto |exact Hagree |];
      exists t; split; [constructor; exact Ht |exact Ha]).
  - destruct (primitive_step_stack_agrees _ _ _ _ _ H0 variables other
      ltac:(intros x Hx; apply HV, in_or_app; auto) Hagree) as (t & Ht & Ha).
    exists t; split; [|exact Ha]. eapply BlockPrimitive; [|exact Ht].
    rewrite <- H; apply eval_expr_agrees; intros x Hx; apply Hagree, HV, in_or_app; auto.
  - destruct H as (Hi & Hb & Hf & annotation & u & h & Hrun & Hs & Hh & Hbuf & Hf').
    destruct (solo_steps_sees variables _ _ _ _ (Solo other (shared_heap m) []) Hrun) as ([u' h' b'] & Hrun' & Us & Uh & Ub).
    + intros x Hx; apply HV, (proj1 (block_mentions i body)), Hx.
    + split; [intros x Hx; symmetry; apply Hagree, Hx |auto].
    + cbn in Us, Uh, Ub; subst b'. exists u'; split.
      * constructor. split; [exact Hi |split; [exact Hb |split; [exact Hf |]]].
        exists annotation, u', h'; split; [exact Hrun' |]. split; [auto |].
        split; [intros l; rewrite Hh; apply Uh |auto].
      * intros x Hx; cbn; rewrite Hs; symmetry; apply Us, Hx.
Qed.

Theorem block_abort_stack_agrees active c a : block_abort active c a ->
  forall variables s, incl (C.fv c) variables -> agrees variables s (registers a) ->
  block_abort active c (State s (memory_state a)).
Proof.
  induction 1; intros variables other HV Hagree; cbn [C.fv] in HV.
  - eapply BlockPrimitiveAbort; [|exact (primitive_abort_stack_agrees _ _ _ _ H0 variables other
      ltac:(intros x Hx; apply HV, in_or_app; auto) Hagree)].
    rewrite <- H; apply eval_expr_agrees; intros x Hx; apply Hagree, HV, in_or_app; auto.
  - constructor. destruct H as (Hi & Hb & Hf & r & u & Hrun & Hbad).
    split; [exact Hi |split; [exact Hb |split; [exact Hf |]]].
    assert (HF : incl (C.fv body) variables) by (intros x Hx; apply HV, (proj1 (block_mentions i body)), Hx).
    destruct (solo_steps_sees variables _ _ _ _ (Solo other (shared_heap m) []) Hrun HF) as (u' & Hrun' & Hsees).
    + split; [intros x Hx; symmetry; apply Hagree, Hx |auto].
    + exists r, u'; split; [exact Hrun' |]. eapply solo_abort_sees; [exact Hbad | |exact Hsees].
      intros x Hx; apply HF, (proj1 (solo_steps_unmodified _ _ _ _ Hrun)), Hx.
  - constructor; eapply IHblock_abort; [|exact Hagree]; intros x Hx; apply HV, in_or_app; auto.
  - constructor; eapply IHblock_abort; [|exact Hagree]; intros x Hx; apply HV, in_or_app; auto.
  - apply BlockParallelRightAbort; eapply IHblock_abort; [|exact Hagree]; intros x Hx; apply HV, in_or_app; auto.
Qed.


Lemma block_safe_future active J n c s local later Q :
  resource_future active local later -> block_safe active J n c s local Q ->
  block_safe active J n c s later Q.
Proof.
  destruct n; [intros; exact I |]. intros Hfuture Hsafe last Hlast; apply Hsafe.
  eapply generalized_future_trans; eassumption.
Qed.

Lemma block_safe_weaken_one active J n c s local Q :
  block_safe active J (S n) c s local Q -> block_safe active J n c s local Q.
Proof.
  revert c s local; induction n; intros c s local Hsafe; [exact I |].
  intros later Hfuture; destruct (Hsafe later Hfuture) as [Hdone Henvs].
  split; [exact Hdone |]. intros pool frame whole Henv.
  destruct (Henvs _ _ _ Henv) as [Hbad [Hstep Hflush]]. split; [exact Hbad |]. split.
  - intros action next t whole' Hprogram.
    destruct (Hstep _ _ _ _ Hprogram) as (local' & pool' & Henv' & Hupdate & Hsafe').
    exists local', pool'; split; [exact Henv' |]. split; [exact Hupdate |exact (IHn _ _ _ Hsafe')].
  - intros actor whole' Hphysical.
    destruct (Hflush _ _ Hphysical) as (local' & frame' & pool' & Hupdate & Henv' & Hsafe').
    exists local', frame', pool'; split; [exact Hupdate |]. split; [exact Henv' |exact (IHn _ _ _ Hsafe')].
Qed.

Lemma block_safe_post_mono active J n c s local Q Q' :
  persistent_entails active Q Q' -> block_safe active J n c s local Q ->
  block_safe active J n c s local Q'.
Proof.
  intros Hent; revert c s local; induction n; intros c s local Hsafe; [exact I |].
  intros later Hfuture; destruct (Hsafe later Hfuture) as [Hdone Henvs].
  split; [intros Hlast; apply Hent, Hdone, Hlast |]. intros pool frame whole Henv.
  destruct (Henvs _ _ _ Henv) as [Hbad [Hstep Hflush]]. split; [exact Hbad |]. split.
  - intros action next t whole' Hprogram.
    destruct (Hstep _ _ _ _ Hprogram) as (local' & pool' & Henv' & Hupdate & Hsafe').
    exists local', pool'; split; [exact Henv' |]. split; [exact Hupdate |exact (IHn _ _ _ Hsafe')].
  - intros actor whole' Hphysical.
    destruct (Hflush _ _ Hphysical) as (local' & frame' & pool' & Hupdate & Henv' & Hsafe').
    exists local', frame', pool'; split; [exact Hupdate |]. split; [exact Henv' |exact (IHn _ _ _ Hsafe')].
Qed.

Lemma block_safe_done active J n annotation s local Q :
  persistent_models active s local Q ->
  block_safe active J n (C.skip annotation) s local Q.
Proof.
  revert local; induction n; intros local HQ; [exact I |].
  intros later Hfuture.
  pose proof (persistent_assertion_flushing_closed _ _ _ _ _ Hfuture HQ) as HQlater.
  split; [intros; exact HQlater |]. intros pool frame whole Henv; split.
  - intros Hbad; inversion Hbad; subst; match goal with H : primitive_abort _ _ _ _ |- _ => inversion H end.
  - split.
    + intros action next t whole' Hstep; exfalso; eapply block_skip_impossible; eassumption.
    + intros actor whole' Hflush.
      destruct (buffered_environment_flush _ _ _ _ _ _ _ _ _ Henv Hflush)
        as (local' & frame' & pool' & Hupdate & Henv' & Hfuture').
      exists local', frame', pool'; split; [exact Hupdate |]. split; [exact Henv' |].
      apply IHn; eapply persistent_assertion_flushing_closed; eassumption.
Qed.

Theorem block_skip_valid active J P annotation : block_valid active J P (C.skip annotation) P.
Proof. split; [constructor |]. intros; apply block_safe_done; assumption. Qed.

Theorem block_consequence_valid active J P P' c Q' Q :
  persistent_entails active P P' ->
  block_valid active J P' c Q' -> persistent_entails active Q' Q -> block_valid active J P c Q.
Proof.
  intros HP [Hfree Hvalid] HQ; split; [exact Hfree |]. intros s local Hpre n.
  eapply block_safe_post_mono; [exact HQ |apply Hvalid, HP, Hpre].
Qed.

Theorem block_safe_sequence active J n first second s local middle post :
  structured first -> block_safe active J n first s local middle ->
  (forall t r, persistent_models active t r middle -> block_safe active J n second t r post) ->
  block_safe active J n (C.Seq first second) s local post.
Proof.
  revert first s local; induction n; intros first s local Hstruct Hfirst Hsecond; [exact I |].
  intros later Hfuture; split; [intros [label E]; discriminate E |]. intros pool frame whole Henv.
  destruct (Hfirst later Hfuture) as [Hdone Henvs].
  destruct (Henvs _ _ _ Henv) as [Hbad [Hstep Hflush]]. split.
  - intros H; inversion H; subst; [exfalso; eapply lock_not_structured, Hstruct |apply Hbad; assumption].
  - split.
    + intros action next t whole' Hprogram; inversion Hprogram; subst.
      * exfalso; eapply lock_not_structured, Hstruct.
      * destruct (Hstep _ _ _ _ ltac:(eassumption)) as (local' & pool' & Henv' & Hupdate & Hsafe').
        exists local', pool'; split; [exact Henv' |]. split; [exact Hupdate |].
        eapply IHn; [eapply block_step_structured; [eassumption |exact Hstruct] |exact Hsafe' |].
        intros; apply block_safe_weaken_one, Hsecond; assumption.
      * exists later, pool; split; [exact Henv |]. split; [apply buffered_update_identity |].
        apply block_safe_weaken_one, Hsecond, Hdone; eexists; reflexivity.
    + intros actor whole' Hphysical.
      destruct (Hflush _ _ Hphysical) as (local' & frame' & pool' & Hupdate & Henv' & Hsafe').
      exists local', frame', pool'; split; [exact Hupdate |]. split; [exact Henv' |].
      eapply IHn; [exact Hstruct |exact Hsafe' |]. intros; apply block_safe_weaken_one, Hsecond; assumption.
Qed.

Theorem block_sequence_valid active J P middle Q first second :
  block_valid active J P first middle ->
  block_valid active J middle second Q -> block_valid active J P (C.Seq first second) Q.
Proof.
  intros [Hfirst Vfirst] [Hsecond Vsecond]; split; [constructor; assumption |].
  intros s local HP n; eapply block_safe_sequence; [exact Hfirst |apply Vfirst, HP |].
  intros; apply Vsecond; assumption.
Qed.

Lemma block_safe_terminal active J n c s local Q :
  block_safe active J (S n) c s local Q -> terminal c -> persistent_models active s local Q.
Proof. intros H; exact (proj1 (H local (GeneralizedRefl _ _))). Qed.

Lemma block_safe_no_abort active J n c s local Q pool frame whole :
  block_safe active J (S n) c s local Q ->
  buffered_environment active DisjointMode J s local pool frame whole -> ~ block_abort active c (State s whole).
Proof. intros H Henv; exact (proj1 (proj2 (H local (GeneralizedRefl _ _)) _ _ _ Henv)). Qed.

Lemma block_safe_program_step active J n c s local Q pool frame whole action next t whole' :
  block_safe active J (S n) c s local Q ->
  buffered_environment active DisjointMode J s local pool frame whole ->
  block_step active action c (State s whole) next (State t whole') ->
  exists local' pool', buffered_environment active DisjointMode J t local' pool' frame whole' /\
    buffered_update active action local pool local' pool' /\
    block_safe active J n next t local' Q.
Proof. intros H Henv; exact (proj1 (proj2 (proj2 (H local (GeneralizedRefl _ _)) _ _ _ Henv)) _ _ _ _). Qed.


Theorem block_safe_stack_agrees active J n c s t local Q variables :
  incl (A.fv J) variables -> incl (C.fv c) variables -> incl (A.fv Q) variables ->
  agrees variables s t -> block_safe active J n c s local Q ->
  block_safe active J n c t local Q.
Proof.
  intros HJ; revert c s t local; induction n;
    intros c s t local HC HQ Hagree Hsafe; [exact I |].
  intros later Hfuture; destruct (Hsafe later Hfuture) as [Hdone Hprogress].
  split.
  - intros Hterminal; apply (proj1 (future_satisfies_agrees _ _ Q s t
      (stack_agrees_incl _ _ _ _ HQ Hagree) later)), Hdone, Hterminal.
  - intros pool frame whole Henv.
    assert (Henv0 : buffered_environment active DisjointMode J s later pool frame whole).
    { eapply buffered_environment_stack_agrees;
        [apply stack_agrees_sym; exact (stack_agrees_incl _ _ _ _ HJ Hagree) |exact Henv]. }
    destruct (Hprogress _ _ _ Henv0) as [Habort [Hstep Hflush]]. split.
    + intros Hfault; apply Habort; exact (block_abort_stack_agrees _ _ _ Hfault variables s HC Hagree).
    + split.
      * intros action next last whole' Hprogram.
        destruct (block_step_stack_agrees _ _ _ _ _ _ Hprogram variables s HC Hagree)
          as (last0 & Hprogram0 & Hagree').
        destruct (Hstep _ _ _ _ Hprogram0) as (local' & pool' & Henv' & Hupdate & Hsafe').
        exists local', pool'; split.
        -- eapply buffered_environment_stack_agrees; [exact (stack_agrees_incl _ _ _ _ HJ Hagree') |exact Henv'].
        -- split; [exact Hupdate |]. eapply IHn; [|exact HQ |exact Hagree' |exact Hsafe'].
           intros x Hx; apply HC; exact (proj1 (block_step_subset _ _ _ _ _ _ Hprogram) _ Hx).
      * intros actor whole' Hphysical.
        destruct (Hflush _ _ Hphysical) as (local' & frame' & pool' & Hupdate & Henv' & Hsafe').
        exists local', frame', pool'; split; [exact Hupdate |]. split.
        -- eapply buffered_environment_stack_agrees; [exact (stack_agrees_incl _ _ _ _ HJ Hagree) |exact Henv'].
        -- exact (IHn _ _ _ _ HC HQ Hagree Hsafe').
Qed.

Lemma block_safe_step_interference active J n actor sibling s t whole whole' action next local Q :
  block_step active action actor (State s whole) next (State t whole') ->
  Specifications.disjoint (C.modifies actor) (C.fv sibling ++ A.fv Q) ->
  frame_variable_condition actor J -> block_safe active J n sibling s local Q ->
  block_safe active J n sibling t local Q.
Proof.
  intros Hstep Hsibling HJ Hsafe.
  eapply block_safe_stack_agrees with (variables := A.fv J ++ (C.fv sibling ++ A.fv Q));
    [| | | |exact Hsafe].
  - intros x Hx; apply in_or_app; auto.
  - intros x Hx; apply in_or_app; right; apply in_or_app; auto.
  - intros x Hx; apply in_or_app; right; apply in_or_app; auto.
  - intros x Hx; apply (block_step_unmodified _ _ _ _ _ _ Hstep x).
    intros Hmod; apply in_app_or in Hx; destruct Hx as [Hx |Hx];
      [exact (HJ x Hmod Hx) |exact (Hsibling x Hmod Hx)].
Qed.


Lemma block_spatial_component_step active J n c s local Q (retained big : resource active)
    pool frame whole action next t whole' :
  block_safe active J (S n) c s local Q ->
  spatial (proj1_sig retained) (proj1_sig local) (proj1_sig big) ->
  buffered_environment active DisjointMode J s big pool frame whole ->
  block_step active action c (State s whole) next (State t whole') ->
  exists local' big' pool',
    spatial (proj1_sig retained) (proj1_sig local') (proj1_sig big') /\
    buffered_environment active DisjointMode J t big' pool' frame whole' /\
    buffered_update active action big pool big' pool' /\
    block_safe active J n next t local' Q.
Proof.
  intros Hsafe Hsp Henv Hstep.
  destruct (buffered_environment_unframe _ _ _ _ _ _ _ _ _ Hsp Henv) as (grouped & Hgroup & Hsmall).
  destruct (block_safe_program_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsafe Hsmall Hstep)
    as (local' & pool' & Hsmall' & Hupdate & Hsafe').
  destruct (buffered_environment_reframe _ _ _ _ _ _ _ _ _ Hgroup Hsmall') as (big' & Hsp' & Henv').
  exists local', big', pool'; split; [exact Hsp' |]. split; [exact Henv' |].
  split; [eapply buffered_update_frame; eassumption |exact Hsafe'].
Qed.

Theorem block_safe_spatial_frame active J n c s local Q retained big R :
  block_safe active J n c s local Q -> frame_variable_condition c R ->
  persistent_models active s retained R ->
  spatial (proj1_sig retained) (proj1_sig local) (proj1_sig big) ->
  block_safe active J n c s big (A.Spatial R Q).
Proof.
  revert c s local retained big; induction n; intros c s local retained big Hsafe Hvars HR Hsp; [exact I |].
  intros later Hfuture.
  destruct (resource_spatial_future_split _ _ _ _ _ Hfuture Hsp)
    as (retained0 & local0 & HRfuture & HPfuture & Hsp0).
  pose proof (block_safe_future _ _ _ _ _ _ _ _ HPfuture Hsafe) as Hsafe0.
  pose proof (persistent_assertion_flushing_closed _ _ _ _ _ HRfuture HR) as HR0.
  split.
  - intros Hdone; exists retained0, local0; split; [exact Hsp0 |].
    split; [exact HR0 |eapply block_safe_terminal; eassumption].
  - intros pool frame whole Henv.
    destruct (buffered_environment_unframe _ _ _ _ _ _ _ _ _ Hsp0 Henv) as (grouped & Hgroup & Hsmall).
    split; [eapply block_safe_no_abort; eassumption |]. split.
    + intros action next t whole' Hstep.
      destruct (block_spatial_component_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsafe0 Hsp0 Henv Hstep)
        as (local' & big' & pool' & Hsp' & Henv' & Hupdate & Hsafe').
      exists big', pool'; split; [exact Henv' |]. split; [exact Hupdate |].
      eapply IHn; [exact Hsafe' | | |exact Hsp'].
      * intros x Hmod Hfv; apply (Hvars x); [|exact Hfv].
        exact (proj1 (proj2 (block_step_subset _ _ _ _ _ _ Hstep)) _ Hmod).
      * assert (Hagrees : agrees (A.fv R) s t).
        { intros x Hfv; apply (block_step_unmodified _ _ _ _ _ _ Hstep x).
          intros Hmod; exact (Hvars x Hmod Hfv). }
        apply (proj1 (future_satisfies_agrees _ _ R s t Hagrees retained0)), HR0.
    + intros actor whole' Hflush.
      destruct (buffered_environment_flush _ _ _ _ _ _ _ _ _ Henv Hflush)
        as (big' & frame' & pool' & Hupdate & Henv' & Hbigfuture).
      exists big', frame', pool'; split; [exact Hupdate |]. split; [exact Henv' |].
      destruct (resource_spatial_future_split _ _ _ _ _ Hbigfuture Hsp0)
        as (retained' & local' & HRfuture' & HPfuture' & Hsp').
      eapply IHn; [|exact Hvars | |exact Hsp'].
      * eapply block_safe_future; [exact HPfuture' |apply block_safe_weaken_one, Hsafe0].
      * eapply persistent_assertion_flushing_closed; eassumption.
Qed.

Theorem block_spatial_frame_valid active J P c Q R : block_valid active J P c Q -> frame_variable_condition c R ->
  block_valid active J (A.Spatial R P) c (A.Spatial R Q).
Proof.
  intros [Hfree Hvalid] Hvars; split; [exact Hfree |].
  intros s big (retained & local & Hsp & HR & HP) n.
  eapply block_safe_spatial_frame; [apply Hvalid, HP |exact Hvars |exact HR |exact Hsp].
Qed.

Lemma block_safe_spatial_frame_right active J n c s local Q retained big R :
  block_safe active J n c s local Q -> frame_variable_condition c R ->
  persistent_models active s retained R ->
  spatial (proj1_sig local) (proj1_sig retained) (proj1_sig big) ->
  block_safe active J n c s big (A.Spatial Q R).
Proof.
  intros Hsafe Hvars HR Hsp; eapply block_safe_post_mono with (Q := A.Spatial R Q).
  - intros t r (a & b & Hsplit & Ha & Hb); exists b, a; split; [apply spatial_comm, Hsplit |auto].
  - eapply block_safe_spatial_frame; [exact Hsafe |exact Hvars |exact HR |apply spatial_comm, Hsp].
Qed.


Theorem block_safe_parallel active invariant n left right s l r big left_post right_post :
  block_safe active invariant n left s l left_post ->
  block_safe active invariant n right s r right_post ->
  Specifications.disjoint (C.modifies left) (C.fv right ++ A.fv right_post) ->
  Specifications.disjoint (C.modifies right) (C.fv left ++ A.fv left_post) ->
  frame_variable_condition left invariant -> frame_variable_condition right invariant ->
  spatial (proj1_sig l) (proj1_sig r) (proj1_sig big) ->
  block_safe active invariant n (C.Parallel left right) s big (A.Spatial left_post right_post).
Proof.
  revert left right s l r big; induction n;
    intros left right s l r big HL HR HLR HRL HJL HJR Hsplit; [exact I |].
  intros later Hfuture.
  destruct (resource_spatial_future_split _ _ _ _ _ Hfuture Hsplit)
    as (l0 & r0 & HLfuture & HRfuture & Hsplit0).
  pose proof (block_safe_future _ _ _ _ _ _ _ _ HLfuture HL) as HL0.
  pose proof (block_safe_future _ _ _ _ _ _ _ _ HRfuture HR) as HR0.
  pose proof (spatial_comm _ _ _ Hsplit0) as Hswap0.
  split; [intros [annotation E]; discriminate E |].
  intros pool frame whole Henv.
  destruct (buffered_environment_unframe _ _ _ _ _ _ _ _ _ Hswap0 Henv)
    as (frameL & HgroupL & HenvL).
  destruct (buffered_environment_unframe _ _ _ _ _ _ _ _ _ Hsplit0 Henv)
    as (frameR & HgroupR & HenvR).
  split.
  - intros Hfault; inversion Hfault; subst.
    + eapply (block_safe_no_abort _ _ _ _ _ _ _ _ _ _ HL0 HenvL); eassumption.
    + eapply (block_safe_no_abort _ _ _ _ _ _ _ _ _ _ HR0 HenvR); eassumption.
  - split.
    + intros action next t whole' Hstep; inversion Hstep; subst.
      * match goal with
        | Hcomponent : block_step active _ left (State _ _) _ (State _ _) |- _ =>
          pose proof Hcomponent as Hleft
        end.
        destruct (block_spatial_component_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          HL0 Hswap0 Henv Hleft)
          as (l' & big' & pool' & Hsplit' & Henv' & Hupdate & HL').
        exists big', pool'; split; [exact Henv' |]. split; [exact Hupdate |].
        eapply IHn; [exact HL' | | | | |exact HJR |apply spatial_comm, Hsplit'].
        -- eapply block_safe_step_interference; [exact Hleft |exact HLR |exact HJL |].
        apply block_safe_weaken_one, HR0.
        -- intros x Hmod Hfv; apply (HLR x); [|exact Hfv].
        exact (proj1 (proj2 (block_step_subset _ _ _ _ _ _ Hleft)) _ Hmod).
        -- intros x Hmod Hfv; apply (HRL x Hmod); apply in_app_or in Hfv.
        destruct Hfv as [Hfv |Hfv]; apply in_or_app; [left |right; exact Hfv].
        exact (proj1 (block_step_subset _ _ _ _ _ _ Hleft) _ Hfv).
        -- intros x Hmod Hfv; apply (HJL x); [|exact Hfv].
        exact (proj1 (proj2 (block_step_subset _ _ _ _ _ _ Hleft)) _ Hmod).
      * match goal with
        | Hcomponent : block_step active _ right (State _ _) _ (State _ _) |- _ =>
          pose proof Hcomponent as Hright
        end.
        destruct (block_spatial_component_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          HR0 Hsplit0 Henv Hright)
          as (r' & big' & pool' & Hsplit' & Henv' & Hupdate & HR').
        exists big', pool'; split; [exact Henv' |]. split; [exact Hupdate |].
        eapply IHn; [|exact HR' | | |exact HJL | |exact Hsplit'].
        -- eapply block_safe_step_interference; [exact Hright |exact HRL |exact HJR |].
        apply block_safe_weaken_one, HL0.
        -- intros x Hmod Hfv; apply (HLR x Hmod); apply in_app_or in Hfv.
        destruct Hfv as [Hfv |Hfv]; apply in_or_app; [left |right; exact Hfv].
        exact (proj1 (block_step_subset _ _ _ _ _ _ Hright) _ Hfv).
        -- intros x Hmod Hfv; apply (HRL x); [|exact Hfv].
        exact (proj1 (proj2 (block_step_subset _ _ _ _ _ _ Hright)) _ Hmod).
        -- intros x Hmod Hfv; apply (HJR x); [|exact Hfv].
        exact (proj1 (proj2 (block_step_subset _ _ _ _ _ _ Hright)) _ Hmod).
      * exists later, pool; split; [exact Henv |].
        split; [apply buffered_update_identity |].
        eapply block_safe_spatial_frame; [apply block_safe_weaken_one, HR0 | | |exact Hsplit0].
        -- intros x Hmod Hfv; apply (HRL x Hmod), in_or_app; auto.
        -- eapply block_safe_terminal; [exact HL0 |eexists; reflexivity].
      * exists later, pool; split; [exact Henv |].
        split; [apply buffered_update_identity |].
        eapply block_safe_spatial_frame_right; [apply block_safe_weaken_one, HL0 | | |exact Hsplit0].
        -- intros x Hmod Hfv; apply (HLR x Hmod), in_or_app; auto.
        -- eapply block_safe_terminal; [exact HR0 |eexists; reflexivity].
    + intros actor whole' Hflush.
      destruct (buffered_environment_flush _ _ _ _ _ _ _ _ _ Henv Hflush)
        as (big' & frame' & pool' & Hupdate & Henv' & Hbigfuture).
      exists big', frame', pool'; split; [exact Hupdate |]. split; [exact Henv' |].
      destruct (resource_spatial_future_split _ _ _ _ _ Hbigfuture Hsplit0)
        as (l' & r' & HLfuture' & HRfuture' & Hsplit').
      eapply IHn; [| |exact HLR |exact HRL |exact HJL |exact HJR |exact Hsplit'].
      * eapply block_safe_future; [exact HLfuture' |apply block_safe_weaken_one, HL0].
      * eapply block_safe_future; [exact HRfuture' |apply block_safe_weaken_one, HR0].
Qed.

Theorem block_parallel_valid active J LP left LQ RP right RQ :
  block_valid active J LP left LQ -> block_valid active J RP right RQ ->
  parallel_variable_condition (Build_concurrent_specification J LP left LQ) (Build_concurrent_specification J RP right RQ) ->
  frame_variable_condition left J -> frame_variable_condition right J -> processors_apart left right ->
  block_valid active J (A.Spatial LP RP) (C.Parallel left right) (A.Spatial LQ RQ).
Proof.
  intros [Hlf HL] [Hrf HR] [Hright Hleft] HJL HJR Hapart; split.
  { constructor; [exact Hlf |exact Hrf |exact Hapart | |]; intros x Hx Hy.
    - apply (Hleft x); [unfold branch_fv; cbn; repeat rewrite in_app_iff; auto |exact Hx].
    - apply (Hright x); [unfold branch_fv; cbn; repeat rewrite in_app_iff; auto |exact Hx]. }
  intros s big (l & r & Hsplit & HP & HRP) n.
  eapply block_safe_parallel; [apply HL, HP |apply HR, HRP | | |exact HJL |exact HJR |exact Hsplit].
  - intros x Hmod Hfv; apply (Hleft x); [|exact Hmod].
    unfold branch_fv; cbn; apply in_or_app; right; exact Hfv.
  - intros x Hmod Hfv; apply (Hright x); [|exact Hmod].
    unfold branch_fv; cbn; apply in_or_app; right; exact Hfv.
Qed.


Theorem block_disjunction_valid active J P P' c Q :
  block_valid active J P c Q -> block_valid active J P' c Q ->
  block_valid active J (A.Or P P') c Q.
Proof.
  intros [Hfree HL] [_ HR]; split; [exact Hfree |].
  intros s local [HP |HP] n; [apply HL,HP |apply HR,HP].
Qed.

Lemma block_safe_choice active J n left right s local post :
  block_safe active J n left s local post ->
  block_safe active J n right s local post ->
  block_safe active J n (C.Choice left right) s local post.
Proof.
  revert local; induction n; intros local HL HR; [exact I |].
  intros later Hfuture; split; [intros [annotation E]; discriminate E |].
  intros pool frame whole Henv; split; [intros H; inversion H |]. split.
  - intros action next t whole' Hstep; inversion Hstep; subst;
      exists later,pool; split; [exact Henv | |exact Henv |]; split;
      try apply buffered_update_identity; apply block_safe_weaken_one;
      eapply block_safe_future; [exact Hfuture |exact HL |exact Hfuture |exact HR].
  - intros actor whole' Hflush.
    destruct (buffered_environment_flush _ _ _ _ _ _ _ _ _ Henv Hflush)
      as (local' & frame' & pool' & Hupdate & Henv' & Hfuture').
    exists local',frame',pool'; split; [exact Hupdate |]. split; [exact Henv' |].
    apply IHn; apply block_safe_weaken_one;
      eapply block_safe_future; try exact HL; try exact HR;
      eapply generalized_future_trans; eassumption.
Qed.

Theorem block_choice_valid active J P left right Q : block_valid active J P left Q -> block_valid active J P right Q ->
  block_valid active J P (C.Choice left right) Q.
Proof.
  intros [Hleft HL] [Hright HR]; split; [constructor; assumption |].
  intros s local HP n; apply block_safe_choice; [apply HL,HP |apply HR,HP].
Qed.

Theorem block_loop_valid active J P body : block_valid active J P body P -> block_valid active J P (C.Loop body) P.
Proof.
  intros [Hfree Hbody]; split; [constructor; exact Hfree |].
  intros s local HP n; revert s local HP; induction n; intros s local HP; [exact I |].
  intros later Hfuture.
  pose proof (persistent_assertion_flushing_closed _ _ _ _ _ Hfuture HP) as HP'.
  split; [intros [annotation E]; discriminate E |].
  intros pool frame whole Henv; split; [intros H; inversion H |]. split.
  - intros action next t whole' Hstep; inversion Hstep; subst.
    exists later,pool; split; [exact Henv |]. split; [apply buffered_update_identity |].
    apply block_safe_choice; [apply block_safe_done,HP' |].
    eapply block_safe_sequence; [exact Hfree |apply Hbody,HP' |exact IHn].
  - intros actor whole' Hflush.
    destruct (buffered_environment_flush _ _ _ _ _ _ _ _ _ Henv Hflush)
      as (local' & frame' & pool' & Hupdate & Henv' & Hfuture').
    exists local',frame',pool'; split; [exact Hupdate |]. split; [exact Henv' |].
    apply IHn; eapply persistent_assertion_flushing_closed; eassumption.
Qed.

Theorem block_exists_valid active J P c Q x : ~ In x (A.fv J) -> ~ In x (C.fv c) -> ~ In x (A.fv Q) ->
  block_valid active J P c Q -> block_valid active J (A.Exists x P) c Q.
Proof.
  intros HJ HC HQ [Hfree Hvalid]; split; [exact Hfree |]. intros s local [v HP] n.
  eapply block_safe_stack_agrees with (s := update s x v)
    (variables := A.fv J ++ C.fv c ++ A.fv Q).
  - intros y Hy; apply in_or_app; auto.
  - intros y Hy; apply in_or_app; right; apply in_or_app; auto.
  - intros y Hy; apply in_or_app; right; apply in_or_app; auto.
  - intros y Hy; apply update_other. intros E; subst y; repeat rewrite in_app_iff in Hy; tauto.
  - apply Hvalid,HP.
Qed.
