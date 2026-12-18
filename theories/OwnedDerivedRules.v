From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine Separation OperationalSemantics
  Assertions AssertionSemantics Specifications PersistentAssertions PersistentRules AssertionSubstitution
  Safety TemporalSafety RegionalResources InvariantFragment OwnedSafety OwnedHeap OwnedCalculus
  OwnedContainerEntailments AssertionDerivation AssertionDerivedRules AssertionRearrangements OwnedAssertionRules.
Import ListNotations.

Lemma owned_derive_load_cell active invariant address value annotation x :
  ~ In x (A.fv invariant) -> ~ In x (expr_fv address ++ expr_fv value) ->
  owned_derivation active invariant (writer_points_to address value)
    (C.Prim (C.Common (S.Load x address)) annotation)
    (A.And (writer_points_to address value) (A.Pure (BEq (EVar x) value))).
Proof.
  apply OwnedLoadAny.
Qed.

Lemma owned_derive_store_cell active invariant address old value annotation :
  owned_derivation active invariant (writer_points_to address old)
    (C.Prim (C.Common (S.Store address value)) annotation)
    (A.Temporal (writer_points_to address old) (A.LeadsTo address annotation value)).
Proof.
  eapply owned_assertion_consequence.
  - apply (assert_derive_strong_emp_right active Backward).
  - apply OwnedStoreAny.
  - apply (AssertSeparateMono active SepTemporal);
      [apply (assert_derive_strong_emp_right active Forward) |apply AssertRefl].
Qed.

Lemma owned_derive_assign_from active invariant pre post x rhs annotation :
  ~ In x (A.fv invariant) ->
  (forall s r, persistent_models active s r pre ->
    persistent_models active (update s x (eval_expr s rhs)) r post) ->
  owned_derivation active invariant pre (C.Prim (C.Common (S.Assign x rhs)) annotation) post.
Proof.
  intros Hfresh Hpost; eapply OwnedConsequence; [|apply OwnedAssign, Hfresh |intros s r H; exact H].
  intros s r H; apply (proj2 (persistent_assertion_subst _ _ _ _ _ _)), Hpost, H.
Qed.

Lemma owned_derive_while active invariant pre condition annotation body :
  owned_derivation active invariant (A.And pre (A.Pure condition)) body pre ->
  owned_derivation active invariant pre (C.while_do annotation condition body)
    (A.And pre (A.Pure (BNot condition))).
Proof.
  intros Hbody; unfold C.while_do; eapply OwnedSequence with (middle := pre).
  - apply OwnedLoop; eapply OwnedSequence; [|exact Hbody].
    eapply OwnedConsequence; [|apply OwnedAssume |intros s r H; exact H].
    intros s r HP; destruct (eval_bexpr s condition) eqn:E; [right; split; assumption |left; change (negb (eval_bexpr s condition) = true); rewrite E; reflexivity].
  - eapply OwnedConsequence; [|apply OwnedAssume |intros s r H; exact H].
    intros s r HP; destruct (eval_bexpr s condition) eqn:E.
    + left; change (negb (negb (eval_bexpr s condition)) = true); rewrite E; reflexivity.
    + right; split; [exact HP |change (negb (eval_bexpr s condition) = true); rewrite E; reflexivity].
Qed.

Lemma owned_derive_unlock_false active invariant owner :
  owned_derivation active invariant (A.Pure BFalse)
    (C.Prim C.Unlock (EVal (Z.pos owner))) (A.Pure BFalse).
Proof.
  eapply owned_assertion_consequence with (pre' := A.Spatial (A.Lock (EVal (Z.pos owner))) (A.Pure BFalse)).
  - apply AssertFalse.
  - apply owned_assertion_unlock. eapply AssertTrans; [apply assert_derive_barrier_suffix |apply AssertFalse].
  - apply AssertRefl.
Qed.

Theorem owned_derive_tailed_load active J e v i tail x :
  ~ In x (A.fv J) -> ~ In x (expr_fv e ++ expr_fv i ++ expr_fv v ++ A.fv tail) ->
  owned_derivation active J (A.Strong (A.LeadsTo e i v) tail)
    (C.Prim (C.Common (S.Load x e)) i)
    (A.And (A.Strong (A.LeadsTo e i v) tail) (A.Pure (BEq (EVar x) v))).
Proof.
  intros H X; repeat rewrite in_app_iff in X.
  eapply owned_assertion_consequence; [apply AssertRefl | |apply assert_strong_pure_suffix].
  apply OwnedFrameStrongRight.
  - apply OwnedLoad; [exact H |repeat rewrite in_app_iff; tauto].
  - exact I.
  - intros y [E|F]; [subst y; tauto |contradiction].
Qed.

Theorem owned_derive_tailed_load_any active J e v i tail x :
  ~ In x (A.fv J) -> ~ In x (expr_fv e ++ expr_fv v ++ A.fv tail) ->
  owned_derivation active J (A.Strong (writer_points_to e v) tail)
    (C.Prim (C.Common (S.Load x e)) i)
    (A.And (A.Strong (writer_points_to e v) tail) (A.Pure (BEq (EVar x) v))).
Proof.
  intros H X; repeat rewrite in_app_iff in X.
  eapply owned_assertion_consequence; [apply AssertRefl | |apply assert_strong_pure_suffix].
  apply OwnedFrameStrongRight.
  - apply OwnedLoadAny; [exact H |repeat rewrite in_app_iff; tauto].
  - exact I.
  - intros y [E|F]; [subst y; tauto |contradiction].
Qed.
