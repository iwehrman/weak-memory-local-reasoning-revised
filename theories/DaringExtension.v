From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine Separation OperationalSemantics
  Assertions AssertionSemantics Specifications PersistentAssertions PersistentRules AssertionSubstitution
  Safety TemporalSafety InvariantFragment LockRepresentation OwnedSafety OwnedAdequacy OwnedResources OwnedRules
  OwnedFraming OwnedParallel OwnedStructural OwnedPrimitives OwnedHeap OwnedExists OwnedCalculus CommonRightFrame CommandGuards TemporalFrameApart.
Import ListNotations.

(** Deliberately unsound extension of the current calculus by DARING-LOAD. *)
Inductive daring_load_extension active : A.assertion -> A.assertion -> C.command -> A.assertion -> Prop :=
| DaringSkip invariant pre annotation :
    daring_load_extension active invariant pre (C.skip annotation) pre
| DaringAssign invariant post x rhs annotation : ~ In x (A.fv invariant) ->
    daring_load_extension active invariant (assertion_subst x rhs post)
      (C.Prim (C.Common (S.Assign x rhs)) annotation) post
| DaringAssume invariant pre condition annotation :
    daring_load_extension active invariant (A.Or (A.Pure (BNot condition)) pre)
      (C.Prim (C.Common (S.Assume condition)) annotation) pre
| DaringAssert invariant pre condition annotation :
    daring_load_extension active invariant (A.And (A.Pure condition) pre)
      (C.Prim (C.Common (S.Assert condition)) annotation) pre
| DaringLoad invariant address value annotation x :
    ~ In x (A.fv invariant) ->
    ~ In x (expr_fv address ++ expr_fv annotation ++ expr_fv value) ->
    daring_load_extension active invariant (A.LeadsTo address annotation value)
      (C.Prim (C.Common (S.Load x address)) annotation)
      (A.And (A.LeadsTo address annotation value) (A.Pure (BEq (EVar x) value)))
| DaringStore invariant address old value annotation tail :
    daring_load_extension active invariant (A.Strong (A.LeadsTo address annotation old) tail)
      (C.Prim (C.Common (S.Store address value)) annotation)
      (A.Temporal (A.Strong (A.LeadsTo address annotation old) tail) (A.LeadsTo address annotation value))
| DaringLoadAny invariant address value annotation x :
    ~ In x (A.fv invariant) -> ~ In x (expr_fv address ++ expr_fv value) ->
    daring_load_extension active invariant (writer_points_to address value)
      (C.Prim (C.Common (S.Load x address)) annotation)
      (A.And (writer_points_to address value) (A.Pure (BEq (EVar x) value)))
| DaringStoreAny invariant address old value annotation tail :
    daring_load_extension active invariant (A.Strong (writer_points_to address old) tail)
      (C.Prim (C.Common (S.Store address value)) annotation)
      (A.Temporal (A.Strong (writer_points_to address old) tail) (A.LeadsTo address annotation value))
| DaringFence invariant annotation :
    daring_load_extension active invariant A.Emp
      (C.Prim (C.Common S.Fence) annotation) (A.Barrier annotation)
| DaringLock invariant owner :
    daring_load_extension active invariant A.Emp (C.Prim C.Lock (EVal (Z.pos owner)))
      (A.Temporal (A.Spatial (A.Lock (EVal (Z.pos owner))) invariant) (A.Barrier (EVal (Z.pos owner))))
| DaringUnlock invariant pre post owner :
    persistent_entails active (A.Temporal pre (A.Barrier (EVal (Z.pos owner)))) (A.Spatial invariant post) ->
    daring_load_extension active invariant (A.Spatial (A.Lock (EVal (Z.pos owner))) pre)
      (C.Prim C.Unlock (EVal (Z.pos owner))) post
| DaringSequence invariant pre middle post first second :
    daring_load_extension active invariant pre first middle ->
    daring_load_extension active invariant middle second post ->
    daring_load_extension active invariant pre (C.Seq first second) post
| DaringConsequence invariant pre pre' command post' post :
    persistent_entails active pre pre' ->
    daring_load_extension active invariant pre' command post' ->
    persistent_entails active post' post ->
    daring_load_extension active invariant pre command post
| DaringDisjunction invariant pre pre' command post :
    daring_load_extension active invariant pre command post ->
    daring_load_extension active invariant pre' command post ->
    daring_load_extension active invariant (A.Or pre pre') command post
| DaringChoice invariant pre left right post :
    daring_load_extension active invariant pre left post ->
    daring_load_extension active invariant pre right post ->
    daring_load_extension active invariant pre (C.Choice left right) post
| DaringLoop invariant pre body :
    daring_load_extension active invariant pre body pre ->
    daring_load_extension active invariant pre (C.Loop body) pre
| DaringExists invariant pre command post x :
    ~ In x (A.fv invariant) -> ~ In x (C.fv command) -> ~ In x (A.fv post) ->
    daring_load_extension active invariant pre command post ->
    daring_load_extension active invariant (A.Exists x pre) command post
| DaringFrameSP invariant pre command post frame :
    daring_load_extension active invariant pre command post -> frame_variable_condition command frame ->
    daring_load_extension active invariant (A.Spatial frame pre) command (A.Spatial frame post)
| DaringFrameStrong invariant pre command post frame :
    daring_load_extension active invariant pre command post -> frame_variable_condition command frame ->
    daring_load_extension active invariant (A.Strong frame pre) command (A.Strong frame post)
| DaringFrameStrongRight invariant pre command post frame :
    daring_load_extension active invariant pre command post -> store_free command ->
    frame_variable_condition command frame ->
    daring_load_extension active invariant (A.Strong pre frame) command (A.Strong post frame)
| DaringFrameTM invariant pre command post frame : temporal_frame_condition active command frame invariant ->
    daring_load_extension active invariant pre command post -> frame_variable_condition command frame ->
    daring_load_extension active invariant (A.Temporal frame pre) command (A.Temporal frame post)
| DaringParallel invariant left_pre left left_post right_pre right right_post :
    daring_load_extension active invariant left_pre left left_post ->
    daring_load_extension active invariant right_pre right right_post ->
    parallel_variable_condition (Build_concurrent_specification invariant left_pre left left_post)
      (Build_concurrent_specification invariant right_pre right right_post) ->
    frame_variable_condition left invariant -> frame_variable_condition right invariant ->
    daring_load_extension active invariant (A.Spatial left_pre right_pre)
      (C.Parallel left right) (A.Spatial left_post right_post)
| DaringLoadRule invariant pre post address annotation x :
    daring_load_extension active A.Emp (A.Spatial invariant pre)
      (C.Prim (C.Common (S.Load x address)) annotation) (A.Spatial invariant post) ->
    daring_load_extension active invariant pre
      (C.Prim (C.Common (S.Load x address)) annotation) post.

(** The calculus embeds without changing any constructor or hypothesis. *)
Theorem daring_load_embeds_owned active invariant pre command post :
  owned_derivation active invariant pre command post ->
  daring_load_extension active invariant pre command post.
Proof.
  induction 1; econstructor; eassumption.
Qed.
