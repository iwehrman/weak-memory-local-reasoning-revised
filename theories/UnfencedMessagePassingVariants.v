From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation OperationalSemantics ProgramSteps Assertions AssertionSemantics
  ConcreteAssertions PersistentAssertions PersistentRules SpatialExchange TemporalSafety
  InvariantFragment ExecutionExamples BufferedPoolCandidate BufferedPoolCalculus
  BufferedDekkerResources BufferedDekkerVerification UnfencedMessagePassing
  WriteOrder AssertionDerivation AssertionLogicalRules CommonAddresses.
Import ListNotations BD.
Local Open Scope Z_scope.

(** The unfenced message-passing proof with the strong conjunction of its
    invariant replaced. Spatial conjunction breaks the first flag load.
    Temporal conjunction gives the whole derivation. *)

Definition toks := Sep (MP.token 3) (Sep (MP.token 4) (MP.token 6)).
Definition Jwith (pair : A.assertion) :=
  A.Or (assertion MP.initial) (A.Or (assertion MP.data_written)
    (A.Or (A.Spatial (assertion toks) pair) (assertion MP.received))).
Definition starJ := Jwith (A.Spatial (hist 1%positive) (hist 2%positive)).
Definition plainJ := Jwith (A.Temporal (hist 1%positive) (hist 2%positive)).
Definition dh := history 1%positive 0 false 1.
Definition fh := cell 2%positive 1.
Definition pool0 := join (only_image toks) (join dh fh).
Definition priv := cell 7%positive 0.
Definition m := mem (join pool0 priv).
Lemma star_start s : persistent_full_satisfies BD.active s (mem pool0) starJ.
Proof.
  exists (full pool0); split; [reflexivity |right; right; left].
  exists (full (only_image toks)), (full (join dh fh)).
  split; [split; [apply join_spatial; reflexivity |intros i; cbn; tauto] |].
  split; [exact (image_models toks eq_refl _ (only_image_in _) s) |].
  exists (full dh), (full fh).
  split; [split; [apply join_spatial; reflexivity |intros i; cbn; tauto] |].
  exact (conj (proj1 (full_history s 1%positive 0 false 1))
              (proj2 (full_history s 2%positive 0 false 1))).
Qed.

Lemma has_q s r : persistent_models BD.active s r (MP.own 6) ->
  memory_domain (resource_memory BD.active r) 6%positive.
Proof.
  intros H. destruct (cell_shape _ _ _ _ H) as [[E _] _].
  left; exists 0; rewrite E; reflexivity.
Qed.

Lemma in_pool s r x y other :
  persistent_models BD.active s r
    (A.Spatial (A.Spatial x (A.Spatial y (MP.own 6))) other) ->
  memory_domain (resource_memory BD.active r) 6%positive.
Proof.
  intros (a & b & [[_ M] _] & (c & d & [[_ N] _] & _ &
    (e & f & [[_ O] _] & _ & Q)) & _).
  apply (spatial_merge_domain _ _ _ M); left.
  apply (spatial_merge_domain _ _ _ N); right.
  apply (spatial_merge_domain _ _ _ O); right. exact (has_q s f Q).
Qed.

Theorem mp_spatial_load_refuted :
  ~ buffered_atomic_premise BD.active starJ (MP.own 7)
    (S.Load 0%nat (EVal 2)) (EVal 2)
    (BDV.postcondition (BDV.Load true 2%positive 0%nat) MP.saw_flag).
Proof.
  intros [_ At]. set (s := initial_registers).
  destruct (At s (full priv) (mem pool0) m (full_cell s 7%positive 0)
    (star_start s) (join_spatial pool0 priv eq_refl) ltac:(intros i H; exact H)) as [_ K].
  assert (Step : program_step BD.active OrdinaryAction (load_command 2 2 0%nat)
    (State s m) halt (State (update s 0%nat 1) m)).
  { eapply ProgramPrimitive with (p:=C.Common (S.Load 0%nat (EVal 2))) (i:=2%positive);
      [reflexivity |apply PrimitiveLoad; [right; reflexivity |intros H; exact H |reflexivity]]. }
  destruct (K _ _ _ _ Step) as (l & p & [[D _] [H [_ Block]]] & _ & (r & E & J) & [[_ Q]|[F _]] & _).
  2: discriminate.
  assert (N : ~ memory_domain (resource_memory BD.active r) 6%positive).
  { unfold resource_memory; rewrite E. intro A. exact (D _ A (has_q _ _ Q)). }
  destruct J as [I |[I |[I |I]]].
  - apply N. exact (in_pool _ _ (MP.own 4) (MP.own 5) (assertion (Sep (Cell 1%positive 0) (Cell 2%positive 0))) I).
  - apply N. exact (in_pool _ _ (MP.own 3) (MP.own 5) (assertion (Sep (History 1%positive 0 false 1) (Cell 2%positive 0))) I).
  - apply N. exact (in_pool _ _ (MP.own 3) (MP.own 4) (A.Spatial (hist 1%positive) (hist 2%positive)) I).
  - destruct (models_image MP.received eq_refl _ _ I
      ltac:(unfold resource_memory; rewrite E; intros i B; change (blocked p i) in B; exact (proj2 (Block i) (or_introl B))))
      as (im & [<- |[]] & A & _).
    specialize (A 1%positive). unfold resource_memory in A; rewrite E in A. cbn [underlying] in A.
    destruct (cell_shape _ _ _ _ Q) as [[B _] _].
    specialize (H 1%positive). unfold heap_override in H. rewrite B,A in H. discriminate.
Qed.

Lemma hist_bound l : addresses (hist l) [EVal (Z.pos l); EVal (Z.pos l)].
Proof.
  exact (AddrSeparate SepTemporal _ _ _ _
    (AddrCell (EVal (Z.pos l)) (EVal 0))
    (AddrWrite (EVal (Z.pos l)) (EVal 1) (EVal 1))).
Qed.

Lemma equivJ s r : persistent_models active s r plainJ <-> persistent_models active s r MP.J.
Proof.
  assert (E : forall x, persistent_models active s x (A.Temporal (hist 1%positive) (hist 2%positive))
                   <-> persistent_models active s x (A.Strong (hist 1%positive) (hist 2%positive))).
  { intro x; split.
    - intros T. apply (address_introduction active _ _ _
        (GuardBoth _ _ _ _ (hist_bound 1%positive) (hist_bound 2%positive)) s x).
      split; [repeat split; reflexivity |exact T].
    - intros (u & v & [_ T] & H1 & H2). exists u,v; auto. }
  split; intros [I|[I|[I|I]]]; [left|right;left|right;right;left|right;right;right
    |left|right;left|right;right;left|right;right;right]; try exact I. all:
    destruct I as (a & b & W & T & P); exists a,b; split; [exact W |split; [exact T |apply E,P]].
Qed.

Lemma transport P p i Q :
  buffered_atomic_premise active MP.J P p i Q ->
  buffered_atomic_premise active plainJ P p i Q.
Proof.
  intros [F A]. split; [exact F|]. intros s l pool whole L (r & E & J) S U.
  destruct (A s l pool whole L (ex_intro _ r (conj E (proj1 (equivJ s r) J))) S U) as [N K].
  split; [exact N|]. intros a n t w Step.
  destruct (K a n t w Step) as (l' & p' & S' & U' & (r' & E' & J') & H).
  exists l',p'. split; [exact S'|]. split; [exact U'|]. split; [|exact H].
  exists r'; split; [exact E'|apply equivJ,J'].
Qed.

Definition plain_derivation := buffered_derivation BD.active plainJ.

Theorem plain_writer : plain_derivation (MP.own 3) mp_writer (MP.own 5).
Proof.
  eapply BufferedSequence with (M := MP.own 4); apply BufferedAtomic.
  - apply transport. exact (BDV.certificate_sound MP.invariant (MP.token 3) (BDV.Store false 1%positive 1) (fun _ => MP.token 4) eq_refl).
  - apply transport. exact (BDV.certificate_sound MP.invariant (MP.token 4) (BDV.Store false 2%positive 1) (fun _ => MP.token 5) eq_refl).
Qed.

Lemma plain_load P Q v :
  buffered_atomic_premise BD.active plainJ P (S.Load 1%nat (EVal 1)) (EVal 2) Q ->
  plain_derivation (A.And (MP.reads 0%nat v) P) (load_command 2 1 1%nat) (A.And (MP.reads 0%nat v) Q).
Proof.
  intros H. eapply BufferedConsequence; [apply pure_frame | |apply pure_frame].
  apply BufferedFrame; [apply BufferedAtomic,H |]. vm_compute; intuition congruence.
Qed.

Theorem plain_reader : plain_derivation (MP.own 7) mp_reader MP.reader_post.
Proof.
  eapply BufferedSequence with (M := A.Or (A.And (MP.reads 0%nat 1) (MP.own 6)) (A.And (MP.reads 0%nat 0) (MP.own 7))).
  - apply BufferedAtomic.
    apply transport. exact (BDV.certificate_sound MP.invariant (MP.token 7) (BDV.Load true 2%positive 0%nat) MP.saw_flag eq_refl).
  - apply BufferedDisjunction.
    + eapply BufferedConsequence; [intros s r H; exact H | |].
      * apply plain_load.
        apply transport. exact (BDV.certificate_sound MP.invariant (MP.token 6) (BDV.Load true 1%positive 1%nat) MP.saw_data eq_refl).
      * intros s r [H0 [H1 |[_ H1]]]; [left; split; assumption |exfalso; exact (mp_impossible _ _ H1)].
    + eapply BufferedConsequence; [intros s r H; exact H | |].
      * apply plain_load.
        apply transport. exact (BDV.certificate_sound MP.invariant (MP.token 7) (BDV.Load true 1%positive 1%nat) (fun _ => MP.token 7) eq_refl).
      * intros s r [H0 [[_ H1] |[_ H1]]]; right; split; assumption.
Qed.

Theorem mp_temporal_derived : plain_derivation (A.Spatial (MP.own 3) (MP.own 7)) mp_unfenced
  (A.Spatial (MP.own 5) MP.reader_post).
Proof.
  apply BufferedParallel; [apply plain_writer |apply plain_reader | | |];
    vm_compute; intuition congruence.
Qed.
