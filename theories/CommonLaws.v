From WMLR Require Import HistoricalStrong.
(** Common splits and fixed-address specializations in the repaired interpretation. *)
From Stdlib Require Import List.
From WMLR Require Import Expressions Machine BufferRelations Separation
  GeneralizedFlushing StableCompatibility RepairedSeparation SpatialExchange Assertions AssertionSemantics
  PersistentAssertions PersistentRules Specifications TemporalSafety InvariantFragment OwnedSafety OwnedCommonSplit.
Import ListNotations.

Theorem historical_frame_post active mode invariant n command s local post retained big frame_assertion :
  invariant_fragment invariant ->
  safe_in active mode invariant n command s local post ->
  frame_variable_condition command frame_assertion ->
  persistent_models active s retained frame_assertion ->
  spatial (proj1_sig retained) (proj1_sig local) (proj1_sig big) ->
  repaired_temporal active (proj1_sig retained) (proj1_sig local) (proj1_sig big) ->
  safe_in active mode invariant n command s big (historical_strong frame_assertion post).
Proof.
  apply (owned_common_frame_post active mode invariant n command s local post retained big frame_assertion).
  intros t u v r S T A B. split; exists u,v; auto.
Qed.

Section Laws.
Variable active : processor_domain.

Definition common (a b out : resource active) :=
  spatial (proj1_sig a) (proj1_sig b) (proj1_sig out) /\
  repaired_temporal active (proj1_sig a) (proj1_sig b) (proj1_sig out).

Theorem common_characterization a b out :
  common a b out <->
  repaired_temporal active (proj1_sig a) (proj1_sig b) (proj1_sig out) /\
  BufferRelations.disjoint (memory_domain (resource_memory active a)) (memory_domain (resource_memory active b)).
Proof.
  split.
  - intros [S T]. exact (conj T (proj1 (proj1 (proj1 S)))).
  - intros [T D]. exact (conj (common_temporal_spatial active _ _ _ D T) T).
Qed.

(** After reassociation only disjointness of the addresses needs checking.
    In both bracketings it amounts to pairwise disjointness. *)
Theorem common_associative (a b c out : resource active) :
  (exists bc, common b c bc /\ common a bc out) <->
  (exists ab, common a b ab /\ common ab c out).
Proof.
  split; intros [mid [[S1 T1] [S2 T2]]];
    pose proof (proj1 (proj1 (proj1 S1))) as D1;
    pose proof (proj1 (proj1 (proj1 S2))) as D2;
    pose proof (temporal_memory_domain _ _ _ _ T1) as U.
  - destruct (proj1 (repaired_temporal_resource_associative active a b c out)
      (ex_intro _ mid (conj T1 T2))) as [ab [Tab Tout]].
    exists ab. split; split; [|exact Tab| |exact Tout].
    + apply (common_temporal_spatial active); [|exact Tab].
      intros x A B. apply (D2 x A), U. now left.
    + apply (common_temporal_spatial active); [|exact Tout].
      intros x AB C. apply (temporal_memory_domain _ _ _ _ Tab) in AB.
      destruct AB as [A|B]; [apply (D2 x A), U; now right |exact (D1 x B C)].
  - destruct (proj2 (repaired_temporal_resource_associative active a b c out)
      (ex_intro _ mid (conj T1 T2))) as [bc [Tbc Tout]].
    exists bc. split; split; [|exact Tbc| |exact Tout].
    + apply (common_temporal_spatial active); [|exact Tbc].
      intros x B C. apply (D2 x); [apply U; now right |exact C].
    + apply (common_temporal_spatial active); [|exact Tout].
      intros x A BC. apply (temporal_memory_domain _ _ _ _ Tbc) in BC.
      destruct BC as [B|C]; [exact (D1 x A B) |apply (D2 x); [apply U; now left |exact C]].
Qed.

(** An assertion can describe many different values, buffers and marks
    provided its set of addresses is determined by the stack. *)
Definition fixed_addresses p := forall s (a b : resource active),
  persistent_models active s a p -> persistent_models active s b p ->
  forall x, memory_domain (resource_memory active a) x ->
            memory_domain (resource_memory active b) x.

Lemma fixed_common R P s big :
  fixed_addresses R -> fixed_addresses P ->
  persistent_models active s big (historical_strong R P) ->
  exists u v, common u v big /\ persistent_models active s u R /\ persistent_models active s v P.
Proof.
  intros HR HP [[a [b [S [Ra Pb]]]] [u [v [T [Ru Pv]]]]].
  exists u,v. split; [split; [|exact T] |now split].
  apply (common_temporal_spatial active); [|exact T].
  intros x U V. apply (proj1 (proj1 (proj1 S)) x).
  - exact (HR s u a Ru Ra x U).
  - exact (HP s v b Pv Pb x V).
Qed.

(** A restricted frame rule for the historical abbreviation.
    Only the frame and precondition require fixed addresses. *)
Theorem fixed_address_frame mode J R P cmd Q :
  invariant_fragment J -> frame_variable_condition cmd R ->
  fixed_addresses R -> fixed_addresses P ->
  valid_in active mode J P cmd Q ->
  valid_in active mode J (historical_strong R P) cmd (historical_strong R Q).
Proof.
  intros HJ Hvars HR HP Hvalid s big H n.
  destruct (fixed_common _ _ _ _ HR HP H) as (u & v & [S T] & Ru & Pv).
  eapply historical_frame_post with (retained := u) (local := v);
    [exact HJ |apply Hvalid; exact Pv |exact Hvars |exact Ru |exact S |exact T].
Qed.

Lemma append_interleavings {T : Type} (a b ab c d cd : list T) :
  interleaves a b ab -> interleaves c d cd ->
  interleaves (a ++ c) (b ++ d) (ab ++ cd).
Proof. intros H K. induction H; simpl; [exact K |now constructor |now constructor]. Qed.

Lemma empty_interleaving {T : Type} (a b ab : list T) :
  interleaves a b ab -> ab = [] -> a = [] /\ b = [].
Proof. intros H E. subst ab. inversion H. auto. Qed.

Lemma join_common (a b : resource active) :
  spatial_compatible (resource_memory active a) (resource_memory active b) ->
  (forall i, complete (proj1_sig b) i -> buffers (resource_memory active a) i = []) ->
  exists out, common a b out.
Proof.
  intros C M.
  pose proof (repaired_temporal_join active (proj1_sig a) (proj1_sig b)
    (spatial_compatible_stable active _ _ C) M) as T.
  pose proof (common_temporal_spatial active _ _ _ (proj1 C) T) as S.
  exists (exist _ _ (spatial_well_formed active _ _ _ (proj2_sig a) (proj2_sig b) S)).
  split; assumption.
Qed.

(** Full exchange (T9). Each buffer in the input is a shuffle followed
    by a shuffle. Pair the first components, then the second components.
    Disjointness permits the middle two heap fragments to commute. *)
Theorem common_exchange (a b c d ab cd out : resource active) :
  spatial (proj1_sig a) (proj1_sig b) (proj1_sig ab) ->
  spatial (proj1_sig c) (proj1_sig d) (proj1_sig cd) ->
  common ab cd out ->
  exists ac bd, common a c ac /\ common b d bd /\
    spatial (proj1_sig ac) (proj1_sig bd) (proj1_sig out).
Proof.
  intros [[Cab Mab] Gab] [[Ccd Mcd] Gcd] [[[Cross _] _] [_ [[_ [Hh [Hb Hk]]] [M G]]]].
  destruct (proj1 (compatible_merge_right _ _ _ _ Mcd) Cross) as [Xc Xd].
  destruct (proj1 (compatible_merge_right _ _ _ _ Mab) (spatial_compatible_comm _ _ Xc))
    as [Ca Cb].
  destruct (proj1 (compatible_merge_right _ _ _ _ Mab) (spatial_compatible_comm _ _ Xd))
    as [Da Db].
  destruct Mab as [Hab [Bab Kab]]. destruct Mcd as [Hcd [Bcd Kcd]].
  destruct (join_common a c (spatial_compatible_comm _ _ Ca)
    (fun i Hi => proj1 (empty_interleaving _ _ _ (Bab i)
      (M i (proj2 (Gcd i) (or_introl Hi)))))) as [ac Tac].
  destruct (join_common b d (spatial_compatible_comm _ _ Db)
    (fun i Hi => proj2 (empty_interleaving _ _ _ (Bab i)
      (M i (proj2 (Gcd i) (or_intror Hi)))))) as [bd Tbd].
  exists ac,bd. split; [exact Tac |]. split; [exact Tbd |].
  destruct Tac as [[[_ Mac] _] [_ [[_ [Hac [Bac Kac]]] [_ Gac]]]].
  destruct Tbd as [[[_ Mbd] _] [_ [[_ [Hbd [Bbd Kbd]]] [_ Gbd]]]].
  split; [split |].
  - apply (proj2 (compatible_merge_right _ _ _ _ Mbd)). split;
      apply spatial_compatible_comm; apply (proj2 (compatible_merge_right _ _ _ _ Mac)).
    + split; apply spatial_compatible_comm; assumption.
    + split; assumption || (apply spatial_compatible_comm; assumption).
  - split.
    + intro x. rewrite Hh. unfold heap_override. rewrite Hab, Hcd, Hac, Hbd.
      unfold heap_override. destruct (shared_heap (underlying (proj1_sig d)) x); [reflexivity |].
      destruct (shared_heap (underlying (proj1_sig b)) x) eqn:Eb;
        destruct (shared_heap (underlying (proj1_sig c)) x) eqn:Ec; try reflexivity.
      exfalso. apply (proj1 Cb x); left; eexists; eassumption.
    + split.
      * intro i. rewrite Hb, Bac, Bbd. apply append_interleavings; auto.
      * intro i. rewrite Hk, Kab, Kcd, Kac, Kbd. tauto.
  - intro i. rewrite (G i), (Gab i), (Gcd i), (Gac i), (Gbd i). tauto.
Qed.

(** Lift the laws to predicates, without extending the deep embedding. *)
Definition pred := resource active -> Prop.
Definition together (P Q : pred) : pred :=
  fun r => exists a b, common a b r /\ P a /\ Q b.
Definition apart (P Q : pred) : pred :=
  fun r => exists a b : resource active,
    spatial (proj1_sig a) (proj1_sig b) (proj1_sig r) /\ P a /\ Q b.

Theorem together_assoc P Q R r :
  together (together P Q) R r <-> together P (together Q R) r.
Proof.
  split.
  - intros (ab & c & T & (a & b & S & A & B) & C).
    destruct (proj2 (common_associative a b c r) (ex_intro _ ab (conj S T)))
      as (bc & U & V).
    exists a,bc. split; [exact V |split; [exact A |exists b,c; auto]].
  - intros (a & bc & T & A & b & c & S & B & C).
    destruct (proj1 (common_associative a b c r) (ex_intro _ bc (conj S T)))
      as (ab & U & V).
    exists ab,c. split; [exact V |split; [exists a,b; auto |exact C]].
Qed.

Theorem together_exchange P Q R S r :
  together (apart P Q) (apart R S) r -> apart (together P R) (together Q S) r.
Proof.
  intros (ab & cd & T & (a & b & X & A & B) & c & d & Y & C & D).
  destruct (common_exchange a b c d ab cd r X Y T) as (ac & bd & U & V & W).
  exists ac,bd. split; [exact W |split; [exists a,c |exists b,d]; auto].
Qed.

(** T9 also holds for the old abbreviation if the two rows have fixed
    address sets. No restriction on the two columns is necessary. *)
Lemma forget_common P Q s r :
  together (fun a => persistent_models active s a P) (fun b => persistent_models active s b Q) r ->
  persistent_models active s r (historical_strong P Q).
Proof. intros (a & b & [S T] & A & B). split; exists a,b; auto. Qed.

Theorem fixed_exchange P Q R S :
  fixed_addresses (A.Spatial P Q) -> fixed_addresses (A.Spatial R S) ->
  persistent_entails active (historical_strong (A.Spatial P Q) (A.Spatial R S))
    (A.Spatial (historical_strong P R) (historical_strong Q S)).
Proof.
  intros X Y s r H.
  destruct (fixed_common _ _ _ _ X Y H)
    as (ab & cd & T & (a & b & U & A & B) & c & d & V & C & D).
  destruct (common_exchange a b c d ab cd r U V T) as (ac & bd & E & F & W).
  exists ac,bd. split; [exact W |split; apply forget_common; [exists a,c |exists b,d]; auto].
Qed.

Lemma fixed_strong P Q :
  fixed_addresses P -> fixed_addresses Q -> fixed_addresses (historical_strong P Q).
Proof.
  intros X Y s a b [_ (p & q & T & A & B)] [_ (u & v & U & C & D)] x H.
  apply (temporal_memory_domain _ _ _ _ T) in H.
  apply (temporal_memory_domain _ _ _ _ U). destruct H as [H|H].
  - left. exact (X s p u A C x H).
  - right. exact (Y s q v B D x H).
Qed.

Theorem fixed_assoc P Q R :
  fixed_addresses P -> fixed_addresses Q -> fixed_addresses R ->
  forall s r,
  persistent_models active s r (historical_strong (historical_strong P Q) R) <->
  persistent_models active s r (historical_strong P (historical_strong Q R)).
Proof.
  intros X Y Z s r. split; intro H.
  - destruct (fixed_common _ _ _ _ (fixed_strong _ _ X Y) Z H)
      as (ab & c & T & AB & C).
    destruct (fixed_common _ _ _ _ X Y AB) as (a & b & U & A & B).
    destruct (proj2 (common_associative a b c r) (ex_intro _ ab (conj U T)))
      as (bc & V & W).
    apply forget_common. exists a,bc. split; [exact W |split; [exact A |]].
    apply forget_common. exists b,c. auto.
  - destruct (fixed_common _ _ _ _ X (fixed_strong _ _ Y Z) H)
      as (a & bc & T & A & BC).
    destruct (fixed_common _ _ _ _ Y Z BC) as (b & c & U & B & C).
    destruct (proj1 (common_associative a b c r) (ex_intro _ bc (conj U T)))
      as (ab & V & W).
    apply forget_common. exists ab,c. split; [exact W |split; [|exact C]].
    apply forget_common. exists a,b. auto.
Qed.

Definition separated R P := forall s (a b : resource active),
  persistent_models active s a R -> persistent_models active s b P ->
  forall x, memory_domain (resource_memory active a) x ->
            memory_domain (resource_memory active b) x -> False.

Theorem separated_frame mode J R P cmd Q :
  invariant_fragment J -> frame_variable_condition cmd R ->
  separated R P ->
  valid_in active mode J P cmd Q ->
  valid_in active mode J (A.Temporal R P) cmd (historical_strong R Q).
Proof.
  intros HJ Hvars Hsep Hvalid s big (u & v & T & Ru & Pv) n.
  eapply historical_frame_post with (retained := u) (local := v);
    [exact HJ |apply Hvalid; exact Pv |exact Hvars |exact Ru | |exact T].
  apply (common_temporal_spatial active); [|exact T].
  intros x U V. exact (Hsep s u v Ru Pv x U V).
Qed.
End Laws.

(** In the ORIGINAL, unrepaired semantics of Section 3, the strong-frame
    example actually admits a common split before skip. The empty disjunct
    works for both relations. The conclusion fails even with the weaker
    requirement of independent witnesses. This isolates the role of INV. *)
From WMLR Require Import ConcreteAssertions Safety ExecutionExamples
  OriginalDerivations OriginalPointsToDerivations OriginalStrongFrame.

Theorem original_skip_common_witness s :
  (exists r a b : resource two_processors,
    proj1_sig r = Generalized held7 two_processors /\
    spatial (proj1_sig a) (proj1_sig b) (proj1_sig r) /\
    temporal two_processors (proj1_sig a) (proj1_sig b) (proj1_sig r) /\
    models two_processors s a original_stm_frame /\
    models two_processors s b original_stm_pre) /\
  ~ full_satisfies two_processors s held7 (historical_strong original_stm_frame original_stm_post).
Proof.
  split; [|apply original_stm_final_impossible].
  destruct (original_points_held7_pre s) as (r & E & P).
  exists r,(empty_resource_value two_processors),r.
  split; [exact E |]. split; [apply spatial_empty_left |].
  split; [apply temporal_empty_left |]. split; [left |exact P].
  repeat split; simpl; auto; intros i H; exact H.
Qed.

From Stdlib Require Import ZArith.
Theorem original_stm_premise_invalid :
  ~ valid_specification two_processors original_stm_invariant
      original_stm_pre (skip1 P1) original_stm_post.
Proof.
  apply (skip_needs_post _ _ _ _ _ (fun _ => 0%Z) held7).
  - destruct (original_points_held7_pre (fun _ => 0%Z)) as (r & E & P).
    exists r. split; assumption.
  - intros (r & Er & e & l & Hsp & [Heh _] & HL).
    destruct (lock_elim _ _ _ _ HL) as [Hlh _].
    pose proof (proj1 (spatial_parts _ _ _ Hsp)) as Hh.
    unfold hp in Hh, Hlh. specialize (Hh X). unfold heap_override in Hh.
    rewrite Hlh, Heh in Hh. rewrite Er in Hh. cbn in Hh. discriminate.
Qed.

(** In the repaired semantics the split really matters. Keep both
    assertions fixed and reverse just the two writes in processor 2's
    buffer. The reversed order admits no common witness. *)
From WMLR Require Import OwnedAdequacy OwnedAcceptance StrongTemporalCounterexample
  OwnedCommonSplitExamples.

Definition release_split s := together two_processors
  (fun a => persistent_models two_processors s a stm_frame)
  (fun b => persistent_models two_processors s b stm_pre).

Theorem release_order_separates s :
  let bad := stm_holder [(1%positive,0%Z);(2%positive,0%Z)] in
  let good := stm_holder [(2%positive,0%Z);(1%positive,0%Z)] in
  persistent_models two_processors s bad (historical_strong stm_frame stm_pre) /\
  ~ release_split s bad /\ release_split s good.
Proof.
  intros bad good. split; [apply stm_framed_precondition |]. split.
  - intros (u & v & [S T] & R & P).
    assert (Hsafe : owned_safe two_processors stm_cell 2
        acceptance_release s bad (historical_strong stm_frame stm_post)).
    { eapply historical_frame_post with (retained := u) (local := v);
        [constructor |apply stm_unframed_release_valid; exact P
        |intros x H; contradiction |exact R |exact S |exact T]. }
    destruct (owned_safe_program_step _ _ _ 1 _ _ _ _ _ _ _ _ _ _ _ _
      Hsafe (stm_initial_environment _) (stm_release_step _))
      as (local' & pool' & phase' & Henv' & Hupdate & Hsafe').
    destruct (owned_action_transfer _ _ _ _ _ _ _ _ Hupdate) as [_ [-> _]].
    destruct (owned_empty_frame_elim _ _ _ _ _ _ _ _ Henv') as [Hsp [_ HJ]].
    destruct (stm_returned_local_shape _ _ _ Hsp HJ) as [Hheap Hbuffers].
    pose proof (owned_safe_terminal _ _ _ _ _ _ _ _ Hsafe' ltac:(eexists; reflexivity)) as [_ HT].
    exact (stm_temporal_post_impossible _ _ _ Hheap Hbuffers HT).
  - exists (stm_pending [(2%positive,0%Z)]),(stm_holder [(1%positive,0%Z)]).
    split; [split; [apply common_release_spatial_split |apply common_release_temporal_split] |].
    split; [left; apply stm_singleton_models |apply stm_holder_one_models].
Qed.

(** Some compositional ways to discharge the fixed-address premises. *)
From WMLR Require Import AssertionAlgebra AssertionCellAlgebra AssertionLockAlgebra
  OwnedRules RegionalResources.

Lemma fixed_spatial active P Q :
  fixed_addresses active P -> fixed_addresses active Q -> fixed_addresses active (A.Spatial P Q).
Proof.
  intros X Y s a b (p & q & [[_ M] _] & A & B) (u & v & [[_ N] _] & C & D) x H.
  apply (spatial_merge_domain _ _ _ M) in H.
  apply (spatial_merge_domain _ _ _ N). destruct H as [H|H].
  - left. exact (X s p u A C x H).
  - right. exact (Y s q v B D x H).
Qed.

Lemma fixed_lock active e : fixed_addresses active (A.Lock e).
Proof.
  intros s a b H _ x D. destruct (assertion_lock_shape _ _ _ _ H) as [E F].
  destruct D as [[v V]|[i [v V]]]; [rewrite E in V; discriminate |rewrite F in V; contradiction].
Qed.

Lemma fixed_cell active e v : fixed_addresses active (writer_points_to e v).
Proof.
  intros s a b A B x D.
  destruct (writer_points_to_shape _ _ _ _ _ B) as (l & i & E & _ & H & _).
  rewrite (assertion_cell_domain _ _ _ _ _ _ A E x D).
  left. eexists. rewrite H. apply heap_update_same.
Qed.

Lemma fixed_write active e i v : fixed_addresses active (A.LeadsTo e i v).
Proof.
  intros s a b A B x D.
  change (write_atom active (eval_expr s e) (eval_expr s i) (eval_expr s v) (proj1_sig a)) in A.
  change (write_atom active (eval_expr s e) (eval_expr s i) (eval_expr s v) (proj1_sig b)) in B.
  destruct (eval_expr s e) as [|l|]; try contradiction.
  assert (x = l).
  { destruct (eval_expr s i) as [|j|]; try contradiction.
    destruct A as [_ [[H [F _]] |[H [F _]]]];
      destruct D as [[w W]|[k [w W]]]; unfold resource_memory in W.
    - rewrite H in W. discriminate.
    - rewrite F in W. unfold buffer_update in W. destruct (Pos.eq_dec k j); [|contradiction].
      destruct W as [E|E]; [inversion E; reflexivity |contradiction].
    - rewrite H in W. unfold heap_update, empty_heap in W. destruct (Pos.eq_dec x l); congruence.
    - rewrite F in W. contradiction. }
  subst x. exact (assertion_write_domain _ _ _ _ _ B).
Qed.

(** A genuine release with two pending writes on the other processor.
    The invariant gets address 3. The postcondition keeps the order 2,1. *)
Definition narrow_pre := A.Spatial (A.Lock (EVal 1%Z))
  (A.Spatial stm_cell (stm_write 1%positive)).
Definition narrow_framed := A.Strong (stm_write 2%positive) narrow_pre.

Theorem ordered_release :
  owned_valid two_processors stm_cell narrow_framed acceptance_release
    (A.Strong (stm_write 2%positive) (stm_write 1%positive)).
Proof.
  intros s r (u & v & [S T] & U & V) n.
  eapply owned_common_frame_post with (retained := u) (local := v)
    (frame_assertion := stm_write 2%positive) (post := stm_write 1%positive);
    [|constructor | |intros x H; contradiction |exact U |exact S |exact T].
  - intros t a b out X Y A B. exists a,b; auto.
  - eapply owned_unlock_valid; [apply acceptance_two_active |constructor
      |apply assertion_barrier_suffix_elim |exact V].
Qed.

Theorem ordered_release_inhabited s :
  persistent_models two_processors s (stm_holder [(2%positive,0%Z);(1%positive,0%Z)]) narrow_framed.
Proof.
  exists (stm_pending [(2%positive,0%Z)]),(stm_holder [(1%positive,0%Z)]).
  split; [split; [apply common_release_spatial_split |apply common_release_temporal_split] |].
  split; [apply stm_singleton_models |].
  apply acquire_marked_payload; [left; reflexivity |intros i H; exact H |].
  exists (stm_payload []), (stm_pending [(1%positive,0%Z)]). split.
  - apply stm_payload_spatial. intros v [H |H]; [discriminate |contradiction].
  - split; [apply stm_cell_models |apply stm_singleton_models].
Qed.
