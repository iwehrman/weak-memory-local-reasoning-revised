# Independent review of the fresh-look results

**I accept all three proof changes.** Keep the extra temporal frame case, the unrestricted choice of buffered invariant, and the unfenced message-passing theorem. I would revise the paper before relying on its claims about what the lock calculus cannot express. Two statements about that calculus have checked counterexamples.

I reviewed the proofs at `607bcbf` and the paper at `a736b5e`. Line numbers below use those commits. The paper moved during review, so I also give locations for the principal findings at `fabe4fd`, where the theories are unchanged. Rocq 9.3.1 passed `make -j6 check` on a clean export of the proof commit, including 1,646 “Closed under the global context” reports and the final `rocq check`. The additional checks below are independent review examples. I made no changes to the proof development, paper or README.

## Findings, most serious first

### 1. Write order can determine a register result in the lock calculus

**§8.4, `paper/sections/proofs.tex:146–152` (now 121–127).** The example above this paragraph is correct. The general claim that a second processor could observe order only by reading cells it does not own is false. A processor can read a cell owned by its thread even when a different processor wrote it. `theories/OwnedCalculus.v:35–39` allows exactly this.

**Checked counterexample** (`Observe` below). Use §9's histories and let the thread own both cells. Write `C(l,v)` for a cell and `⋉` for strong temporal conjunction. Take

```text
D = H(1)
F = H(2) ∧ C(2,1)
J = emp
{ D ⋉ F }  r := [1] on processor 2  { r = 1 }
```

I derived this triple with `OwnedConsequence`, `OwnedFrameSP` and `OwnedLoadAny`. The extra conjunct tells us the flag is in the heap. Its history therefore supplies processor 1's mark. The common temporal split forces the earlier data write to have drained, so we own the data cell at 1. A concrete step returns 1. Replacing `⋉` with `*` makes the triple **invalid**. Keep data 0 and flag 1 in the heap with the data write pending on processor 1. Processor 2 reads 0. The proofs are `observe`, `good_read`, `bad_read` and `weak_invalid`.

This distinguishes two initial assertions. It does not derive the §9 concurrent protocol or explain how to learn that the flag flushed while somebody else owns it.

**Suggested wording.** “In this example the order appears in the resulting buffer specification. The lock calculus can exploit order among cells a thread owns. Section 9 lets a reader use order while the cells remain in a shared invariant, without acquiring the lock.”

### 2. The corollary for commands starting from emp drops register freshness

**§6, `paper/sections/calculus.tex:81–85,92–94` (now 79–83,90–92), §7, `paper/sections/results.tex:45–47` (now 43–45).** The displayed rules are fine. “Extends any history” and “for every command” need the frame variable condition. See `theories/CommonRules.v:14–17,38–41`, `CommonRightFrame.v:116–119` and `Specifications.v:36–38`.

**Checked counterexample** (`Frame.stale_register`). With two processors and `J = emp`, derive `{emp} x := 1 {emp}`. Take `R = (x = 0 ∧ emp)`. Starting at zero on empty memory, the assignment terminates at one. No split can satisfy `R ; emp`. The claimed extension is semantically invalid even though the command is store-free and unlock-free.

**Suggested wording.** “For every command c and every R whose free variables c leaves unchanged, a derivation from emp to Q gives one from R to R ; Q.” Keep this qualification for both strong frame rules. In §7 introduce the paragraph with “For J in the invariant fragment, subject to each rule's variable condition …”. Only the intermediate upgrade to overlap safety in `OwnedOverlapProjection.v:231–250` is independent of the fragment. The full frame lemmas require it. The store counterexample at `OrderedStore.v:132–143` rules out deleting the store guard wholesale. It does not make store-freedom necessary for every instance.

### 3. The four-way incompatibility needs a history that the transfer actually falsifies

**§3.3, `paper/sections/wrong.tex:154–175,185–193` (now 86–107,117–125).** I accept the proposition. `theories/ReviewObstructions.v:17–30` needs a run from a model of `R ; P` to a nonmodel of R. The paragraph after it drops this link. Having some overlapping histories and some transfer-out contracts does not supply such a run.

**Checked scope test** (`Scope`). A tiny logic has one transferable cell z and one private cell x. Composition requires disjoint ownership of z and permits later values of x to overwrite earlier ones. Its one command gives away z, preserving x. Unrestricted temporal framing, consequence, the right unit, adequacy, a live transfer to emp and genuine overlap on x all coexist. This tests the generalization alone. The concrete stale-history example in the paper remains a problem.

**Suggested wording.** “With consequence and the right unit, unrestricted temporal framing is incompatible with a transfer to emp whenever some admitted earlier history composes with the precondition and becomes false on a terminating run.” For the repair say “we exclude potential overlap with the invariant when the command contains a release.” This is a sufficient test over all models, more conservative than checking the cells actually returned on one run.

### 4. Full marks explain only part of the difference between the calculi

**§3.3, `paper/sections/wrong.tex:195–198`, §6, `calculus.tex:102–121`, §9, `dekker.tex:41–50,60–77`.** The explanation of acquisition is directionally correct. `theories/OwnedRules.v:93–104` gives the payload the local marks **plus** the acquirer's mark. An acquisition cannot grant arbitrary foreign marks. A thread can already have other marks. The fragment also ensures a lock-free, buffer-free pool and supports changing marks on the same memory (`InvariantFragment.v:89–92,123–127`). Release returns J at full marks (`OwnedRules.v:205–224`). Flush attribution relies on an empty pool buffer (`OwnedAdequacy.v:8–19,31–47`). In machine terms, unlock **requires** an empty issuing buffer. Separate flush steps drain it (`OperationalSemantics.v:32–39,66–67`).

The revision at `fabe4fd`, `dekker.tex:75–78`, already adds the pending-write reason. I agree with that change. At line 49, disjoint external frames are common to both public judgments (`OwnedSafety.v:94–97`, `BufferedPoolCandidate.v:74–81`). The difference is which frame rules are available.

**Suggested wording.** “Acquisition must preserve J with the thread's existing marks plus the acquirer's mark. The lock proof also keeps pending writes out of the pool. The buffered proof interprets the pool at full marks before and after each step, checks each transfer against the thread's own mark budget, and accounts for pool flushes explicitly. Both judgments use disjoint external frames. Only the lock calculus has temporal frame rules.”

### 5. State the stage and the quantifier in the message-passing explanation

**§9, `paper/sections/dekker.tex:101–118,124–127`, Appendix H, `appendix.tex:621–645` (now 645–669).** The displayed pair of histories describes the data and flag component of stage three. The whole pool also contains tokens. Stage four already has flag 1, but conflicts with the first load's private p. “The fourth could not be reached” sounds like a machine reachability claim. The weakened invariant still includes good states. The failure is universal preservation on one extra input.

**Suggested wording.** “While the reader holds p, only stage three can return flag 1. Replacing strong conjunction by spatial conjunction admits an additional input on which the flag load returns 1 but no legal split restores J and gives the reader q.” For the table say “Each row uses one atomic premise, with framing and consequence as needed.” The second load has two proof branches.

The clarification about the temporal half at `fabe4fd`, `dekker.tex:125–130`, is useful. For many **distinct constant** addresses, the finite inequalities are still automatic. Say “For symbolic addresses we would need evidence of distinctness wherever the bounds alone do not establish it.”

### 6. Update two source comments and share the projection proof

**`theories/OwnedCalculus.v:9–12,88–90` and `TemporalFrameAddresses.v:26–29`.** The constructor comment now omits semantic apartness. Say “Constructors use syntactic side conditions, entailments and address apartness. None assumes command safety or validity.” Change “constant addresses” to “distinct constant addresses.” Equal constants are an immediate counterexample to the comment, and the theorem correctly requires the inequalities.

**`theories/OwnedOverlapProjection.v:167–210,214–225,243–248` and `TemporalFrameApart.v:16–69`.** Move the general projection proof into `OwnedOverlapProjection.v`, where its dependencies already live. Use it at both call sites. Keep the old signature as a one-line wrapper if clients need it. Retain `unlock_free_step` for the residual command and the no-release fact used by `pool_compatible_after`. Projection itself works through unlock. Restoring the pool is where the cases differ. I would make this refactor and add the examples below as regressions in a separate change.

## What I accept and why

### Temporal framing

**Keep the semantic condition and both alternatives** (`theories/TemporalFrameApart.v:12–14,85–131,156–166`). The same **resulting** stack is used for R and J. Future closure and the variable condition preserve R there. In the free phase, the new pool supplies an actual full model of J. In the held phase it is empty. The external frame is handled separately by the old disjointness and footprint bound. This covers buffered addresses as well as heap cells. I see no need for a satisfiability premise. An impossible R gives no framed starts. An impossible J rules out a free-pool start or successful restoration, although held environments can still exist. A stack-specific contradiction is equally harmless.

The address lists are a good derived interface (`AssertionDerivation.v:27–51`, `TemporalFrameAddresses.v:9–43`). A guard establishes apartness for **guarded R**. Dropping it needs a proof of its tests, and the variable condition covers the guard too. Requiring lists in the constructor would lose examples such as a cell at 1 against `∃v. C(2,v)`. The invariant fragment permits this existential, while the address grammar has no general existential rule. Conversely, an unlock-free skip can frame R equal to a satisfiable nonempty J even though apartness fails. For a live free-pool variant use `J = emp ∨ R` and choose the empty pool. The old release counterexample at `OwnedNecessity.v:97–125` still explains why one cannot drop both tests.

**A live critical section** (`Frame.read_small`, `across`, `needs_right`, `live`). Let J be cell 2 at 0, R cell 1 at 0, and X processor 1's write of 1 to cell 1. On processor 1 run `lock; r := [1]; unlock`. First derive `{X} c {X ∧ r = 1}`. Frame the whole derivation once to get `{R ; X} c {R ; (X ∧ r = 1)}`. R and X overlap, so neither spatial nor strong framing can set R aside this way. The command contains unlock. The checked run starts with the write pending, flushes it before acquisition, reads 1 and releases. This demonstrates a useful proof step. It makes no claim that a longer derivation using other rules is impossible.

### Arbitrary buffered invariants

**Accept `buffered_calculus_sound` and `buffered_derivation_adequacy`** (`theories/BufferedPoolCalculus.v:12–85`). I found no counterexample. The invariant is unrestricted as a formula. Adequacy still requires a full pool model, a spatial split and a free whole memory. The atomic premise quantifies over every such input, requires non-abort and checks every program successor on the new stack (`BufferedPoolCandidate.v:23–42,89–104`). The update budget is relative to the original local resource. A pool flush has its own case (`BufferedPoolResources.v:11–17,69–99`). Wands range over futures, which is essential here (`PersistentAssertions.v:26–34,108–124`).

| Attempt | Result checked in `Awkward` |
| --- | --- |
| Bare `x = 0` | Assigning 1 fails the atomic premise on an enabled empty-memory input. The derived assignment rule separately requires freshness. |
| Pure true | A full pool with a pending write really satisfies it. Full marks do not mean that the buffer is empty. |
| `emp −∗ H(1)` | A full pending pool satisfies the wand and the actual single-write flush preserves it. |
| Barrier 1 | It holds on the full empty pool and fails on the same bare, unmarked local memory. |
| Lock 1 | It cannot be a free pool on the two-processor instance. On the singleton domain it holds on free empty memory because the blocked set is empty. No lock operation is available. |
| False | There is no full pool witness. Even a vacuous atomic premise cannot produce an adequacy instance. |

The limits in `paper/sections/dekker.tex:129–141` agree with `BufferedPoolResources.v:105–113`, `BufferedPoolLimitations.v:53–85` and `BufferedPoolBarriers.v:18–61`. Initial barriers need active processors and change no machine memory. They supply marks, never a missing cell.

### Unfenced message passing

**Accept the program, derivation and machine theorem.** `theories/ExecutionExamples.v:6–19` and `UnfencedMessagePassing.v:10–13,24–44` give exactly the following mapping.

| Paper | Checked instance |
| --- | --- |
| Writer | Processor 1 stores 1 to data address 1, then 1 to flag address 2. |
| Reader | Processor 2 loads address 2 into register 0, then address 1 into register 1, unconditionally. |
| Writer tokens a, b, c | Cells 3, 4, 5, respectively. |
| Reader tokens p, q | Cells **7, 6**, respectively. All five tokens are zero-valued and absent from the program. |

`UnfencedMessagePassingAdequacy.v:38–75` starts from exactly two zeroed cells, empty buffers, no blocked processors and arbitrary registers. Every finite execution ends at a non-aborting configuration. Only at termination does register 0 equal to 1 imply register 1 equal to 1. The proof extends the run by the token heap, preserves the register trace, and uses the residual access bound to lift a hypothetical abort. Lines 77–109 separately witness a terminating 1/1 execution from registers initialized to −1. There is no progress claim.

**The impossible post is sound.** `BufferedDekkerResources.v:127–156,198–219,230–249,364–397` gives three ordered shapes, with the pending-data/flushed-flag case excluded by the later mark. The stages contribute 1 + 2 + 3 + 1 images. `BufferedDekkerVerification.v:31–46,115–156` checks actual results for each disjoint input. A failed load cannot use the `None` escape because `access_ok` must hold first. A nonbinary result fails `result_ok`. With q held, exactly the received image survives, and its data load returns 1. I computed that the zero description fails `checked`, the real certificate passes, and making the actual result impossible makes the certificate fail (`Awkward.checks`). The syntactic zero branch left in the post is eliminated by spatial exclusivity at 6 (`UnfencedMessagePassing.v:68–73,83–96`).

**Both replacement questions have checked answers** (`Probe`). `WriteOrder.v:41–52,121–141` alone concerns the two histories. I tested the full token protocol.

* **Spatial fails.** `spatial_refuted` proves the negation of the first flag load's actual `buffered_atomic_premise` after changing only the pair in stage three. Put a, b, q in the pool with data 0, flag 1 and processor 1's pending data write. Give the reader p. The writer's c can stay outside this frameless premise. The load returns 1 without changing memory. The reader must get q, excluding stages one through three. Stage four requires heap data 1, a contradiction. No appeal to certificate rejection or reachability is needed.
* **Plain temporal works.** `hist_bound` supplies lists [1,1] and [2,2]. All four tests reduce to true. `CommonAddresses.v:89–106` gives the strong split, and projection gives the converse. `equivJ` lifts this to the whole invariant on every resource. `transport` converts both the initial and restored pool obligations. I replayed all five atomic uses and the parallel rule to obtain `plain_derived` with the original precondition, program and postcondition. This reuses the existing certificates. It does not require a new description constructor.

### Remaining paper checks

* **§6, `paper/sections/calculus.tex:4–55,110–160,178–187`.** The 22 constructors, fragment grammar and 52 assertion constructors match `theories/OwnedCalculus.v:13–98`, `InvariantFragment.v:79–87` and `AssertionDerivation.v:56` onward. As Appendix D specifies, lock owners are positive constants. The tailed loads, points-to rules and wrapper agree with `OwnedDerivedRules.v:64–90`, `OwnedPointsToRules.v:136–165` and `OwnedAlternativeRules.v:94–107`.
* **§7, `results.tex:4–30,49–69`.** Soundness and adequacy agree with `OwnedCalculus.v:100–145`. “Two” means at least two distinct active processors. `OwnedNecessity.v:173–180,278–285` refutes dropping each hypothesis wholesale. Carry both into SHARE (`OwnedShare.v:162–171`) and the emp restoration result (`OwnedExecution.v:71–82`). The latter starts in an actual disjoint environment with a lock-free external frame. Syntactic absence of a lock atom fails (`OwnedAlternativeCounterexamples.v:107–137`). The stronger phrase “must be semantic” could read “omitting lock atoms alone is insufficient.” A sufficient syntactic fragment is possible (`OwnedShareAdequacy.v:11–17`).
* **§8.4, `proofs.tex:127–144`.** `OrderedStore.v:19–43,121–162` supports the release/store derivation, concrete pending trace, and invalidity and underivability of the **store alone** from spatial input. The write atoms also permit flushing. The trace witnesses the all-pending case.
* **§9, `dekker.tex:16–35,52–88`.** The two original daring rules have valid-premise counterexamples, and the load extension breaks adequacy (`DaringCounterexamples.v:118–136,187–201,289–303`). The separate 16-rule judgment and the fenced and unfenced Dekker results match `BufferedPoolCalculus.v:12–49` and `BufferedDekkerAdequacy.v:75–109`.

## Replaying the additional checks

The five expandable blocks are standalone review experiments. From the repository root, the following runs them against a fresh export without writing to the checkout. The example names above refer to the block titles.

```sh
set -e
work=$(mktemp -d)
git archive 607bcbf theories _CoqProject Makefile | tar -x -C "$work"
awk -v dir="$work" '
  /^<!-- [A-Za-z]+[.]v -->$/ {file = dir "/" $2}
  /^```coq$/ {copying = 1; next}
  /^```$/ && copying {close(file); copying = 0; next}
  copying {print > file}
' review/fresh-look-review.md
cd "$work"
make -j6 check
for file in Observe.v Frame.v Scope.v Awkward.v Probe.v; do
  rocq compile -Q theories WMLR "$file"
done
```

<details>
<summary>Observe — A register result that depends on order</summary>

<!-- Observe.v -->

```coq
From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation OperationalSemantics ExecutionExamples Assertions AssertionSemantics
  PersistentAssertions PersistentRules SpatialExchange TemporalSafety InvariantFragment
  OwnedSafety OwnedCalculus OwnedContainerEntailments BufferedDekkerResources WriteOrder.
Import ListNotations.
Local Open Scope Z_scope.
Definition D := hist 1%positive.
Definition F := A.And (hist 2%positive) (writer_points_to (EVal 2) (EVal 1)).
Definition see := load_command 2 1 0%nat.
Definition report := A.Pure (BEq (EVar 0%nat) (EVal 1)).
Theorem observe : owned_derivation two_processors A.Emp (A.Strong D F) see report.
Proof.
  eapply OwnedConsequence with
    (pre':=A.Spatial F (writer_points_to (EVal 1) (EVal 1))).
  - intros s r (a & b & [Sp [_ [_ [Bar _]]]] & A & [B C]).
    exists b,a; split; [apply spatial_comm,Sp |split; [split;assumption|]].
    apply (container_history_drained _ _ _ 1%positive 1%positive 1).
    + destruct A as (u & v & T & H & W). exists u,v; split; [exact T|].
      split; [exact (container_cell_some _ 1%positive 0 s u H)|exact W].
    + apply Bar. destruct (hist_shape _ _ _ _ B) as [_ [[_ N]|[_ M]]]; [|exact M].
      destruct (writer_points_to_shape _ _ _ _ _ C) as (l & i & _ & _ & _ & E & _).
      contradiction (N (E _)).
  - apply OwnedFrameSP; [apply OwnedLoadAny|]; vm_compute; intuition congruence.
  - intros s r (a & b & _ & _ & [_ H]); exact H.
Qed.

Definition badpair := BD.join (BD.history 1%positive 0 false 1) (BD.cell 2%positive 1).
Definition goodpair := BD.join (BD.cell 1%positive 1) (BD.cell 2%positive 1).
Example bad_read s : persistent_models two_processors s (BD.full badpair) (A.Spatial D F) /\
  step two_processors see (State s (BD.mem badpair)) halt (State (update s 0%nat 0) (BD.mem badpair)).
Proof.
  split.
  - exists (BD.full (BD.history 1%positive 0 false 1)), (BD.full (BD.cell 2%positive 1)).
    split; [split; [apply BD.join_spatial; reflexivity|intros i; cbn; tauto]|].
    split; [exact (proj1 (BD.full_history s 1%positive 0 false 1))|].
    split; [exact (proj2 (BD.full_history s 2%positive 0 false 1))|apply BD.full_cell].
  - eapply StepPrimitive with (i:=2%positive); [reflexivity|].
    apply PrimitiveLoad; [right; reflexivity |intros H; exact H|reflexivity].
Qed.

Example good_read s : persistent_models two_processors s (BD.full goodpair) (A.Strong D F) /\
  step two_processors see (State s (BD.mem goodpair)) halt (State (update s 0%nat 1) (BD.mem goodpair)).
Proof.
  split.
  - exists (BD.full (BD.cell 1%positive 1)), (BD.full (BD.cell 2%positive 1)).
    split; [apply BD.strong_join; [reflexivity|reflexivity|intros; apply BD.cell_buffers]|].
    split; [exact (proj2 (BD.full_history s 1%positive 0 false 1))|].
    split; [exact (proj2 (BD.full_history s 2%positive 0 false 1))|apply BD.full_cell].
  - eapply StepPrimitive with (i:=2%positive); [reflexivity|].
    apply PrimitiveLoad; [right; reflexivity |intros H; exact H|reflexivity].
Qed.
Print Assumptions observe.
Print Assumptions bad_read.
Print Assumptions good_read.
From WMLR Require Import Safety RepairedExamples OwnedAcceptance OwnedAdequacy.
Theorem weak_invalid :
  ~ owned_valid two_processors A.Emp (A.Spatial D F) see report.
Proof.
  intro V. destruct (bad_read initial_registers) as [P Step].
  assert (J : persistent_full_satisfies two_processors initial_registers empty_memory A.Emp).
  { exists (exist _ _ (empty_full_valid two_processors)); split; [reflexivity|].
    split; [intros;reflexivity|]. split; [intros;reflexivity|intros i H; exact H]. }
  destruct (owned_valid_adequacy _ _ _ _ _ 1%nat initial_registers (BD.mem badpair) halt
    (update initial_registers 0%nat 0) (BD.mem badpair) (BD.full badpair) empty_memory
    acceptance_two_active InvariantEmp V P J ltac:(intros i H; exact H)
    (proj1 (spatial_empty_left (proj1_sig (BD.full badpair))))
    ltac:(eapply ExecuteNext; [exact Step|constructor])) as [_ K].
  destruct (K ltac:(eexists;reflexivity)) as (l & p & _ & F0 & _). discriminate.
Qed.
Print Assumptions weak_invalid.
```

</details>

<details>
<summary>Frame — A critical section and the missing freshness condition</summary>

<!-- Frame.v -->

```coq
From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  OperationalSemantics ExecutionExamples Assertions AssertionSemantics
  PersistentAssertions PersistentRules Safety TemporalSafety RegionalResources
  OwnedSafety InvariantFragment OwnedAcceptance OwnedCalculus OwnedAdequacy
  OwnedRules OwnedDerivedRules OwnedAssertionRules AssertionDerivation AssertionDerivedRules
  AssertionUnits TemporalFrameApart TemporalFrameAddresses CommandGuards WriteOrder
  RepairedExamples BufferedDekkerResources.
Import ListNotations.
Local Open Scope Z_scope.
Definition X := A.LeadsTo (EVal 1) (EVal 1) (EVal 1).
Definition R := writer_points_to (EVal 1) (EVal 0).
Definition J := writer_points_to (EVal 2) (EVal 0).
Definition Q := A.And X (A.Pure (BEq (EVar 0%nat) (EVal 1))).
Definition K := A.Spatial (A.Lock (EVal 1)) J.
Definition read_locked := C.Seq acceptance_acquire (C.Seq (load_command 1 1 0%nat) acceptance_release).
Lemma read_small : owned_derivation two_processors J X read_locked Q.
Proof.
  eapply OwnedSequence with (middle:=A.Spatial K X).
  - eapply owned_assertion_consequence.
    + apply (AssertUnitRight two_processors SepSpatial Backward).
    + apply OwnedFrameSP; [apply (OwnedLock _ _ 1%positive)|intros x H; contradiction].
    + eapply AssertTrans; [apply AssertSpatialComm |].
      apply (AssertSeparateMono two_processors SepSpatial);
        [apply assert_derive_barrier_suffix |apply AssertRefl].
  - eapply OwnedSequence with (middle:=A.Spatial K Q).
    + apply OwnedFrameSP; [apply OwnedLoad |]; vm_compute; intuition congruence.
    + eapply owned_assertion_consequence; [apply AssertSpatialComm | |].
      * apply OwnedFrameSP; [apply owned_assertion_return_invariant |intros x H; contradiction].
      * apply (AssertUnitRight two_processors SepSpatial Forward).
Qed.

Theorem across : owned_derivation two_processors J (A.Temporal R X) read_locked (A.Temporal R Q).
Proof.
  apply OwnedFrameTM; [right |apply read_small |vm_compute; intuition congruence].
  eapply address_guard_apart_valid; [apply GuardBoth; apply AddrCell|].
  intros s b [<-|[]]; reflexivity.
Qed.

Example needs_right : ~ unlock_free read_locked.
Proof. intros [_ [_ H]]; exact H. Qed.

Definition pool := BD.cell 2%positive 0.
Definition loc := BD.history 1%positive 0 false 1.
Definition start := BD.mem (BD.join pool loc).
Example live s :
  persistent_full_satisfies two_processors s (BD.mem pool) J /\
  persistent_models two_processors s (BD.full loc) (A.Temporal R X) /\
  memory_spatial (BD.mem pool) (resource_memory two_processors (BD.full loc)) start /\
  lock_free start /\
  exists n t f, execution two_processors n read_locked s start halt t f /\ t 0%nat = 1.
Proof.
  split; [exists (BD.full pool); split; [reflexivity |apply BD.full_cell]|].
  split; [exact (proj1 (BD.full_history s 1%positive 0 false 1))|].
  split; [exact (BD.join_spatial pool loc eq_refl) |]. split; [intros i H; exact H|].
  set (fl := flush_write start 1%positive 1%positive 1 []).
  set (ac := acquire two_processors fl 1%positive).
  set (t := update s 0%nat 1).
  eexists; exists t, (release ac); split; [|reflexivity].
  eapply ExecuteNext with (middle:=fl) (t:=s).
  { apply StepFlush; eapply FlushWrite with (i:=1%positive); [left; reflexivity |intros H; exact H |reflexivity]. }
  eapply ExecuteNext with (middle:=ac) (t:=s).
  { apply StepSeq. eapply StepPrimitive with (i:=1%positive); [reflexivity|].
    apply PrimitiveLock; [left; reflexivity|reflexivity|intros i H; exact H]. }
  eapply ExecuteNext; [apply StepSeqDone|].
  eapply ExecuteNext with (middle:=ac) (t:=t).
  { apply StepSeq. eapply StepPrimitive with (i:=1%positive); [reflexivity|].
    apply PrimitiveLoad; [left; reflexivity |intros [_ H]; apply H; reflexivity|reflexivity]. }
  eapply ExecuteNext; [apply StepSeqDone|].
  eapply ExecuteNext; [|constructor].
  eapply StepPrimitive with (i:=1%positive); [reflexivity|].
  apply PrimitiveUnlock; [left; reflexivity|reflexivity|].
  split; [left; reflexivity|intros i; reflexivity].
Qed.
Print Assumptions across.
Print Assumptions live.
Definition set1 := C.Prim (C.Common (S.Assign 0%nat (EVal 1))) (EVal 1).
Definition old := A.And (A.Pure (BEq (EVar 0%nat) (EVal 0))) A.Emp.
Theorem stale_register :
  owned_derivation two_processors A.Emp A.Emp set1 A.Emp /\
  ~ owned_valid two_processors A.Emp old set1 (A.Temporal old A.Emp).
Proof.
  split.
  - exact (OwnedAssign two_processors A.Emp A.Emp 0%nat (EVal 1) (EVal 1)
      ltac:(intros H; contradiction)).
  - intro V. set (s := fun _ : ident => 0). set (t := update s 0%nat 1).
    assert (Step : execution two_processors 1 set1 s empty_memory halt t empty_memory).
    { eapply ExecuteNext; [|constructor].
      eapply StepPrimitive with (i:=1%positive); [reflexivity|apply PrimitiveAssign; left; reflexivity]. }
    assert (J0 : persistent_full_satisfies two_processors s empty_memory A.Emp).
    { exists (exist _ (Generalized empty_memory two_processors) (empty_full_valid two_processors)); split.
      - reflexivity.
      - split; [intros; reflexivity|]. split; [intros; reflexivity|intros i H; exact H]. }
    destruct (owned_valid_adequacy _ _ _ _ _ 1%nat s empty_memory halt t empty_memory (bare_resource two_processors) _
      acceptance_two_active (InvariantEmp) V (conj eq_refl (bare_resource_models two_processors s)) J0
      ltac:(intros i H; exact H) (proj1 (spatial_empty_right empty_generalized)) Step) as [_ End].
    destruct (End ltac:(eexists;reflexivity)) as (l & p & _ & (a & b & _ & [F _] & _) & _).
    discriminate.
Qed.
Print Assumptions stale_register.
```

</details>

<details>
<summary>Scope — A model with private overlap and a separate transfer</summary>

<!-- Scope.v -->

```coq
From Stdlib Require Import Bool.
(* z is transferable. Private x keeps the later of two values. *)
Definition state := (bool * option bool)%type.
Definition pred := state -> Prop.
Definition later (x y : option bool) := match y with Some _ => y | None => x end.
Definition seq (P Q : pred) : pred := fun s =>
  exists a b x y, P (a,x) /\ Q (b,y) /\ (a = true -> b = false) /\
    s = (orb a b, later x y).
Definition emp : pred := fun s => s = (false,None).
Definition z : pred := fun s => s = (true,None).
Definition run (s t : state) := fst s = true /\ t = (false,snd s).
Definition triple (P Q : pred) := forall s, P s -> fst s = true /\ Q (false,snd s).
Lemma frame R P Q : triple P Q -> triple (seq R P) (seq R Q).
Proof.
  intros H s (a & b & x & y & A & B & D & ->).
  destruct (H _ B) as [E F]. cbn in E,F. subst b.
  destruct a; [discriminate (D eq_refl)|].
  split; [reflexivity|]. exists false,false,x,y. auto.
Qed.

Lemma unit_right R s : seq R emp s -> R s.
Proof.
  intros (a & b & x & y & A & B & D & ->). unfold emp in B.
  injection B as -> ->. destruct a; exact A.
Qed.

Lemma consequence (P P' Q Q' : pred) : (forall s, P s -> P' s) ->
  triple P' Q' -> (forall s, Q' s -> Q s) -> triple P Q.
Proof. intros L H R s A. destruct (H _ (L _ A)); auto. Qed.

Lemma adequate P Q s t : triple P Q -> P s -> run s t -> Q t.
Proof. intros H A [_ ->]. exact (proj2 (H _ A)). Qed.

Example coexist : triple z emp /\ run (true,None) (false,None) /\
  seq (fun s => s = (false,Some false)) (fun s => s = (false,Some true)) (false,Some true).
Proof.
  split; [intros s ->; split; reflexivity|].
  split; [split;reflexivity|]. exists false,false,(Some false),(Some true). auto.
Qed.
Print Assumptions frame.
Print Assumptions coexist.
```

</details>

<details>
<summary>Awkward — Invariant probes and the impossible post</summary>

<!-- Awkward.v -->

```coq
From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation OperationalSemantics ProgramSteps ExecutionExamples Assertions
  AssertionSemantics PersistentAssertions PersistentRules TemporalSafety RegionalResources
  AssertionUnits InvariantFragment RepairedExamples BufferedPoolCandidate BufferedPoolCalculus
  BufferedDekkerResources WriteOrder UnfencedMessagePassing BufferedDekkerVerification.
Import ListNotations.
Local Open Scope Z_scope.

Definition once := fun i : processor => i = 1%positive.
Example singleton_lock s : persistent_full_satisfies once s empty_memory (A.Lock (EVal 1)).
Proof.
  exists (exist _ _ (empty_full_valid once)); split; [reflexivity|].
  split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [reflexivity|]. intros i; split; [intros H; contradiction|intros [E N]; contradiction].
Qed.

Example no_lock s p : persistent_full_satisfies two_processors s p (A.Lock (EVal 1)) ->
  ~ lock_free p.
Proof.
  intros (r & E & [_ [_ [_ B]]]) Free. rewrite E in B.
  apply (Free 2%positive), B; split; [right;reflexivity|discriminate].
Qed.

Example no_pool active s p : ~ persistent_full_satisfies active s p (A.Pure BFalse).
Proof. intros (r & _ & F); discriminate. Qed.

Example barrier s :
  persistent_full_satisfies two_processors s empty_memory (A.Barrier (EVal 1)) /\
  ~ persistent_models two_processors s (bare_resource two_processors) (A.Barrier (EVal 1)).
Proof.
  split.
  - exists (exist _ _ (empty_full_valid two_processors)); split; [reflexivity|].
    split; [exact (bare_resource_models two_processors s)|right;left;reflexivity].
  - intros [_ [N|N]]; [apply N;left;reflexivity|exact N].
Qed.

Definition W := A.SpatialWand A.Emp (hist 1%positive).
Definition pending := BD.history 1%positive 0 false 1.
Definition later := flush_write (BD.mem pending) 1%positive 1%positive 1 [].
Lemma wand_start s : persistent_full_satisfies two_processors s (BD.mem pending) W.
Proof.
  exists (BD.full pending); split; [reflexivity|].
  intros u Fut a out Ha Sp. apply (proj1 (assertion_unit_spatial_left _ _ _ _)).
  exists a,u; split; [exact Sp|]. split; [exact Ha|].
  eapply persistent_assertion_flushing_closed; [exact Fut|].
  exact (proj1 (BD.full_history s 1%positive 0 false 1)).
Qed.

Example wand_flush s : persistent_full_satisfies two_processors s later W.
Proof.
  eapply persistent_full_flushing_closed; [|exact (wand_start s)].
  econstructor; [eapply FlushWrite with (i:=1%positive);
    [left;reflexivity|intros H; exact H|reflexivity]|constructor].
Qed.

Example true_pending s :
  persistent_full_satisfies two_processors s (BD.mem pending) (A.Pure BTrue).
Proof. exists (BD.full pending); split; reflexivity. Qed.

Definition test := A.Pure (BEq (EVar 0%nat) (EVal 0)).
Example spoils_test : ~ buffered_atomic_premise two_processors test A.Emp
    (S.Assign 0%nat (EVal 1)) (EVal 1) A.Emp.
Proof.
  intros [_ At]. set (s := fun _ : ident => 0).
  assert (J : persistent_full_satisfies two_processors s empty_memory test).
  { exists (exist _ _ (empty_full_valid two_processors)); split; reflexivity. }
  destruct (At s (bare_resource two_processors) empty_memory empty_memory
    (bare_resource_models _ _) J (proj1 (spatial_empty_right empty_generalized))
    ltac:(intros i H; exact H)) as [_ K].
  assert (Step : program_step two_processors OrdinaryAction
    (C.Prim (C.Common (S.Assign 0%nat (EVal 1))) (EVal 1))
    (State s empty_memory) halt (State (update s 0%nat 1) empty_memory)).
  { eapply ProgramPrimitive with (p:=C.Common (S.Assign 0%nat (EVal 1))) (i:=1%positive);
      [reflexivity|apply PrimitiveAssign; left;reflexivity]. }
  destruct (K _ _ _ _ Step) as (l & p & _ & _ & (r & _ & F) & _). discriminate.
Qed.

Example checks :
  length (BD.images MP.invariant) = 7%nat /\
  filter (fun p => BD.apart p (BD.only_image (MP.token 6))) (BD.images MP.invariant)
    = [BD.only_image MP.received] /\
  BD.checked (MP.saw_data (Some 0)) = false /\
  BDV.certificate MP.invariant (MP.token 6) (BDV.Load true 1%positive 1%nat)
    (fun _ => MP.impossible) = false /\
  BDV.certificate MP.invariant (MP.token 6) (BDV.Load true 1%positive 1%nat)
    MP.saw_data = true.
Proof. repeat split; reflexivity. Qed.
Print Assumptions wand_flush.
Print Assumptions spoils_test.
Print Assumptions checks.
```

</details>

<details>
<summary>Probe — The failed spatial premise and the full plain temporal derivation</summary>

<!-- Probe.v -->

```coq
From Stdlib Require Import List ZArith.
From WMLR Require Import Expressions Languages Machine BufferRelations Separation
  RepairedSeparation OperationalSemantics ProgramSteps Assertions AssertionSemantics
  ConcreteAssertions PersistentAssertions PersistentRules SpatialExchange TemporalSafety
  InvariantFragment ExecutionExamples BufferedPoolCandidate BufferedPoolCalculus
  BufferedDekkerResources BufferedDekkerVerification UnfencedMessagePassing
  WriteOrder AssertionDerivation AssertionLogicalRules CommonAddresses.
Import ListNotations BD.
Local Open Scope Z_scope.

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

Theorem spatial_refuted :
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
Print Assumptions spatial_refuted.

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

Theorem plain_derived : plain_derivation (A.Spatial (MP.own 3) (MP.own 7)) mp_unfenced
  (A.Spatial (MP.own 5) MP.reader_post).
Proof.
  apply BufferedParallel; [apply plain_writer |apply plain_reader | | |];
    vm_compute; intuition congruence.
Qed.
Print Assumptions plain_derived.
```

</details>
