# Review of the derived spinlock — `8499814`

I found no soundness defect in the stated adequacy or client theorems. The most consequential problem is the scope of the informal reduction claim. The formal simulation can actually be made stronger **on its stated class of programs**. The lock rules can also be generalized, but not by simply erasing all their side conditions.

Locations below refer to `8499814fcc8654abd8e136c5f6335ee79843cb0d`; `.v` paths are relative to `theories/`. **Checked** denotes a Rocq experiment in a separate copy, **read** an argument from the committed definitions/proofs, and **by hand** an unmechanized example or proposed change.

## 1. Balanced lock syntax is not the reduction hypothesis (Q1, Q2, Q5, Q6)

**Read — `review/derived-spinlock.md:41–46,65–69`; `AtomicBlocks.v:61–83,122–149`; `BlockReduction.v:335–352,550–569`.** The prose says that enclosing every lock/unlock pair around a body suffices, subject to safety. That omits restrictions essential even to interpreting the safety premise. `structured` requires a sequential `solo_body` (choice and loops allowed, no nested machine locks or parallelism), the same literal processor on every non-skip primitive in it, and, at **each** parallel node, both directions of modifies/free-variable separation **and** `processors_apart`. The stack is shared. Distinct processors alone do not isolate registers. `avoids` also rejects a nonliteral annotation on *any* non-skip sibling primitive when checking against a block processor, even outside a block. Skip is exempt because its label is not executed.

**By hand.** Take an active `i`, unlocked memory and empty buffers. Wrap `Parallel (assert_i false) skip` in `block i`. The machine can lock, discard the leading skip and abort on the left. The raw solo relations have neither a parallel step nor a parallel abort; with an empty buffer they cannot even flush. Thus there is neither a `block_fault` nor a `block_run`. A safety test that only excluded `block_fault` would pass. This is **not** a counterexample to the development: `StructuredBlock` and `block_premise` (`BlockPoolRules.v:35–43`) both require `solo_body`. Keep those guards. Document the raw relations as meaningful only under that hypothesis, or package the body with its evidence in the public rule.

**Read — `AtomicBlocks.v:11–54,72–83`; `OperationalSemantics.v:10–101`; `BlockReduction.v:279–333,354–358`.** Within that boundary I found no missed machine fault. Solo reads require a positive address and forward from the buffer first; a store also checks accessibility before appending. A false assertion and an invalid load/store fault, including in the active head of a sequence; a false assumption, a disabled processor or a nonempty-buffer fence need not take a step and are not faults. The solo rules erase the processor tests because entry requires activity and the body fixes the label. FIFO flushes are possible even at a skip. Entry needs a free lock and an empty own buffer. `block_run` requires a skip and a drained own buffer at exit, restores a free lock and preserves the input buffers pointwise. `block_fault` instead permits **any finite prefix** ending in an abort, without requiring exit or a final drain. A necessary pre-lock flush is a separate block-machine transition, not a fault at the original entry state.

**Recommendation.** State the reduction for `structured` programs from related states (in particular, identical unlocked starts). Say “each finite execution has a no-longer block execution with a related endpoint.” An unfinished block need not appear yet; this is not trace equality, termination or a reverse simulation. Say explicitly which machine's safety is being assumed in the current statement.

## 2. Safety is unnecessary for simulation; adequacy is not circular (Q2)

**Checked — `BlockReduction.v:58–63,99–176,237–241,424–503,505–569`; `AtomicBlocks.v:287–297`.** `sibling_view` retains only one direction of heap absence. The substantive use of safety at `BlockReduction.v:136–137` rules out a store that succeeds concretely but would fault in the abstract state. That mismatch is impossible. I replaced the heap field with `forall loc, shared_heap m loc = None <-> shared_heap m0 loc = None`, removed the no-abort argument from sibling/context/related step transfer, and checked this stronger simulation in `Unconditional.v`:

```coq
Definition missing (state : solo) addr :=
  solo_heap state addr = None /\ forall val, ~ In (addr,val) (solo_buffer state).

Lemma missing_steps cmd before next after :
  solo_steps cmd before next after -> forall addr, missing before addr -> missing after addr.
Proof. induction 1; [auto | intros addr Habs; apply IHsolo_steps; eapply missing_step; eassumption]. Qed.

Theorem block_reduction active n c s m c' s' m' :
  execution active n c s m c' s' m' -> forall c0 s0 m0,
  related active c s m c0 s0 m0 -> structured c0 ->
  exists k c0' s0' m0', k <= n /\ block_execution active k c0 s0 m0 c0' s0' m0' /\
    related active c' s' m' c0' s0' m0'.
```

The one-step lemma uses `buffer_lookup_in` (as in `BlockPoolRules.v:51–56`): a store to a missing address could not have obtained its old value; a flush to it would require a buffered entry. The initially empty buffer gives `missing` at every initially absent location. The existing heap lemma supplies the converse. Sibling buffers agree, so failure of the abstract store's read would now contradict the concrete read. No equality of heap **values** is needed: blocked siblings can issue stores but cannot load, and their store values come from the stack.

**Read.** In `related`, the outside case has matching states and free locks. Inside, the abstract side retains the block at entry while the concrete side records a solo prefix; independent sibling steps are replayed on the abstract side. Lock, internal steps and holder flushes can stutter; unlock commits the block. `related_abort` transfers a concrete abort to the abstract endpoint; `related_terminal` rules out being inside and recovers state agreement. **Recommendation:** export the unconditional simulation separately, then derive the current *combined* theorem using `related_abort` and `block_program_safe` at the resulting `k ≤ n`. Do not delete safety from the no-abort conclusion.

**Read — `BlockPoolSafety.v:12–35,341–350`; `BlockPoolCalculus.v:39–113`; `Safety.v:132`.** The committed proof already avoids circularity. Derivation induction proves indexed **block** safety, including safety in future local resources and disjoint environments. For an arbitrary block execution, the execution lemma spends one index per transition, starting with enough for one more check at the endpoint; the empty outside frame cannot supply a flush. This yields no block abort for every prefix length, including zero, independently of reduction. Only then does adequacy invoke reduction on the original `execution` and transport terminal satisfaction. `block_derivation_adequacy` really does exclude original `abort` at every reachable finite endpoint. It requires a persistent local precondition, a **full** pool satisfying the invariant, a spatial split of the initial memory and a free machine lock. It assumes neither concrete safety nor fairness. The abstract parallel safety proof need not itself use processor separation; soundness also establishes the structure needed for reduction.

## 3. Release needs no fragment; acquire needs a weaker transfer property (Q4)

**Checked — `SpinLock.v:143–175,332,424,538`.** The only use of the fragment in `drained_exclusive` is to make **all** buffers empty for the final spatial join. After draining the two designated processors independently and applying `drained_use`, the two resulting `I` resources still have disjoint domains and free locks. Other buffers can simply be interleaved. In `Relaxed.v` I deleted the fragment shape extraction at line 158, used the following buffer field instead of `empty_buffers` at line 160, and discharged the interleaving goal at line 169 with `intros k; apply interleaves_app`:

```coq
(fun actor => buffers (resource_memory active a2) actor ++
              buffers (resource_memory active b2) actor)
```

This checked through the family rule, with **no** `invariant_fragment I`:

```coq
Theorem spin_release_family active locks actor flag I :
  In (flag, I) locks -> active actor -> exclusive active I ->
  block_derivation active (spin_pool locks) (drained (EVal (Z.pos actor)) I)
    (spin_release actor flag) A.Emp.
```

**Checked — `SpinLock.v:238–329,528`; `InvariantFragment.v:79–89`.** In `Transfer.v` I replaced the fragment through `spin_acquire_family` with this sufficient semantic hypothesis:

```coq
Definition transferable active actor I := forall st (src dst : resource active),
  resource_memory active src = resource_memory active dst ->
  (forall who, complete (proj1_sig dst) who <-> who = actor) ->
  persistent_models active st src I -> persistent_models active st dst I.
```

On success the protected component is lock-free by the input split and free whole, not by syntax. Instead of proving the pool buffers empty, prove `forall j, buffers pool j = buffers (resource_memory active a2) j` using the empty flag buffers and `interleaves_nil_left`. Retain those buffers in the returned local resource, joining them with the new empty-buffer flag cell via `interleaves_app`. Only the change to singleton acquirer marks needs `transferable`. This permits, for example, ordinary logical conjunction of two transferable assertions even though that constructor is outside the fragment. This is a sufficient condition, not a minimality result.

**By hand — `ConcreteAssertions.v:12–17`; `BufferedPoolCandidate.v:35–41`; `OwnedSafety.v:42–46`; `SpinLock.v:285–297,545–594`.** Do not conclude that *every* assertion works. Take distinct active `i,j`, `I = bar_j`, a full unlocked pool with flag 0 and empty buffers, and local `emp` with no marks. The pool admits the free branch: use the initialization construction with the empty barrier resource marked for `j` and a flushed flag write. A successful exchange by `i` would have to return `bar_j`, but the local mark budget can only retain old marks or earn `i`. Even pairing the barrier spatially with a separate fixed cell makes `I` exclusive without curing this obstruction. This concerns the exchange premise, not a nonderivability theorem about every possible proof. Initialization is a separate question: its proof uses empty buffers and lock freedom at line 550; the acquire experiment did not generalize it.

**By hand — `SpinLock.v:28–34,206–219,332`.** `exclusive` cannot just be erased from the release rule. Set `I = emp` and start with the free flag cell 0, all buffers empty and empty local state. `drained emp` holds, so a spurious release can enqueue 0 **over a heap 0**. With `emp` as post, the pool must absorb it. The held case needs 1; a pending release needs the earlier flag 1; a flushed release cannot account for this pending flag entry in the disjoint protected component. The invariant is not restored at the store step. Exclusivity rules out exactly the competing free resource here; a different design could require a separate exclusive holder token instead.

**Recommendation.** Generalize release outright; expose transferable acquire with the syntactic fragment as a convenient corollary. Keep initialization separate. Do not imply that membership of a finite list proves independence or realizability: `SpinLock.v:501–541` lifts through a spatial pool, so conflicting flag footprints can leave no initial model.

## 4. The limit example works, but state the missing initialization and the precise limit (Q5, Q6)

**Read — `BlockLimits.v:10–20,107–169`; `BlockPoolCalculus.v:30–37`.** In five steps the left thread locks, drops the leading skip and issues the 1; the right thread loads the forwarded 1 on the **same processor**, then drops its skip. Its assertion can abort before the restoring store of 0. No flush is needed. The theorem supplies both component derivations, the other parallel side conditions, failure of apartness and a real fault. It does not include the initial models needed to conclude that the weakened rule plus unchanged adequacy would be unsound.

**Checked.** In `Init.v` I supplied that bridge for every stack:

```coq
Lemma limit_init st : persistent_full_satisfies client_active st shared_memory zero_cell /\
  persistent_models client_active st (empty_resource_value client_active) (A.Spatial A.Emp A.Emp) /\
  memory_spatial shared_memory (resource_memory client_active (empty_resource_value client_active)) shared_memory /\
  lock_free shared_memory.
```

The pool goal is `destruct (cell_full_resource 1%positive 0%Z st) as (cell & Ecell & Hcell). exists cell; split; [exact Ecell |apply Hcell; reflexivity].` Split the local empty resource with `spatial_empty_left` and the whole with `spatial_empty_right` as in the client. Add this lemma to the example. Dropping only the rule premise would break the derivation-to-structure proof; the example does not refute reduction as stated, since `structured` independently excludes it. It establishes that **unrestricted removal** is unsound, not that `avoids` is weakest. A sibling doing only a same-processor assignment to an unrelated register is also rejected, without this forwarding hazard.

**Checked — `review/derived-spinlock.md:60–61`; `BlockLimits.v:10–20`.** Changing just the observer's two labels to processor 2 gives a useful positive control. In `Mixed.v` I reproved its primitive derivation, combined it with `flicker_derived` by `BlockParallelRule`, and applied adequacy with `limit_init`:

```coq
Theorem mixed_safe st steps last finalStack finalMemory :
  execution client_active steps (C.Parallel flicker onlooker2) st shared_memory last finalStack finalMemory ->
  ~ abort client_active last (State finalStack finalMemory).
```

Include this pair to show exactly what mixing means: an unlocked reader and a machine-lock block really can access the **same address** under one invariant. The lock client itself also mixes an exchange and an ordinary release on the flag. Neither result allows arbitrary proofs from two calculi to be combined unchanged.

## 5. The block rule is a good semantic interface, not yet a body calculus (Q3, Q6)

**Read — `BlockPoolCalculus.v:13–37`; `BlockPoolRules.v:35–49,66–108,124–149`; `BufferedPoolCandidate.v:35–41`.** The primitive rule imports `buffered_derivation` for a common primitive, not an arbitrary lock-free derivation. `BlockAtomic` is general in precondition, invariant and postcondition. It checks the unframed joint resource for prefix faults and *every* completed run for a new split, full invariant, local post and `buffered_update`. Dropping prefix safety would admit a body that can only fault; checking only completed runs would miss it. Safety on the smaller memory is also what prevents a body from relying on a frame-only address. The update bounds domain growth and local completeness marks; `AcquireAction i` **permits**, not requires, earning `i`. Domain non-growth could be derived once from the run and the splits rather than reproved by clients. Keep the mark budget explicit.

**By hand — proposed derived rule.** Prove ordinary sequential Hoare triples over `(stack, visible heap)`, where the visible heap looks in the own buffer before the shared heap. A FIFO flush is invisible in this view: a later same-address entry still wins, otherwise the flushed value is now in the heap. A store is an immediate visible update. Require positive allocated addresses for both loads and stores, prove asserted guards, restrict successors for assumptions, treat a fence as a stutter for partial correctness, and use the existing skip/sequence/choice/loop structure. Carry the entry resource split as ghost parameters. Prove prefix safety and visible-state correctness by induction, then bridge back at drained exit, where visible and actual heaps coincide and other buffers are unchanged. Leave the final split and marks to a logical consequence obligation. This would replace bespoke reachability predicates such as `SpinLock.v:39–88` and `BlockLimits.v:21` without weakening the semantic fallback.

**Read — `BlockPoolRules.v:190–248`; `BlockPoolCalculus.v:35–37`; `review/derived-spinlock.md:47–52`.** `BlockInvariantFrame` correctly uses both directions: split the enlarged invariant, promote the inner pool to full marks by future closure, carry the rest as a frame, then rejoin. It needs the variable condition on the added part, not syntactically disjoint address expressions or an invariant-fragment restriction. “Untouched” should not suggest that buffered writes in that part cannot flush. The rule currently asks for equivalence on *all* resources; the proof uses it only on full pools. Consider a version with `persistent_full_satisfies ... J' <-> persistent_full_satisfies ... (A.Spatial J R)` universally over stacks and pool memories, retaining the present rule as a corollary. I did not compile that weakening.

## 6. The client is nonvacuous; keep the conclusion precise (Q5)

**Read — `SpinLockClient.v:11–24,47–68,123–142,144–208`.** The initial model is constructed, not supplied as an impossible antecedent: processors 1 and 2 are active, the flag and two data cells at 1–3 start at 0, buffers are empty, and the machine lock is free. `client_start` establishes the pool and the final proof supplies the empty local split for arbitrary initial registers. The branches use separate scratch registers. The shared fixed data cell makes two disjoint copies of the protected assertion impossible.

**By hand.** Remove the acquire/release protocol. One processor can read two zeros, pass the test, enqueue two ones and flush only the first. The other can read 1 then 0 and fail the assertion. So the equality check is substantive. Conversely even the protected program can transiently have unequal **heap** cells. The theorem excludes a fault at any reachable prefix, not such an intermediate heap, and not starvation. Keep the note's no-fault claim; add the unprotected schedule rather than claiming an always-equal heap or a final count.

## 7. Plain temporal conjunction suffices here; narrow the comparison (Q4, Q6)

**Read — `SpinLock.v:18–34,95–141,206–219,285–297,474–491`; `review/derived-spinlock.md:18–37,73–75`.** The two-branch invariant is economical. “Free” means the resource has been returned, not necessarily that an exchange can yet read 0. While the release is pending, a failed exchange writes 1 back over 1. When the zero is flushed, completeness on the write side forces the earlier component's buffer for that releaser to be empty. The spatial split passes this fact to the protected part. `drained_use` can then supply the barrier and recover `I` on the same memory, **not necessarily with the same marks**. This is the key argument for plain temporal conjunction; no strong/common-split connective is required in this invariant. It says nothing about eliminating that connective generally.

`I ⊢ drained i I` is general. The converse intuition about “last writes still buffered” needs qualification: `drained_store` proves a specific temporal cell-write entailment and `drained_spatial` combines such facts; an arbitrary pending update need not establish an arbitrary `I`. Keep the wand and show the cell rule rather than describing it as a blanket write law. Likewise “until it reads 0” relies on the binary flag invariant; the code tests equality to 1.

**Literature read, not mechanized.** [Concurrent Separation Logic for TSO (ESOP 2018), §4.1, Fig. 5](https://kasv.dk/articles/icap-tso.pdf) (DOI `10.1007/978-3-319-89884-1_5`) does precede this on a spinlock with an ordinary buffered release. Its acquire retries CAS from 0 to 1, not an exchange that rewrites 1 on failure. It returns a separate `Locked(x,P)` guard with `P`; release consumes the guard with a delayed assertion about `P`. Here exclusivity of `I` does the work of ruling out a second return. Describe the contribution as this particular first-order derivation using temporal ordering and machine reduction, not priority for buffered release, identical specifications, or a general expressiveness comparison. I did not conduct a priority survey.

## Verification record

I built a `git archive` of the pinned theories and build files outside the checkout with Rocq 9.3.1. `make -j6 check` passed, including `rocq check -silent -Q theories WMLR WMLR.Audit`. I separately compiled `Unconditional.v`, `Relaxed.v`, `Transfer.v`, `Init.v` and `Mixed.v` there with `rocq compile -Q theories WMLR`. `rocq check -silent -Q theories WMLR Unconditional Relaxed Init Transfer Mixed` passed. `Print Assumptions` reported “Closed under the global context” for the modified simulation, relaxed release family, transferable acquire family, limit initialization and mixed safety. The excerpts are from those variants, not additions to the committed API. The hand examples and proposed rules above were not checked as Rocq theorems.
