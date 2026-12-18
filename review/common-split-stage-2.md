# Common split, Stage 2

## Results requested before the grammar change

| Handoff | Verdict | Checked result |
| --- | --- | --- |
| 4.1. Right frame for store-free commands | **Proved** | [CommonRightFrame.v](../theories/CommonRightFrame.v), `common_frame_right` in both modes. The two load corollaries are `tailed_load_from_small` and `tailed_load_any_from_small`. |
| 4.2. Disjoint safety implies overlap safety for unlock-free commands | **Proved** | [OwnedOverlapProjection.v](../theories/OwnedOverlapProjection.v), `owned_safe_disjoint_overlap` at every index. The validity corollary is `owned_valid_disjoint_overlap`. |
| 4.3. Full exchange with ⋄ outside and ; inside | **Refuted** | [CommonExchangeLimits.v](../theories/CommonExchangeLimits.v), `common_over_serial_refuted`. A marked processor with a pending write admits the barrier first but cannot put it last. |
| 4.3. Converse of T9 | **Refuted** | [CommonExchangeLimits.v](../theories/CommonExchangeLimits.v), `converse_common_exchange_refuted`. Exchanging the off-diagonal assertions in the same example again forces the barrier last. |

### 4.1. Right framing

Assume the usual invariant fragment and that the command modifies no free variable of R. Then
`{P} c {Q}` gives `{P ⋄ R} c {Q ⋄ R}` whenever c contains no store, including in nested branches, loops and parallel threads. Release is allowed. The rule works at arbitrary pre- and post-predicates with an assertion as the frame.

A local future can change the split, so first split that future. During a program step the machine buffers stay fixed. The invariant pool has empty buffers. Cancelling the fixed external frame from the ordered merge determines the entire local buffer. Cancelling the external frame grouped with R determines the program's buffer too. Both buffers are unchanged, which preserves concatenation and the emptiness tests imposed by R's marks. Spatial reconstruction supplies disjointness, heap, tokens and marks.

The two small rules use `small_load` and `OwnedHeap.owned_load_cell_valid`. The proof of `extend_small_load` moves the register equality out of the split since it depends only on the stack. These are semantic derivations under the standing fragment hypothesis. The direct proofs in `OwnedHeap.v` still work for arbitrary invariants. Both stores keep their tails.

### 4.2. Removing the second soundness clause

The implication needs **no invariant-fragment hypothesis, no processor-count hypothesis and no derivability premise**. The preliminary proof allowed an arbitrary terminal test. The final calculus specializes it to assertion posts. Together with `OwnedResources.owned_safe_overlap_disjoint` this gives equivalence for unlock-free commands. Under the usual invariant and variable conditions, `owned_valid_temporal_frame_unlock_free` proves temporal framing for every disjoint-valid triple of such a command.

The key is to remove just the external frame's data. Its blocked processors stay in the disjoint test environment, so the lock phase and the pool are unchanged. Missing reads in the large state are missing in the small state. For successful accesses in the large state, safety of the small state rules out missing reads there. A successful small read has the same value in the large state. This permits replaying a step with the same label and register update. An enabled fence or acquire stays enabled. Reattach the original data after the step. An acquire empties the pool, and every other allowed step leaves it unchanged. A release could return new pool addresses that conflict with the removed data. This is where the proof uses the guard.

Soundness uses one disjoint-validity induction and invokes the implication at the guarded `frame-tm` rule. The guard is exact for replay in the old indexed calculus. A failure of unrestricted framing does not establish that every individual triple mentioning release fails to admit a temporal frame.

### 4.3. Full exchange

For the law `(P ○ Q) • (R ○ S) ⊨ (P • R) ○ (Q • S)`, `full_exchange_table` classifies **all nine pairs** on any nonempty processor domain, at every stack, over assertion denotations.

| Outer • / inner ○ | ⋄ | spatial ∗ | temporal ; |
| --- | --- | --- | --- |
| ⋄ | fails | holds | fails |
| spatial ∗ | fails | holds | fails |
| temporal ; | fails | fails | fails |

For the paper, say “Among distinct conjunctions, full exchange holds exactly for (⋄, ∗).” Spatial self-exchange follows from associativity and commutativity. With the diagonal entries set to emp the law would imply `Q • R ⊨ R ○ Q` by `full_exchange_swap`. For the first counterexample take Q = bar(i), R = true. For the converse of T9 take Q = true, R = bar(i) in the original T9 notation. One pending write at address 1 by marked i suffices for both. The other obstruction is a heap entry and pending write at the same address, which temporal composition permits and spatial composition cannot isolate.

## Reading the source

I agree with the reviewer's reading. The [sequential definition](https://github.com/iwehrman/Weak-Memory-Local-Reasoning/blob/master/dissertation.tex#L912-L917) requires disjoint addresses, concatenation and the extra guard that either the later heap or the earlier buffer is empty. The [equivalence](https://github.com/iwehrman/Weak-Memory-Local-Reasoning/blob/master/dissertation.tex#L967) fixes the input pair. The [multiprocessor definition](https://github.com/iwehrman/Weak-Memory-Local-Reasoning/blob/master/dissertation.tex#L1778-L1781) likewise uses temporal composition on that same compatible pair. Both [sequential](https://github.com/iwehrman/Weak-Memory-Local-Reasoning/blob/master/dissertation.tex#L1162) and [multiprocessor](https://github.com/iwehrman/Weak-Memory-Local-Reasoning/blob/master/dissertation.tex#L1911) assertion abbreviations allow two existential choices. The correction is to bind the pair once. Our theorems concern the repaired interpretation. The [earlier right-frame discussion](https://github.com/iwehrman/Weak-Memory-Local-Reasoning/blob/master/dissertation.tex#L2243-L2249) identifies the store obstruction correctly. Source checked at dissertation.tex blob `ac4c24370dc22b3ca0892294206c2c6ac138d993`.

## A correction to the proposed introduction rule

`bare_pure_introduction_refuted` in [CommonExchangeLimits.v](../theories/CommonExchangeLimits.v) rules out assigning a bare pure formula the empty address set. In the mixed state above, `true ; W(1,i,0)` holds and `true ⋄ W(1,i,0)` fails. A pure assertion constrains only the stack. It can describe a nonempty resource.

The final rule uses a conservative upper bound on addresses. A bare pure formula has no bound. In a conjunction with a pure guard, use the other operand's bound. Unions work for disjunction and the three resource compositions. A known empty bound on either side suffices even if the other side is unknown. This retains the barrier and lock specializations for arbitrary assertions.

## Preliminary verification

The [search](../scripts/search_common_prerequisites.py) ran before the proofs. Run `python3 scripts/search_common_prerequisites.py` to reproduce the [results](common-prerequisites-search.jsonl). The two-processor families include focused overlap, held locks and 4,000 seeded random draws before filtering. Right framing checked 1,590 disjoint and 3,317 overlap environments. Projection checked 5,883 environments, 6,820 defined reads and 13,640 stores. The exchange search used the diagonal-unit reduction. These bounded checks guided the proofs.

A clean local clone of `a7471c6` with the working tree's Rocq sources and `_CoqProject` overlaid passed `make -j6 check` on Rocq 9.3.1. All 1,595 assumption reports were closed, including the 37 additions to [Audit.v](../theories/Audit.v). No axioms were reported.

## Stage 2 result

The final calculus has **22 program constructors** and **52 assertion constructors**. These counts refer to the two inductive proof systems. An indexed rule such as associativity counts once across separators and directions. The [handoff](reviewer-guidance-common-split-stage-2.md) and [amendments](reviewer-check-common-split-stage-2.md) are the basis for the following checks.

### The grammar and the unit check

[Assertions.v](../theories/Assertions.v) gives strong temporal conjunction its own constructor, `A.Strong`, written ⋄ below and ⋉ in the paper. [AssertionSemantics.v](../theories/AssertionSemantics.v) and [PersistentAssertions.v](../theories/PersistentAssertions.v) bind the two witnesses once and require both relations on them. The three implications are unchanged. Free variables, substitution including bound-name changes, agreement and future closure cover the new case. The extra future-model law requires a **joint** future split. Separate spatial and temporal closure properties would leave the same witness problem.

The first check passed. [AssertionResourceEquivalence.v](../theories/AssertionResourceEquivalence.v) transports the two relations with the same witnesses. Together with future closure this proves `persistent_models_mark_extension` on the enlarged grammar. [AssertionUnits.v](../theories/AssertionUnits.v) proves `assertion_unit_common_left` and `assertion_unit_common_right` for arbitrary formulas, including wands. The proofs insert a bare empty resource in one direction and discard it via spatial projection in the other.

The original two-witness formula survives as `historical_strong` in [HistoricalStrong.v](../theories/HistoricalStrong.v), imported by historical audits and comparison proofs. `StrongTemporalCounterexample.v`, the refuted abbreviation laws and `CommonLaws.release_order_separates` remain checked. The historical audit label `StrongKind` there refers to the old reading. The new proof system uses `SepStrong`. The nine-pair comparison in `CommonExchangeLimits.product_of` explicitly maps the third label to the common split.

### Introduction and the exact fragment

[AssertionDerivation.v](../theories/AssertionDerivation.v) defines a syntactic certificate `addresses P xs`. Lists bound addresses in both heap and buffers at the current stack. Emp, barriers and locks have the empty list. A write, a writer cell and all-processor points-to have the singleton list containing their address expression. The three compositions and disjunction concatenate bounds. Either order of conjunction with a pure test preserves the other bound. Arbitrary quantifiers, implications and bare tests have no general certificate.

For bounds xs and ys, form bs by collecting `¬(x = y)` for every x in xs and y in ys. If one operand has a certified empty bound, allow bs = [] for **any** other operand. Write G([], F) = F and G(bs, F) = `pure_assumptions(bs) ∧ F` for nonempty bs. The precise rule is

```text
address_guard P Q bs
──────────────────────────────────────────  AssertStrongIntro
G(bs, P ; Q) ⊢ P ⋄ Q
```

[CommonAddresses.v](../theories/CommonAddresses.v) proves `addresses_sound` and `address_introduction`. The guard makes the temporal witnesses spatially compatible. The barrier and lock specializations need no premise about the other operand. The guard also recovers temporal-to-spatial conversion for distinct cells. In the reverse direction, spatially separated cells have empty buffers, so the new `AssertCellsTemporal` needs no inequality. The old guarded equivalence is now a derivation, `AssertionRearrangements.AssertCellsSeparate`.

**Where the abbreviation was correct.** At a fixed stack, `domain_exact P` means that any two resources satisfying P have the same address domain. The checked theorem `exact_abbreviation` states

```text
domain_exact P → domain_exact Q →
  ∀ r, (apart P Q r ∧ serial P Q r) ↔ together P Q r.
```

The spatial pair establishes disjointness. Exactness transfers it to the temporal pair. The two pairs need not agree on values or marks. `exact_fragment_sound` proves exactness for emp, barrier, lock, write, writer cell, points-to, their three resource compositions and an exact assertion conjoined on the right with a pure test. `lock_empty_domain` confirms that the blocked set contributes no addresses. `exact_fragment_introduction` is the semantic corollary for this fragment. It adds no primitive rule. Varying footprints are necessary for disagreement, and do not by themselves force disagreement.

### Checked law figures

All rule names below are in [AssertionDerivation.v](../theories/AssertionDerivation.v), with soundness in [AssertionSoundness.v](../theories/AssertionSoundness.v). Derived rules are in [AssertionDerivedRules.v](../theories/AssertionDerivedRules.v) unless otherwise indicated.

| Figure row | Verdict and evidence |
| --- | --- |
| E1, E2 | Proved by `AssertUnitRight`, `AssertUnitLeft` for all three conjunctions. |
| E3, E4 | Proved by `AssertAssociative` for all three and `AssertSpatialComm` for spatial. |
| E5 | Proved by `assert_lock_swap`, `assert_lock_swap_back` for all three. |
| E6 | Refuted as printed. Two different owners on two processors block disjoint singleton sets. See `CommonAlgebra.common_two_locks`. The qualified rule `assert_locks_exclusive` uses an active processor distinct from both owners. |
| E7, E8 | Proved by `AssertBarrierDuplicate`, `AssertBarrierDistribute` for all three. |
| E9 | Proved by `AssertStrongTemporal` and `assert_barrier_strong`. |
| E10 | Proved by both directions of `AssertLockLeft` with the barrier as operand. Independent annotations are allowed. |
| E11, E12 | Proved by `AssertWritesExclusive` with `AssertFalse` for the converse, and `AssertWritesCollapse`. |
| T1, T2, T3 | Proved by `AssertBarrierEmp` and `AssertSeparateMono` with reflexivity on the unchanged operand. |
| T4 | Refuted for arbitrary annotations by `AssertionWriteExamples.assertion_points_to_invalid_writer_refuted`. `AssertPointsToWrite` requires an active writer. `assertion_writer_cell_foreign_write_refuted` rules out the analogous inference for a cell marked only by another writer. |
| T5, T6 | Proved by `AssertStrongSpatial`, `AssertStrongTemporal`. |
| T7, T8 | Proved for the five pairs with outer ≤ inner. Equal pairs use `AssertAssociative`. The spatial cases `assert_small_spatial_left` and `assert_small_spatial_right` derive from exchange and units. The temporal cases use `AssertStrongOverTemporalLeft` and `AssertStrongOverTemporalRight`. |
| T9 | Proved by `AssertExchange`. The converse and the other mixed pairs fail as classified above. |

For the four incomparable or reversed T7/T8 pairs, an inclusion just for the two displayed operands does not suffice. The checked countermodels are `CommonExchange.literal_spatial_common`, `CommonExchange.literal_temporal_common`, `AssertionExchange.assertion_literal_exchange_spatial_refuted` and `AssertionExchange.assertion_literal_exchange_temporal_refuted`. The new conjunction also participates in the existing left and right rules for pure conjuncts, disjunction and existential quantification.

### Program judgment and examples

[OwnedCalculus.v](../theories/OwnedCalculus.v) defines `owned_derivation active J P c Q`. There is no weakening constructor. `owned_safe` and `owned_valid` in [OwnedSafety.v](../theories/OwnedSafety.v) take no mode and specialize the former disjoint semantics. Internal environment proofs still share the parameterized recursion `safe_in` and its validity form `valid_in`. [OwnedOverlapProjection.v](../theories/OwnedOverlapProjection.v) defines `overlap_safe` and `overlap_valid` for the projection argument. `owned_calculus_sound` has one conclusion and one induction. `owned_valid_adequacy` and `owned_derivation_adequacy` have the same operational conclusions as before. No mode or overlap premise appears in these statements.

All four frames require the usual variable condition. Spatial framing and left strong framing allow any command. Right strong framing requires `store_free`. Ordinary temporal framing requires `unlock_free`. Both guards inspect branches, loop bodies and parallel components. The semantic SHARE lemmas retain their original scope. The derivation corollary `owned_share_overlap_derivation_valid` now states the unlock-free condition explicitly because a proof tree no longer encodes it.

| Worked example | Checked evidence |
| --- | --- |
| Store then fence | [OwnedClientRules.v](../theories/OwnedClientRules.v) `owned_assertion_store_fence`. The fence starts from emp, uses `OwnedFrameStrong`, then projects to ordinary temporal composition. |
| Own buffered write | [OwnedBufferedLoadExamples.v](../theories/OwnedBufferedLoadExamples.v) `buffered_load_history_derived`. The reader sees 9 with 7 still in the heap. `OwnedBufferedLoad.owned_derive_load_after_history` uses `OwnedFrameTM`. |
| Containers | `owned_container_derived` and `owned_retrying_container_derived`. The [retry proof](../theories/OwnedRetryContainer.v) uses `container_assert_retry_acquire` to distribute the acquire barrier over the strong split. The drained private cell rules out the full branch by spatial exclusivity. |
| Message passing, named locks, mailbox | `mp_parallel_derived`, `named_lock_nested_derived`, `mailbox_parallel_derived`. The statements of `message_passing_all_runs` and `mailbox_all_runs` match the accepted pre-grammar sources byte for byte. |
| Ordered release and use of order | [OrderedStore.v](../theories/OrderedStore.v) `ordered_release_derived`, `ordered_store_derived`, `ordered_release_then_store`, `ordered_release_store_trace`. |
| Both tailed loads | [OwnedDerivedRules.v](../theories/OwnedDerivedRules.v) `owned_derive_tailed_load`, `owned_derive_tailed_load_any`. Each uses the small axiom, right framing and `assert_strong_pure_suffix`. Both store axioms retain their tails. `owned_derive_load_points_to` and `owned_derive_store_points_to` use the new split. |

The required worked derivations supply proof trees to the consequence and unlock interfaces. The underlying program rules still accept entailments as in the original calculus. The buffered-pool calculus needed no source change.

### What order buys, and why stores cannot frame on the right

Let X be processor 2's write of 0 at address 1, Y its write of 0 at address 2 and N its new write of 9 at address 1. The pool owns a cell at address 3 when the lock is free. The [finite search](../scripts/search_common_store.py) found that the same reversed input distinguishes two claims. Run `python3 scripts/search_common_store.py` to see both address renamings.

1. **A later store uses the order.** Processor 1 releases the cell at 3 while processor 2 retains Y before X. `ordered_release_derived` uses left strong framing across unlock. The result `Y ⋄ X` is the precondition of a store with postcondition `Y ⋄ (X ; N)`. The initial assertion is inhabited by `CommonLaws.ordered_release_inhabited`. The three-step trace executes release, drops the terminal skip, and issues the store. The final queue is [Y, X, N].
2. **Spatial weakening fails.** The queue [X, Y] satisfies `Y ∗ X` by `backwards_split` and fails `Y ⋄ X` by `spatial_loses_order`. The store produces [X, Y, N]. All three writes are still pending. The ordered post would force [Y, X, N]. `spatial_input_store_invalid` rules out the weakened triple semantically and `spatial_input_store_underivable` rules out every derivation of it.
3. **Right framing a store fails.** The very same [X, Y] satisfies `X ⋄ Y`. The small triple `{X} store {X ; N}` is derivable and the variable condition holds. Right framing would require `(X ; N) ⋄ Y`, hence [X, N, Y]. The actual queue is [X, Y, N]. `store_right_frame_refuted` proves all three facts together. The counterexample uses two pending writes initially, so it needs no reasoning about the identity of a flushed writer.

This is a use of order in a **specification of the resulting queue**. The weaker input still permits a safe store. The result does not claim that the lock calculus can distinguish these permutations through a register value, a fault or a control-flow decision. A paper claim about such an observation would need a separate argument.

### Theorem and interface changes

The comparison point is the accepted 1,595-report working tree. The following list covers all theorem names removed or moved since then. Where a general predicate theorem was specialized, the replacement column gives its assertion counterpart.

| Previous theorem | Current theorem or disposition |
| --- | --- |
| `TemporalSafety.generalized_future_memory_flushes` | `GeneralizedFlushing.generalized_future_memory_flushes` |
| `OwnedCommonSplit.common_temporal_spatial` | `GeneralizedFlushing.common_temporal_spatial` |
| `OwnedCommonSplit.resource_common_future_split` | `GeneralizedFlushing.resource_common_future_split` |
| `OwnedPointsToRules.alternative_points_to_writer` | `AssertionCellAlgebra.alternative_points_to_writer` |
| `OwnedSafety.owned_pred_future` | `owned_safe_future` |
| `OwnedSafety.owned_pred_weaken_one` | `owned_safe_weaken_one` |
| `OwnedSafety.owned_pred_terminal` | `owned_safe_terminal` |
| `OwnedSafety.owned_pred_no_abort` | `owned_safe_no_abort` |
| `OwnedSafety.owned_pred_program_step` | `owned_safe_program_step` |
| `OwnedPrimitives.owned_pred_primitive_rule` | `owned_primitive_rule` |
| `OwnedStructural.owned_pred_sequence` | `owned_safe_sequence` |
| `OwnedStructural.owned_pred_sequence_valid` | `owned_sequence_valid` |
| `OwnedCommonSplit.owned_pred_common_frame` | `owned_common_frame_post` |
| `CommonRightFrame.owned_pred_common_frame_right` | `owned_common_frame_post_right` |
| `OwnedOverlapProjection.owned_pred_disjoint_overlap` | `owned_safe_disjoint_overlap` |
| `CommonRules.pair_closed` | `persistent_assertion_flushing_closed` on `A.Strong` |
| `CommonRules.stored_closed` | `persistent_assertion_flushing_closed` on the temporal store post |
| `CommonRules.pair_load` | `OwnedHeap.owned_load_from_read` |
| `CommonRules.pair_store` | `OwnedHeap.owned_store_from_access` |
| `CommonRules.common_load` | `OwnedHeap.owned_load_valid` |
| `CommonRules.common_load_any` | `OwnedHeap.owned_load_any_writer_valid` |
| `CommonRules.common_store` | `OwnedHeap.owned_store_valid` |
| `CommonRules.common_store_any` | `OwnedHeap.owned_store_any_writer_valid` |
| `owned_derivation_unlock_free_overlap` | Removed with the indexed judgment. `owned_valid_disjoint_overlap` proves the semantic implication. |
| `owned_derivation_overlap_unlock_free` | Retired. There is no overlap-indexed derivation to invert. |
| `owned_overlap_derivable_iff_unlock_free` | Retired for the same reason. The rule guard is explicit in `OwnedFrameTM`. |

The public names `owned_safe`, `owned_valid`, `owned_derivation`, `owned_calculus_sound`, `owned_valid_adequacy` and `owned_derivation_adequacy` lose the mode argument. The generic adequacy proof used internally for SHARE is `valid_in_adequacy`. `owned_safe_common_frame` and `ordered_release` now give the common split. `historical_frame_post` supplies the comparison with the old formula. `unlock_free` moved to [CommandGuards.v](../theories/CommandGuards.v). The old predicate-only safety and validity wrappers and the intermediate heap predicate definitions are gone.

`OwnedWeaken` leaves the calculus. `OwnedFrameStrong` and `OwnedFrameStrongRight` enter it. `OwnedLoad` and `OwnedLoadAny` lose their tails. `AssertBarrierSpatial` and `AssertCellsSeparate` keep their names as derived lemmas. The assertion basis adds `AssertCellsTemporal`, two projections, full exchange, two temporal small exchanges and guarded introduction. The separate deliberately unsound DARING-LOAD extension mirrors the new judgment so its embedding and counterexamples still compile.

### Final verification

A fresh local clone of `bed0ac9` overlaid with the working tree's `_CoqProject` and all 230 Rocq sources passed `make -j6 check` using Rocq 9.3.1. The command completed `rocq check -silent -Q theories WMLR WMLR.Audit` with exit status 0. All **1,618** reports in [Audit.v](../theories/Audit.v) closed under the global context. There were no reported axioms, warnings or admitted proofs. A comparison of theorem declarations against the accepted checkpoint found no unaudited additions. The paper and README are unchanged.
