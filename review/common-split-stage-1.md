# Common splits recover associativity, exchange and framing

**Stage 1 verdict.** Read `P ⋄ Q` as a temporal split whose two parts own disjoint sets of addresses. This recovers both directions of associativity, full exchange, all the barrier laws, and a frame rule that works even across release. Keep ordinary temporal framing for overlapping history. Two qualifications survive from the [original audit](paper-algebra-audit.md). Lock exclusion needs a common blocked processor, and small exchange needs a comparison of connectives when ⋄ is on the inside. The unqualified claim that every printed law holds would be false.

The results use the repaired interpretation unless marked original. The old abbreviation `P ⋉ Q = (P * Q) ∧ (P ; Q)` remains in the syntax. Its two existential witnesses may differ. The new operation `together` takes predicates on resources and chooses the witnesses once. In particular, `P ⋄ Q` implies `P ⋉ Q`. The converse fails. Unit and lock laws below quantify over denotations of the entire existing assertion language, including wands. An arbitrary predicate could inspect extra completeness marks and distinguish composition with `emp`.

## Checked verdicts

Write `B(i)` for a barrier, `L(i)` for a lock, `W(a,i,v)` for a write and `C(a,v)` for a writer cell. In the small-exchange rows, `T7(•,○)` means `P • (Q ○ R) ⊨ (P • Q) ○ R` and `T8(•,○)` means `(P ○ Q) • R ⊨ P ○ (Q • R)`. The literal premise is `P • Q ⊨ P ○ Q` for those operands. The uniform premise requires the inclusion for every pair. Each paired row gives the same verdict for T7 and T8.

| Law or statement | Verdict | Rocq evidence | Qualification or countermodel |
| --- | --- | --- | --- |
| A common split is exactly a temporal split of address-disjoint parts | Proved | [CommonLaws.v](../theories/CommonLaws.v) `common_characterization` | Addresses include buffered writes. |
| E1, E2. `P ⋄ emp ≡ P ≡ emp ⋄ P` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_unit_right`, `common_unit_left` | |
| E3. `(P ⋄ Q) ⋄ R ≡ P ⋄ (Q ⋄ R)` | Proved | [CommonLaws.v](../theories/CommonLaws.v) `common_associative`, `together_assoc` | Arbitrary predicates. Rebracketing preserves pairwise disjointness. |
| E5. `P ⋄ L ≡ L ⋄ P ≡ P * L ≡ P ; L ≡ L ; P` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_lock`, `common_lock_right`, `common_lock_left` | Arbitrary lock annotation. |
| E6 as printed. `L(i) ⋄ L(j) ≡ false` | Refuted | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_two_locks` | On two processors each distinct owner blocks only the other, so the two empty tokens compose to a resource blocking both. |
| E6 qualified. `L(i) ⋄ L(j) ≡ false` if an active k differs from both owners | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_lock_exclusive`, `common_same_lock` | Constant positive owners. Two active processors suffice for two copies of the same token. |
| E7. `B(i) ⋄ B(i) ≡ B(i)` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_barrier_idempotent` | |
| E8. `(P ⋄ Q) ; B ≡ (P ; B) ⋄ (Q ; B)` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_barrier_distribution` | Includes inactive and nonpositive annotations. The reverse implication keeps the input split. |
| E9. `P ⋄ B ≡ P ; B` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_barrier` | |
| E10. `L(i) ; B(j) ≡ L(i) ⋄ B(j) ≡ L(i) * B(j)` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_barrier`, `common_lock_barrier` | Independent annotations. |
| T2, T3. `P ⊨ P′` and `Q ⊨ Q′` imply `P ⋄ Q ⊨ P′ ⋄ Q′` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_mono` | |
| T5, T6. `P ⋄ Q ⊨ P * Q` and `P ⋄ Q ⊨ P ; Q` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_inclusions` | |
| T7, T8 (⋄, ⋄), both readings | Proved | [CommonLaws.v](../theories/CommonLaws.v) `together_assoc` | No premise needed. |
| T7, T8 (⋄, *), both readings | Proved | [CommonExchange.v](../theories/CommonExchange.v) `common_over_spatial` | T9 with an empty component. |
| T7, T8 (⋄, ;), both readings | Proved | [CommonExchange.v](../theories/CommonExchange.v) `common_over_temporal` | Outer disjointness descends to each subpart. |
| T7, T8 (*, ⋄), literal | Refuted | [CommonExchange.v](../theories/CommonExchange.v) `literal_spatial_common` | Take `true, emp, B(i)` and one pending write by marked processor i. Spatial composition allows the mark, but a temporal barrier after the write requires a drained buffer. |
| T7, T8 (;, ⋄), literal | Refuted | [CommonExchange.v](../theories/CommonExchange.v) `literal_temporal_common` | Take `true, emp, W(1,i,0)` with 0 both in the heap and pending at address 1. Temporal composition allows the overlap but the write cannot be isolated spatially. |
| T7, T8 (*, ⋄), uniform | Proved | [CommonExchange.v](../theories/CommonExchange.v) `uniform_spatial_empty`, `uniform_spatial_common` | Inclusion forces the active domain to be empty. |
| T7, T8 (;, ⋄), uniform | Proved | [CommonExchange.v](../theories/CommonExchange.v) `uniform_temporal_empty`, `uniform_temporal_common` | Likewise. Both literal counterexamples work for every nonempty domain. |
| T9. `(P * Q) ⋄ (R * S) ⊨ (P ⋄ R) * (Q ⋄ S)` | Proved | [CommonLaws.v](../theories/CommonLaws.v) `common_exchange`, `together_exchange` | A concatenation of two shuffles is a shuffle of the paired concatenations. Only this direction is claimed. |
| If P and Q are closed under futures, so is `P ⋄ Q` | Proved | [CommonAlgebra.v](../theories/CommonAlgebra.v) `common_closed` | Includes changes to marks as well as flushes. |
| `{P} c {Q}` implies `{R ⋄ P} c {R ⋄ Q}` and the result composes through sequence | Proved | [CommonRules.v](../theories/CommonRules.v) `common_frame`, `common_frame_seq` | Both modes, any command, fragment invariant, no modification of R's free variables. No separate address premise. |
| Load and load-any. `{A ⋄ P} load x { (A ⋄ P) ∧ x=v }` | Proved | [CommonRules.v](../theories/CommonRules.v) `common_load`, `common_load_any` | A is W or C at the address read. The original freshness tests remain. |
| Store and store-any. `{A ⋄ P} store v { (A ⋄ P) ; W(a,i,v) }` | Proved | [CommonRules.v](../theories/CommonRules.v) `common_store`, `common_store_any` | A describes the old write or cell. |
| `{emp} c {Q}` implies `{R} c {R ; Q}` under the common frame conditions | Proved | [CommonRules.v](../theories/CommonRules.v) `common_emp_frame`, `common_fence_after`, `common_lock_after` | Acquisition retains the two-processor hypothesis. |
| Disjoint framing and assertion reasoning recover the same-address forwarding step | Refuted | [CommonForwarding.v](../theories/CommonForwarding.v) `disjoint_load_isolates`, `forwarding_uses_overlap` | Address 1 contains 7 and the reader has a buffered 9 there. Neither load axiom can isolate its atom, even under nested disjoint frames. |

**4. Heap rules and examples.** All six examples can keep their proof strategies with the ⋄ forms and ordinary temporal framing. The store–fence proof, container, message passing, named locks and mailbox reach the cell axioms through [OwnedDerivedRules.v](../theories/OwnedDerivedRules.v). The buffered read reaches the write axiom through [OwnedBufferedLoad.v](../theories/OwnedBufferedLoad.v). These helpers take `emp` as the tail and use the right unit in both directions. Replacing that unit proof by E1 restores the same intermediate assertions. Other resources are added by framing. This is a dependency check plus four semantic validity theorems. The existing derivations still compile against the unchanged grammar. Replaying them with a new constructor belongs to Stage 2.

**5. Overlap.** A fence and the container's second acquisition start from `emp`, so E1, common framing and T6 suffice. The load in [the forwarding proof](../theories/OwnedBufferedLoad.v) needs overlapping temporal history. The checked obstruction allows arbitrary tails, arbitrary semantic strengthening, indexed case splits and even arbitrary changes of stack. Every surviving input still has to expose a spatially isolated write atom. The heap-plus-buffer state in the table rules that out. Keep overlap mode for the existing load axioms and framing design. A new axiom for forwarding would be a separate design choice.

## Implications for the paper

The original `skip` example cannot establish that strong framing takes a valid premise to an invalid conclusion. Its premise already fails, and its precondition admits the empty frame as a common witness. See [CommonLaws.v](../theories/CommonLaws.v), `original_stm_premise_invalid` and `original_skip_common_witness`. Use [the repaired release](../theories/StrongTemporalCounterexample.v) to isolate independent witnesses. The unframed specification is valid. With the same assertions, processor 2's queue in address order 1,2 admits independent witnesses only, while 2,1 admits a common split (`release_order_separates`).

There are two useful sufficient tests for existing syntax. Fixed address sets for R and P let a spatial witness certify the temporal witness's disjointness (`fixed_common`, `fixed_address_frame`). Pairwise separation of all R and P models at each stack works even for varying address sets and needs only `R ; P` as input (`separated_frame`). Neither test requires fixed addresses in the postcondition. The judgment with ⋄ carries its own evidence and needs neither test.

**Recommendation.** Proceed to the syntax decision after review. The substantive new laws hold. Qualify E6 and state the uniform exchange premise explicitly. Retain `;` and its restricted frame rule alongside ⋄. The common frame theorem is semantic. No rule has yet been added to either derivation type.

## Reproduction

Run `python3 scripts/search_assertion_algebra.py --common` to reproduce [the bounded screen](common-algebra-search.jsonl). It intersects the outputs of the two relations **for each input pair**, over 468 resources and 12 atomic formulas. It checks 1,728 triples for associativity and 20,736 quadruples for full exchange. Only Rocq proofs determine the verdicts. Run `make -j6 check` from a clean source tree to compile the development and check [Audit.v](../theories/Audit.v).
