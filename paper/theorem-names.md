# Theorems behind claims the report does not name

The report cites only its principal definitions and theorems. This file
gives the Rocq name behind each remaining claim, by section. The theorems
appear in `theories/Audit.v`.

## What was wrong

| Claim | Theorem |
| --- | --- |
| `assign` fails for an invariant mentioning the variable | `original_assignment_invalid` |
| Buffer overriding is not associative | `original_buffer_override_not_associative` |
| Spatiotemporal separation is not associative | `original_spatiotemporal_not_associative` |
| Assertions are not closed under flushing | `original_flushing_closure_false` |
| Conjecture 1 is false | `original_conjecture1_false` |
| `unlock` fails for an arbitrary invariant | `original_arbitrary_invariant_unlock_invalid` |
| `inv` alone takes a true specification to a false one | `original_inv_alone_counterexample` |
| Overlap confined to cells never given away is harmless | `overlap_and_transfer_coexist` |

## What changed, the model, the calculus

| Claim | Theorem |
| --- | --- |
| On one processor the calculus derives a false specification | `owned_soundness_without_two_processors_refuted` |
| A frame that steps freely breaks the frame lemma | `overlap_frame_shape_counterexample` |
| Each flush belongs to the frame or the local resource | `pooled_resource_flush_attribution` |
| The local residual's buffers are unique | `ordered_residual_unique` |
| A fragment invariant is buffer-free and mark-insensitive | `invariant_fragment_remark` |
| The memory operation behind strong temporal conjunction | `common_characterization` |
| The abbreviation and the connective agree on domain-exact assertions | `exact_abbreviation`, `exact_fragment_sound` |
| `frame-stm` is sound for every command | `common_frame` |
| `frame-stm-r` is sound for commands without a store | `common_frame_right` |
| A command proved from `emp` extends any history | `common_emp_frame` |
| The original load axioms are derived from the small ones | `owned_derive_tailed_load`, `owned_derive_tailed_load_any` |
| The introduction rule and its address bounds | `address_introduction`, `addresses_sound` |
| A bare boolean has no address bound | `bare_pure_introduction_refuted` |
| Unit laws for the connective | `assertion_unit_common_left`, `assertion_unit_common_right` |
| Small exchange fails for the other four pairs | `literal_spatial_common`, `literal_temporal_common`, `assertion_literal_exchange_spatial_refuted`, `assertion_literal_exchange_temporal_refuted` |
| The converse of full exchange fails | `converse_common_exchange_refuted` |
| Under the abbreviation, full exchange fails | `assertion_full_exchange_refuted` |
| `frame-tm` over a release can be invalid | `owned_disjoint_temporal_frame_counterexample` |
| `frame-tm` without `unlock`, and with a frame apart from the invariant | `owned_valid_temporal_frame_unlock_free`, `temporal_frame_apart` |
| Distinct constant addresses need no guard | `address_guard_apart_valid` |
| History carried across any command | `owned_derive_history_across` |
| The variable condition is needed when framing a command proved from `emp` | `frame_variable_condition_needed` |
| The critical-section example releases the lock, and runs | `critical_read_releases`, `critical_read_history_runs` |
| Without the fragment, `lock` derives a false specification | `owned_soundness_without_fragment_refuted` |
| Repaired buffer overriding (a definition) | `ordered_overrides` |
| Repaired temporal compatibility (a definition) | `stable_compatible` |

## Soundness and adequacy

| Claim | Theorem |
| --- | --- |
| Disjoint validity implies overlap validity without `unlock` | `owned_valid_disjoint_overlap` |
| The original `share` is unsound beside the transferring `lock` | `owned_original_share_lock_counterexample` |
| `share` is sound for lock-free pre- and postconditions | `owned_share_valid`, `owned_share_overlap_valid` |
| From `emp` to `emp`, completed executions restore the pool | `owned_emp_derivation_restores` |

## How proofs proceed

| Claim | Theorem |
| --- | --- |
| Store then fence on a cell | `owned_derive_store_fence_cell`, `owned_assertion_store_fence` |
| The same without the fence is invalid | `owned_plain_store_cell_invalid` |
| Loading one's own buffered write | `owned_derive_load_after_history` |
| The container | `owned_container_derived` |
| Its 24-step execution with a foreign write pending | `owned_container_trace`, `owned_container_foreign_pending_throughout` |
| Completed container executions restore the invariant | `owned_container_completed_restores` |
| The retrying container | `owned_retrying_container_derived` |
| Order kept across a release, then a store | `ordered_release_then_store`, `ordered_release_inhabited`, `ordered_release_store_trace` |
| The same store from a spatial precondition is invalid | `spatial_input_store_invalid` |
| A load determined by order, and the spatial version is invalid | `ordered_load_derived`, `spatial_load_invalid` |
| Message passing: the three specifications | `mp_sender_derived`, `mp_receiver_derived`, `mp_parallel_derived` |
| Message passing ends with `d ↦ x + 1` | `message_passing_points_to` |
| Named-lock rules | `named_lock_acquire_family`, `named_lock_release_family` |
| The mailbox: the three specifications | `mailbox_producer_derived`, `mailbox_consumer_derived`, `mailbox_parallel_derived` |

## Unlocked access

| Claim | Theorem |
| --- | --- |
| Each daring rule has a valid premise with an invalid conclusion | `daring_load_honest_counterexample`, `daring_store_honest_counterexample` |
| A load or store gives no cell to a thread without a mark | `buffered_unmarked_ordinary_no_heap` |
| A thread starting from `emp` may have no mark | `buffered_emp_load_withdrawal_premise_invalid` |
| Two threads can each start with their own barrier | `buffered_barrier_parallel_initial_adequacy` |
| The six atomic premises of the Dekker proof | `buffered_dekker_store0_premise` and its companions |
| Message passing without fences: the two threads | `mp_writer_derived`, `mp_reader_derived` |
| The same proof with `*` fails and with `◁` succeeds | `mp_spatial_load_refuted`, `mp_temporal_derived` |
| The spinlock rules for a family of locks | `spin_acquire_family`, `spin_release_family` |
| Fragment assertions survive a change of owner | `invariant_fragment_transferable` |
| Safety with single-step blocks gives safety on the machine | `block_reduction` |
| Sequential separation logic for block bodies: partial-correctness soundness, and completeness relative to arbitrary predicates | `seq_sound`, `seq_complete` |
| The general block premise, with the body verified sequentially | `block_premise_sequential` |
| The simple block rule is false if `J`, `P` or `Q` is unrestricted | `invariant_must_be_unbuffered`, `precondition_must_be_unbuffered`, `postcondition_must_transfer` |
| Two bodies that test and set the flag | `exchange_test_and_set`, `careful_exchange_test_and_set` |
| For a resource in the fragment, an unlocked lock beside it satisfies the invariant | `spin_initialize` |
| Releasing with writes still buffered | `drained_release`, `drained_store`, `drained_spatial` |
| The spinlock example: critical section, thread and program | `critical_derived`, `bump_derived`, `client_derived` |
