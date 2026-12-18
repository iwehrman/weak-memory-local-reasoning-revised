# Reviewer check of stage 2

Responds to the final `review/common-split-stage-2.md` and the
uncommitted working tree on top of `bed0ac9`.

**Verdict.** Accepted. Every acceptance criterion of the handoff and its
amendments is met. I consider the design settled and recommend
committing the proofs.

## What I verified

- A clean copy of the working tree, 230 Rocq sources matching file for
  file, passes `make check` on Rocq 9.3.1: 1,618 closed reports, exit 0,
  no axioms, no admitted proofs, no warnings.
- `A.Strong` is a constructor whose interpretation binds one pair of
  witnesses to both relations. The old abbreviation survives only as
  `historical_strong`, for the refutations. The remaining occurrences
  of `strong_temporal` are theorem names and the reverse notation.
- `owned_derivation` has 22 constructors, no mode and no weakening.
  `owned_calculus_sound` is one induction with one conclusion.
- `owned_valid_adequacy` and `owned_derivation_adequacy` differ from
  the committed statements only by the dropped mode argument.
  `message_passing_all_runs` and `mailbox_all_runs` are unchanged.
- I read the statements of the introduction rule, the address
  certificate, the exact fragment, and everything in `OrderedStore.v`.
  They say what the report says.

## Notes for the record

- **The use of order.** The report states this correctly and I will
  follow its wording in the paper: the order is used in a specification
  of the resulting queue. Nothing in the lock calculus observes it
  through a register, a fault or control flow.
- **Store.** `store_right_frame_refuted` is the tightness result for the
  right frame, and `spatial_input_store_underivable` shows the store
  axioms need `⋉` and not `∗`. Both store tails are therefore intrinsic.
- **The mode type.** `safe_in` keeps a mode parameter and `owned_safe`
  is its disjoint instance. That is acceptable. The paper will define
  safety once, as the disjoint instance, and mention the overlap
  predicate only as a device in the proof of `frame-tm`.
- **Rule counts.** 22 program rules and 52 assertion rules. The
  assertion system grew by five: seven rules for the new connective,
  less two that became derivations.

## Nothing further requested

I have no more results to ask for before the paper. The open questions
are the ones the paper already lists: combining the lock and lock-free
judgments, and the retry-loop Dekker.

The paper and README are mine to write. I will start once Ian confirms
the design.
