# Review request: the derived spinlock

Please review commit `8499814`. Start with `review/derived-spinlock.md`, which
states the claims, then read the eight new files in `theories/`:
`AtomicBlocks`, `BlockReduction`, `BlockPoolSafety`, `BlockPoolRules`,
`BlockPoolCalculus`, `SpinLock`, `SpinLockClient`, `BlockLimits`.

The kernel has accepted the proofs. The question is whether the statements say
what we claim, and whether they are the best ones available. Challenge the
conclusions; a finding that something is overclaimed is as useful as a bug.

## What to check

1. **Definitions.** Do `solo_step`, `solo_abort`, `block_run`, `block_fault`,
   `structured`, `avoids` and `processors_apart` match the operational
   semantics? Could one make a theorem hold trivially, for example a block that
   faults in the machine but has no `block_fault`?
2. **Reduction and adequacy.** Are `block_reduction` and
   `block_derivation_adequacy` really about the original machine
   (`execution`, `abort`), with no hidden assumption? Is assuming that the
   block program is safe circular anywhere?
3. **The calculus.** Are `BlockAtomic` and `BlockInvariantFrame` stated at the
   right generality? `BlockAtomic` has a semantic premise; is there a natural
   syntactic rule for block bodies?
4. **The lock.** Are `spin_invariant` and `drained` the most elegant forms? Are
   the invariant fragment and `exclusive` each necessary? A proof without one
   of them, or a counterexample, would be valuable.
5. **The client and the limit.** Does `client_never_faults` rule out something
   that could actually happen, and is its initial state satisfiable? Does
   `processors_apart_is_needed` show what its comment claims?
6. **Claims in the note.** In particular: the program may mix global-lock
   blocks with unlocked access to the same state; the strong conjunction is
   not needed; the comparison with iCAP-TSO.

## Ground rules

- Write your findings to `review/derived-spinlock-review.md`, most serious
  first. For each, give file and line, what is wrong, and what you would do.
  Separate what you proved or ran from what you only read.
- Do not edit existing files, and do not commit or push. Claude owns `paper/`
  and `README.md`. New Rocq experiments go in a scratch directory outside the
  repository; quote the useful ones in the review.
- Leave the untracked files in `paper/` alone.
- Compile in a scratch copy of the tree, not in the checkout.
