# A spinlock derived from the memory model

Status: proved in Rocq, reviewed by Codex in `derived-spinlock-review.md`, and
strengthened as that review suggested. The sequential treatment of block bodies
was reviewed in `sequential-blocks-review.md` and strengthened the same way. The report covers it in Section 9.3 and
Appendix I.

## Result

The usual x86 spinlock: acquire repeats an atomic exchange while it reads 1;
release is one ordinary store of 0, with no fence and no global lock.

```
acquire i l x  =  x := 1; while x = 1 { lock_i; x := [l]; [l] := 1; unlock_i }
release i l    =  [l] := 0
```

With the shared invariant

```
Spin l I  =  l ↦ 1  ∨  ∃p. (l ↦ 1 * (I after bar_p)) ◁ (l ↝_p 0)
```

both lock rules are derived (`spin_acquire_derived`, `spin_release_derived`):

```
Spin l I ⊢ {emp} acquire i l x {I}
Spin l I ⊢ {I after bar_i} release i l {emp}
```

`I after bar_i` is the existing right temporal wand from `bar_i` to `I`: once
processor i's earlier writes have reached memory, `I` holds. `I` itself entails
it (`drained_release`). For cells, so does a last write that is still buffered:
`c ↦ v ◁ c ↝_i w` entails `(c ↦ w) after bar_i` (`drained_store`), and such
facts combine under `*` (`drained_spatial`). For other assertions this has to
be proved case by case.

The free state uses plain temporal conjunction. If the 0 has reached memory,
so has everything the releaser wrote before it. This invariant does not need the
strong form.

Side conditions:

- Acquire: the register `x` is not free in `I` (without this the rule is false,
  `acquire_needs_fresh`), and `I` is `transferable`: it
  still holds when the same memory passes to the new holder. Every assertion in
  the lock calculus's invariant fragment is
  (`invariant_fragment_transferable`).
- Release: processor `i` is active, and `I * I` is contradictory. `I` need not
  be in the fragment.

## How it works

1. `AtomicBlocks.v`, `BlockReduction.v`. A machine-only theorem,
   `block_simulation`: every finite machine execution of a `structured` program
   is matched by one, no longer, in which each block is a single step. It holds
   whether or not the program can fault. A program is `structured` when `lock`
   and `unlock` occur only as `lock_i; c; unlock_i`; each such `c` is
   sequential, all on processor i, with no nested lock; and at each parallel
   composition neither side modifies a register the other uses, and the two
   satisfy the processor condition under Limits. While a block is under way,
   other processors can still issue stores and change registers. The proof
   moves those steps to before the block, which cannot notice them. If the
   program is safe with its blocks as single steps, it is safe on the machine
   (`block_reduction`).
2. `BlockPoolSafety.v`, `BlockPoolRules.v`, `BlockPoolCalculus.v`. The
   lock-free calculus over such programs, with two new rules: one for a block,
   whose body runs alone on the shared resource and the precondition, and one
   that adds an untouched part to the invariant. Adequacy
   (`block_derivation_adequacy`) is about the original machine, with every
   lock, body step, flush and unlock interleaved.
3. `SequentialLogic.v`, `SequentialBlocks.v`. Once a block starts, its body has
   the results and faults it would have on a machine with no buffers, so it can
   be verified in ordinary sequential separation logic. When `J`, `P` and `Q`
   are in the fragment, `{J * P} c {J * Q}` there is equivalent to the block's
   specification (`block_ordinary`, `block_ordinary_exact`). `BlockLimits.v`
   shows that the rule is false if any one of the three is unrestricted.
4. `SpinLock.v`. Any block body that sequentially tests and sets the flag, and
   leaves the registers of `I` alone, may be used to try the lock when `I` is
   `transferable` (`spin_attempt_derived`). The rules above, the same rules for any finite family of
   independent locks (`spin_acquire_family`, `spin_release_family`), and a
   proof that an unlocked lock beside `I` establishes the invariant (for `I` in
   the fragment). Being in the family does not by itself make the locks
   independent: if two share a flag, the shared resource cannot be set up.
5. `SpinLockClient.v`. Two threads each acquire, load two cells, assert that
   they are equal, store a new value to both, and release. No execution faults
   (`client_never_faults`). The two cells can still differ in memory for a
   moment; the theorem says that no thread holding the lock sees it.

This also joins the two calculi in one direction: a program may now mix global
lock blocks with unlocked access to the same shared state. In `BlockLimits.v`,
one thread writes 1 and then 0 to a cell inside a block while a thread on another
processor reads that cell with no lock, and always sees 0
(`other_processor_safe`). It does not follow that arbitrary proofs from the two
calculi can be combined.

## Limits

- The parallel rule has a new side condition: a thread containing a block on
  processor i never runs beside a thread that may use processor i. It cannot
  simply be dropped: put the reader above on the block's own processor, and it
  can see the 1, although each thread is still derivable and every other
  condition holds (`processors_apart_is_needed`). It may be stronger than
  necessary.
- Processor labels in blocks must be constants (except on `skip`, where the
  label does nothing).
- For assertions outside the fragment the block rule's premise is semantic,
  like that of the existing `atomic` rule. The body can be verified
  sequentially (`block_premise_sequential`), but the final split into `J` and
  `Q` is a semantic argument. It is made once for `Spin`; another invariant
  that mentions buffered writes would need its own.
- Partial correctness only: nothing says that an acquire succeeds.
- iCAP-TSO verified a spinlock with a buffered release earlier, in a
  higher-order logic. Its acquire uses compare-and-swap, and its release
  consumes a `Locked` token where ours relies on `I * I` being contradictory.
  What is offered here is this particular derivation: first-order, with temporal
  conjunction carrying the argument and a mechanized reduction to the machine.
  We have not surveyed the literature for others.

## Open

- The review argues by hand that neither remaining condition on `I` can simply
  be dropped. Those arguments are not in Rocq.
