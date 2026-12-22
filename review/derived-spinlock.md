# A spinlock derived from the memory model

Status: proved in Rocq. The report and README do not mention it yet.

## Result

The usual x86 spinlock: acquire repeats an atomic exchange until it reads 0;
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
it, and so does `I` with the critical section's last writes still buffered.

The free state uses plain temporal conjunction. If the 0 has reached memory,
so has everything the releaser wrote before it. The strong form is not needed.

Side conditions: `I` comes from the invariant fragment already used by the lock
calculus; `I * I` is contradictory (release only); the register `x` is not free
in `I`; processor `i` is active (release only).

## How it works

1. `AtomicBlocks.v`, `BlockReduction.v`. A machine-only theorem. In a program
   where `lock` and `unlock` occur only as `lock_i; c; unlock_i`, every machine
   execution is matched by one in which each block is a single step, provided
   that program does not fault. While a block is under way, other processors
   can still issue stores and change registers. The proof moves those steps to
   before the block, which cannot notice them.
2. `BlockPoolSafety.v`, `BlockPoolRules.v`, `BlockPoolCalculus.v`. The
   lock-free calculus over such programs, with two new rules: one for a block,
   whose body runs alone on the shared resource and the precondition, and one
   that adds an untouched part to the invariant. Adequacy
   (`block_derivation_adequacy`) is about the original machine, with every
   lock, body step, flush and unlock interleaved.
3. `SpinLock.v`. The rules above, the same rules for any finite family of
   independent locks (`spin_acquire_family`, `spin_release_family`), and a
   proof that an unlocked lock beside `I` establishes the invariant.
4. `SpinLockClient.v`. Two threads each acquire, load two cells, assert that
   they are equal, store a new value to both, and release. No execution faults
   (`client_never_faults`).

This also joins the two calculi in one direction: a program may now mix global
lock blocks with unlocked access to the same shared state.

## Limits

- The parallel rule has a new side condition: a thread containing a block on
  processor i never runs beside a thread that may use processor i. It is
  needed. `BlockLimits.v` gives two threads on one processor that are each
  derivable and meet every other condition, and an execution that faults.
- Processor labels in blocks must be constants.
- The block rule's premise is semantic, like that of the existing `atomic`
  rule. There is no syntactic proof system for block bodies.
- Partial correctness only: nothing says that an acquire succeeds.
- iCAP-TSO verified a spinlock with a buffered release earlier, in a
  higher-order logic. What is new here is the route: a first-order calculus
  in which temporal conjunction carries the argument.

## Questions for a reviewer

- Is the statement of `block_reduction` as strong as it should be? It assumes
  that the block program does not fault, and the calculus supplies that.
- Can `I` be allowed outside the invariant fragment? The proof uses the
  fragment to change the completeness marks when `I` moves to the new holder.
