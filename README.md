# Weak-Memory Local Reasoning, Revisited

A Rocq mechanization of the program logic from Ian Wehrman's 2012
dissertation, [*Weak-Memory Local Reasoning*][dissertation], together with
a short report on what it found.

The dissertation proposed a separation logic for concurrent programs on an
x86-like, total-store-order (TSO) memory model, and left its soundness
proof unfinished. This repository finishes the job, with one caveat: the
logic as originally stated is not sound. The mechanization shows where it
fails, repairs it, and proves the repaired logic sound.

**Read the report as a [PDF](paper/weak-memory-local-reasoning-revised.pdf)
or a [Kindle EPUB](paper/Weak-Memory%20Local%20Reasoning%2C%20Revisited.epub).** It recalls
the original logic, explains what was wrong and what changed, and walks
through example proofs. It is written for a reader who knew the
dissertation but has forgotten the details.

## Findings

- **The original calculus is inconsistent.** Four of its rules together
  derive false specifications, for example that `skip` changes the
  contents of a memory cell. Several supporting claims are also false,
  each with a checked counterexample.
- **A repaired calculus is sound.** It has 22 rules. It keeps the
  assertion language, `emp` as a unit, and the temporal frame rule (for
  commands that do not release the lock, and for every command when the
  frame and the invariant are at different addresses). It replaces the invariant rule
  with lock and unlock rules that transfer ownership of the invariant.
- **Strong temporal conjunction is repaired.** The dissertation defined it
  as the conjunction of a spatial and a temporal division of memory, which
  need not agree. Read as one division that is both, it has a frame rule
  for every command, a second frame rule for commands that do not store,
  and the algebra the dissertation claimed for it.
- **Adequacy.** A derivable specification guarantees that no execution of
  the machine aborts, and that the postcondition holds on termination.
- **Unlocked access.** The dissertation's "daring" rules for touching
  shared state without the lock are unsound for the repaired calculus. A
  second calculus of 16 rules, for programs that take no lock, has a sound
  replacement. It proves the dissertation's opening example, a fenced
  simplification of Dekker's algorithm: no execution ends with both
  threads having read 0, and without the fences one does.
- **A real spinlock, derived.** The usual x86 spinlock acquires with an
  atomic exchange loop and releases with one plain buffered store. Its lock
  rules are theorems of the second calculus, extended with a rule for short
  locked blocks. Temporal conjunction carries the argument: whoever sees the
  release sees everything written before it.
- **Ordinary reasoning inside a locked block.** Once a locked block starts,
  it has exactly the results and faults its body would have on a machine with
  no buffers. For assertions that describe only memory, the block's
  specification is derivable exactly when its body has a proof in textbook
  sequential separation logic. A spinlock's acquire can use any block body
  that sequentially tests and sets the flag.
- **A use for write order.** The same calculus proves message passing with
  no lock and no fence: a reader that sees the flag sees the data. The
  proof depends on the order in which the writes reach memory. Temporal
  conjunction expresses that order, its strong form adds that the cells
  are different, and the spatial conjunction loses the order.
- **A proof system for assertions.** 52 rules, proved sound. Completeness
  is not claimed.
- **Worked examples**, all derived in the calculus: a store followed by a
  fence, reading one's own buffered write, a shared container, the
  dissertation's own message-passing example, named locks built on the
  machine's single global lock, and a producer/consumer mailbox.

The results are about partial correctness. They say nothing about
termination, fairness or deadlock.

## Building and checking

Requires [Rocq](https://rocq-prover.org) 9.3 and nothing beyond its
standard library. Validated on macOS with Rocq 9.3.0 and OCaml 5.5.2.

```sh
brew install rocq
make check
```

`make` compiles everything listed in `_CoqProject`. `make check` also runs
the independent kernel checker over [`theories/Audit.v`](theories/Audit.v),
which prints the assumptions of 1,895 theorems. Every one is reported as
closed under the global context: there are no axioms and no admitted
proofs.

The report is built with [Tectonic](https://tectonic-typesetting.github.io):

```sh
tectonic paper/weak-memory-local-reasoning-revised.tex
```

## Where to look

| Path | Contents |
| --- | --- |
| [`paper/`](paper) | The report, in LaTeX, with a built PDF. |
| [`theories/`](theories) | The Rocq development: 250 files, about 41,000 lines. |
| [`notes/`](notes) | Design notes. [`current-calculus.md`](notes/current-calculus.md) compares the repaired lock calculus with the dissertation rule by rule (it predates the second calculus for unlocked access, which is described in Section 9 of the report), and [`paper-theorem-index.md`](notes/paper-theorem-index.md) maps the report's claims to theorems. |
| [`review/`](review) | The working record: checkpoint reports, review requests and responses, kept as written. |
| [`scripts/`](scripts) | Bounded searches that were used to look for counterexamples before attempting general proofs. |

Some entry points into `theories/`:

| Result | File |
| --- | --- |
| The safety predicate and validity | [`OwnedSafety.v`](theories/OwnedSafety.v) |
| The calculus, soundness and adequacy | [`OwnedCalculus.v`](theories/OwnedCalculus.v) |
| The assertion proof system and its soundness | [`AssertionDerivation.v`](theories/AssertionDerivation.v), [`AssertionSoundness.v`](theories/AssertionSoundness.v) |
| Inconsistency of the original calculus | [`OriginalPointsToDerivations.v`](theories/OriginalPointsToDerivations.v), [`OriginalStrongFrame.v`](theories/OriginalStrongFrame.v) |
| Other counterexamples to original claims | [`OriginalLocalCounterexamples.v`](theories/OriginalLocalCounterexamples.v) |
| Why the side conditions are needed | [`OwnedNecessity.v`](theories/OwnedNecessity.v) |
| The shared container | [`OwnedContainerDerivation.v`](theories/OwnedContainerDerivation.v) |
| The dissertation's message-passing example | [`MessagePassingDerivation.v`](theories/MessagePassingDerivation.v), [`MessagePassingAdequacy.v`](theories/MessagePassingAdequacy.v) |
| Unsoundness of the original daring rules | [`DaringCounterexamples.v`](theories/DaringCounterexamples.v) |
| The lock-free calculus, soundness and adequacy | [`BufferedPoolCandidate.v`](theories/BufferedPoolCandidate.v), [`BufferedPoolCalculus.v`](theories/BufferedPoolCalculus.v) |
| Fenced Dekker | [`BufferedDekkerDerivation.v`](theories/BufferedDekkerDerivation.v), [`BufferedDekkerAdequacy.v`](theories/BufferedDekkerAdequacy.v) |
| Unfenced message passing | [`WriteOrder.v`](theories/WriteOrder.v), [`UnfencedMessagePassing.v`](theories/UnfencedMessagePassing.v), [`UnfencedMessagePassingAdequacy.v`](theories/UnfencedMessagePassingAdequacy.v) |
| Locked blocks run as single steps | [`BlockReduction.v`](theories/BlockReduction.v), [`BlockPoolCalculus.v`](theories/BlockPoolCalculus.v) |
| Sequential separation logic for block bodies | [`SequentialLogic.v`](theories/SequentialLogic.v), [`SequentialBlocks.v`](theories/SequentialBlocks.v) |
| The spinlock with a buffered release | [`SpinLock.v`](theories/SpinLock.v), [`SpinLockClient.v`](theories/SpinLockClient.v), [`BlockLimits.v`](theories/BlockLimits.v) |
| The temporal frame rule across a release | [`TemporalFrameApart.v`](theories/TemporalFrameApart.v), [`TemporalFrameAddresses.v`](theories/TemporalFrameAddresses.v) |
| Named locks and the mailbox | [`NamedLockRules.v`](theories/NamedLockRules.v), [`MailboxDerivation.v`](theories/MailboxDerivation.v), [`MailboxAdequacy.v`](theories/MailboxAdequacy.v) |

## Scope

The development covers Chapter 4 of the dissertation, the concurrent
logic. Not covered:

- one calculus for everything: the second calculus allows short locked blocks
  beside unlocked access, but it does not include the first calculus's
  reasoning about whole critical sections;
- allocation, recursive predicates, permissions and the other extensions
  of Chapter 5;
- a soundness proof for the sequential logic of Chapter 3, whose assertions
  describe buffers (the sequential logic used here for block bodies describes
  only registers and a heap).

The soundness theorem for the lock calculus assumes that the invariant comes from a restricted
fragment and that there are at least two processors. The report explains
both assumptions and shows that neither can simply be dropped.

## How this was made

The proofs and the report were written with AI assistance, using ChatGPT
Astra, Claude Fable and Claude Opus. The models shared the work of
proposing the design, developing the proofs, reviewing them and writing
the report. The `review/` directory is the record of that exchange. Every
theorem cited in the report is checked by the Rocq kernel.

## Source

Ian Anthony Wehrman, *Weak-Memory Local Reasoning*, PhD dissertation, The
University of Texas at Austin, December 2012.
[PDF][dissertation] · [LaTeX source][latex]

The definitions were transcribed from the LaTeX source at blob
`ac4c24370dc22b3ca0892294206c2c6ac138d993`.

## License

[MIT](LICENSE).

[dissertation]: https://wehrman.org/pub/dissertation.pdf
[latex]: https://github.com/iwehrman/Weak-Memory-Local-Reasoning
