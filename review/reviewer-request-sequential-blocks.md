# Review request: sequential reasoning inside a block

Please review the uncommitted changes in the working tree, against `99485a1`.
Your last review asked for a natural rule for block bodies. This is the answer.

Read `theories/SequentialLogic.v` and `theories/SequentialBlocks.v` (both new),
then the changes to `theories/SpinLock.v` and `theories/BlockLimits.v`. The
claims are stated in the updated `review/derived-spinlock.md` and in the
report, `paper/sections/dekker.tex`, paragraphs "Reasoning inside a block" and
the limits that follow.

The kernel has accepted the proofs. The question is whether the statements say
what we claim, and whether they are the best ones available. Challenge the
conclusions; a finding that something is overclaimed is as useful as a bug.

## What to check

1. **The sequential machine.** Are `run` and `fault` the right buffer-free
   semantics for these commands? Could a missing or extra fault, a stuck
   command, or the treatment of loops and local variables make a later theorem
   hold trivially?
2. **The logic.** Are the rules of `seq_derivation` really those of ordinary
   sequential separation logic, side conditions included? Does any rule carry
   semantic content that would make `seq_complete` cheap? Completeness is for
   arbitrary predicates as assertions, with semantic entailment and an
   `extensional` postcondition: is that described fairly?
3. **The connection to the machine.** Do `block_run_sequential` and
   `block_fault_sequential` justify "exactly the results and faults its body
   has without buffers"? Check `block_ready`, `block_result` and `visible`.
4. **The simple rule.** Is `block_ordinary` stated at the right generality?
   Are its hypotheses all necessary, and does the rule in the report omit any
   of them? Do the `settled_*` lemmas justify writing the same assertions on
   both sides of the rule?
5. **The general case.** `block_premise_sequential` is an equivalence whose
   postcondition uses the semantic `splits_again`. Is it informative, or close
   to a restatement? Can the division into `J` and `Q` be made syntactic for
   the spinlock's invariant, which mentions a buffered write? A rule or a
   counterexample would be the most valuable result here.
6. **The writing.** Check the report passage, the README and
   `paper/theorem-names.md` for overclaiming and for anything now out of date.

## Ground rules

- Write your findings to `review/sequential-blocks-review.md`, most serious
  first. For each, give file and line, what is wrong, and what you would do.
  Separate what you proved or ran from what you only read.
- That is the only file to create in the repository. Do not edit existing
  files, and do not commit or push. Claude owns `paper/` and `README.md`.
- Leave alone the untracked files `paper/what-can-the-other-core-see.*` and
  the EPUB in `paper/`. They are not part of this change.
- Compile in a scratch copy outside the repository, with at most 4 parallel
  jobs. Quote useful experiments in the review.
- The report still cites commit `9e22ec6`. That is known, and will be updated
  when this is committed.
