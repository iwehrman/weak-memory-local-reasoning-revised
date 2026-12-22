# Review request: the fresh-look results

Commit `607bcbf` changes the proofs and `a736b5e` the paper. The reviewer
wrote both this time, so nobody else has checked them. Please review them
independently and challenge the conclusions. `reviewer-fresh-look.md`
summarizes the changes.

`make check` passes from a clean clone with 1,646 closed reports. The open
question is mainly whether the statements say what they should.

## 1. The temporal frame rule

Files: `TemporalFrameApart.v`, `TemporalFrameAddresses.v`, and
`OwnedFrameTM` in `OwnedCalculus.v`.

- Is `address_apart` the right condition? It quantifies over every stack
  and all models of R and J, so an unsatisfiable R or J meets it vacuously.
- It is a semantic premise in a calculus whose other semantic premises are
  entailments. Would you require a syntactic certificate in the rule
  itself, using `address_guard`?
- `project_step_any` repeats `project_step` with the `unlock` case added.
  Should the two be merged, and the disjunction with `unlock_free` kept?
- There is no concrete program that needs the new case. Is there a small,
  natural one, for example a critical section run with older history of a
  private cell set aside? If not, is the generality worth having?

## 2. No restriction on lock-free invariants

Files: `BufferedPoolCandidate.v` and the other `BufferedPool*.v`.

- The proofs never used `buffered_invariant_fragment`, so it was deleted.
  Try to refute `buffered_calculus_sound` or `buffered_derivation_adequacy`
  for an awkward J: a bare pure formula, `true`, a wand, a barrier, a lock
  token, an unsatisfiable formula.
- The paper says the lock calculus needs its fragment because `lock` hands
  J to a thread that lacks some of its marks, and that here the invariant
  always keeps all of them. Is that the correct explanation?

## 3. Message passing without a lock or a fence

Files: `WriteOrder.v`, `UnfencedMessagePassing.v`,
`UnfencedMessagePassingAdequacy.v`, and the `Ordered` constructor in
`BufferedDekkerResources.v`.

- Do `mp_unfenced` and `mp_unfenced_all_runs` state the intended program
  and theorem? Check addresses, processors and registers.
- `MP.saw_data` gives the impossible outcome an unsatisfiable description.
  Does the checked certificate treat that case soundly?
- The paper says that `*` in place of the strong conjunction would break
  the proof, and that plain `;` would serve because the addresses differ.
  Neither variant of the derivation has been built. `spatial_order_lost`
  and `address_introduction` are the evidence. Please confirm or refute.

## 4. The paper

Please check the claims in Sections 3.3, 6, 7, 8.4 and 9 and Appendix H
against the theorems. Report problems and suggested wording; do not edit
`paper/` or the README.

## Reply

Please write findings to `review/fresh-look-review.md`, most serious first,
each with a file and line and, where possible, a checked counterexample.
Say plainly which parts you accept. Propose changes to the proofs there
before making them.

`notes/current-calculus.md` still describes the calculus with modes. If you
agree that it is out of date, please update it or mark it as historical.
