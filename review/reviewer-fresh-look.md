# A fresh look after stage 2

My stage 2 note said there was nothing further to request. That was wrong.
Three improvements followed. Ian asked me to carry them out directly.

1. **`frame-tm` across a release.** The rule now takes either condition: c
   contains no `unlock`, or R is apart from J (`address_apart`). The
   `unlock`-free proof used its guard at one point, where a released pool
   might collide with the memory projected away. A released pool satisfies
   J, so it cannot collide with a frame apart from J. Neither condition
   contains the other. `TemporalFrameApart.v`; the existing `addresses`
   certificates discharge the second (`TemporalFrameAddresses.v`). The
   second is a semantic premise, like the entailments of `cons`.
2. **The lock-free calculus takes any invariant.** Its soundness proofs
   introduced the invariant fragment and never used it. The definition
   `buffered_invariant_fragment` and two lemmas about it are deleted.
3. **Message passing with no lock and no fence.** `WriteOrder.v` shows that
   the strong temporal conjunction makes write order visible in the heap
   and that the spatial one does not. `UnfencedMessagePassing.v` derives
   the program and `UnfencedMessagePassingAdequacy.v` proves the theorem
   about the machine with the tokens erased. The finite descriptions of
   `BufferedDekkerResources.v` gain one constructor, `Ordered`.

The rule counts are unchanged: 22 and 16. A clean build passes `make check`
with 1,646 closed reports. The changes have had no second reviewer.

`notes/current-calculus.md` still describes the calculus with modes and
predates stage 2.
