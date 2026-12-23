# Sequential reasoning inside a block

Reviewed the working tree against `99485a1`, including both new Rocq files. I found one false rule as printed, no soundness defect in the new Rocq statements, and two stronger rules worth adopting. “Checked” below means I compiled an additional proof in a scratch copy. “Read” identifies my assessment of the existing statements and prose.

## 1. The printed acquire rule can promise a false postcondition (Q6)

**High · Checked counterexample.** `paper/sections/dekker.tex:223–240` gives transferability as the acquire condition but omits `x ∉ fv(I)`. This omission predates the new paragraph and matters directly to the exchange it illustrates. Compare `theories/SpinLock.v:253–254,440–446,470–480,545–557` and the correct list in `review/derived-spinlock.md:41–48`.

Take processors 1 and 2, flag address 1, register 0 as x, and **I = (x = 1) ∧ emp**. This is in the fragment, hence transferable. Start unlocked with empty buffers, x = 1, the flag at 0, and an empty local resource. `spin_initialize` establishes Spin. The first exchange reads 0 into x, writes 1, flushes and unlocks. Acquire terminates with x = 0. No division of the final memory can make x = 1. Exclusivity is a release condition and is unnecessary for this acquire test.

I checked the exchange failure separately and proved the following for the full acquire, using `execution` on the original machine and `block_derivation_adequacy` (`theories/BlockPoolCalculus.v:105–113`). Here D is the two-processor domain, O1 is 1, and `one` is the all-ones stack.

```coq
Lemma acquire_trace : exists m, execution D 19 (spin_acquire O1 O1 0)
  one start halt (update (update one 0 1%Z) 0 0%Z) m.
Lemma acquire_fresh_needed :
  ~ block_derivation D (spin_invariant O1 guard1) A.Emp
      (spin_acquire O1 O1 0) guard1.
```

**Fix.** State freshness beside the display, extending it to the entire pool for the family rule. Say that i is active for release, as the theorem requires. The named-lock presentation already makes the scratch-register condition explicit (`paper/sections/proofs.tex:169–171`). Keep the one-cell exchange triple as printed, with v understood as a logical value.

## 2. The general equivalence leaves a substantial obligation at the boundary (Q5, Q6)

**Medium · Read.** `paper/sections/dekker.tex:194–200,252–255` and `review/derived-spinlock.md:96–99` acknowledge a semantic split. “In the same way” and “nothing is lost” can still suggest a single proof from a heap interpretation of J * P. Compare `theories/SequentialBlocks.v:174–203` with `theories/BlockPoolRules.v:35–43`. The quantifiers are **for every ready initial split, derive a triple**. Its precondition fixes the entire stack and shared heap up to pointwise agreement. Its postcondition closes over the original resources. For every representative of the result it must recover a full pool satisfying J and a local resource satisfying Q, with the original buffers, no new addresses and at most the actor's mark added locally (`theories/BufferedPoolCandidate.v:35–42`). The initial stack argument of `splits_again` itself is unused.

This really removes the search over solo executions and flush schedules. The split clause is essentially copied from the premise. The forward proof derives the reachable states and then invokes the original premise for each result. Intermediate predicates may mention buffers too. Nothing in the type enforces the last sentence of `SequentialBlocks.v:180–181`. A bare final J * Q can miss the mark budget even with no pending writes (finding 4).

**Fix.** State the quantifier order and the mark condition explicitly. Describe the equivalence as eliminating buffered execution from the body proof. Drop the unused parameter. Keep the semantic rule for general assertions and give Spin the following derived rule.

### A reusable Spin rule (checked)

`theories/SpinLock.v:46–89,253–345` currently proves the split for one implementation. I generalized the proof to **any** sequential body c with two one-cell triples. The client need supply no `splits_again` proof. Here is the checked interface with section parameters made explicit.

```coq
Definition bit (v : value) := v = 0%Z \/ v = 1%Z.
Definition cell l v := hcell (EVal (Z.pos l)) (EVal v).
Definition test_and_set l x c := forall v, bit v ->
  seq_derivation (cell l v) c (fun t h => cell l 1%Z t h /\ t x = v).

Theorem spin_body active actor flag x I c :
  test_and_set flag x c ->
  (forall y, In y (A.fv I) -> ~ In y (S.modifies c)) ->
  transferable active actor I ->
  block_premise active (spin_invariant flag I) A.Emp actor
    (block_code actor c) (nl_loop_invariant x I).
```

Apply `BlockAtomic`. For a syntactic condition on I, use `invariant_fragment I` and `invariant_fragment_transferable` (lines 247–251). The resulting client rule uses ordinary sequential derivations, the syntactic register check and the fragment check. The general version retains semantic transferability. This is a sufficient rule for the test-and-set contract, with the usual partial-correctness interpretation.

* Frame `without h flag` as at lines 63–74. For each bit v obtain x = v and the heap updated at the flag. Use `run_unmodified` for agreement on fv(I), then `spin_invariant_fv` for Spin. No equation for the entire final stack is needed.
* For a held flag **or a pending release**, the heap contains 1. Writing 1 back leaves the heap unchanged. Keep the original split, including all pending writes, and return emp with x = 1.
* For a flushed release the heap contains 0. The temporal mark condition forces the releaser's earlier buffer to be empty. Use `drained_use`, transfer I to the actor, and put just the flag at 1 in the pool. Keep the domain and buffer arguments of lines 301–344. The result is I with x = 0.

I derived the two triples from `exchange_triple` by existentially hiding the initial stack. I also checked a second implementation, `y := 2; exchange_code flag x`, for fragment I with x and y absent from fv(I). This can change another register, so the existing whole-stack specification alone would be too strong. Factor this case analysis out once. The current limits accurately describe the implementation, but the semantic work need not recur per body.

## 3. Scope “exactly” to a ready, isolated transition (Q3, Q6)

**Medium · Read, with a checked boundary case.** `README.md:47–49` and `paper/sections/dekker.tex:181–186` should name the starting state. The equivalences in `theories/SequentialBlocks.v:132–160` cover `block_code i c` with i active, its buffer empty and the lock free. Without readiness both block relations are false by definition (`theories/AtomicBlocks.v:74–83`). I checked that `assert false` faults sequentially and has no block fault for an inactive actor. A nonempty own buffer can also delay entry and change the heap before LOCK. The empty exit buffer belongs to a successful return. An abort inside the body need not drain it.

The result compares registers and heap pointwise, preserves every buffer and leaves the lock free. Every sequential result can be represented by putting its heap beside the entry buffers and an empty blocked set. A fault corresponds to existence of a finite aborting prefix. There is no claim about its residual state, timing, divergence or progress. In an actual parallel trace other processors may enqueue writes or assign registers. The separate simulation for structured programs relates executions in one direction (`theories/BlockReduction.v:572–586,597–608`). It does not freeze those components throughout a wall-clock interval.

**Fix.** “Once the block can enter, its isolated transition has exactly the terminating stack and heap results and possible faults of its sequential body on the entry heap.” Keep the parallel qualifications at `dekker.tex:169–179,257–263`. For literal coverage of all `solo_body` syntax, allow inert skip labels in the statement or prove normalization. `AtomicBlocks.v:61–68,130–135` exempts skip, whereas `block_code` labels even skip with i. Qualify the constant-label claim in `review/derived-spinlock.md:95` accordingly.

## 4. The simple rule is sound and can be made an equivalence (Q4, Q5)

**Strengthening · Checked.** `theories/SequentialBlocks.v:219–257` uses fragment membership of J and P to empty the input buffers, and membership of Q to change the local marks. Keep the fragment rule for users. The following weaker sufficient hypotheses expose the two jobs separately.

```coq
Definition empty_at_entry active J P i := forall s (m : memory),
  persistent_full_satisfies active s m (A.Spatial J P) ->
  block_ready active i m -> forall j, buffers m j = [].

Theorem ordinary_exact (active : processor_domain) J P i c Q : active i ->
  empty_at_entry active J P i -> transferable active i Q ->
  (seq_derivation (settled active (A.Spatial J P)) c
                  (settled active (A.Spatial J Q)) <->
   block_derivation active J P (sequential_block i c) Q).
```

I checked the forward direction without `active i` and the reverse with **only** `active i`, for arbitrary J, P and Q. For the forward proof use the joined model at entry and transfer Q to the singleton mark at line 250. Move `transferable` upstream if adopting this. For the reverse, two observations are useful independently.

1. For a single `sequential_block`, even `block_valid` implies `block_premise`. Take safety at index 2 with the reflexive future and empty frame. Exclude `BlockFault`, take any `BlockRun`, strip the empty frame, retain its update and use terminal safety at index 1. See `theories/BlockPoolSafety.v:190–206` and `theories/BufferedPoolAdequacy.v:9–25`. Together with `BlockAtomic` and soundness, this makes the general characterization apply to derivability itself.
2. Split a settled input by `pool_split`. Use `spatial_whole_equiv` to take the exact input heap with empty buffers and no blocked processors. It is ready. Transfer faults and runs, choose the corresponding empty-buffer output and rejoin by `pool_join`. The settled post is extensional by `persistent_full_agrees` and heap agreement, so `seq_complete` applies. An inactive actor would make the block premise vacuous.

**Checked independent failures if a restriction is simply deleted.** Each row proves both the settled sequential derivation and the negation of the block derivation. Use actor 1, active processors {1,2}, and W = the write of 17 to address 3 by processor 2 (`theories/SpatialFramingExamples.v:8–26`).

| Restriction removed | J | P | Body | Q | Failure |
|---|---|---|---|---|---|
| J in fragment | W | emp | [3] := 17 | emp | Store faults |
| P in fragment | emp | W | [3] := 17 | W | Store faults |
| Q in fragment | emp | emp | skip | bar₂ | Mark 2 unavailable |

Settled W forces the flushed cell, so the store preserves it. A ready input can instead have an empty heap and just the pending write in buffer 2. Processor 1 cannot see it. In the last row full marks make the settled barrier true on the empty heap. An unmarked empty local resource satisfies emp and can gain only mark 1. The inversion above rules out *every* derivation in all three examples.

**Notation.** The grammar in `paper/sections/calculus.tex:109–116` matches `theories/InvariantFragment.v:79–87`. The six `settled_*` laws (`SequentialBlocks.v:259–334`) justify the display at `dekker.tex:187–195` for a nonempty active domain, including the stack update under ∃. There is no missing activity premise in `block_ordinary`. For literal replacement of settled cells by ordinary cells, mention nonemptiness or perform the translation under readiness. With no active owner a singleton heap satisfies `hcell` but cannot satisfy the writer cell (`InvariantFragment.v:16–22`). I checked that `settled_emp` needs no domain premise and `settled_star` needs **none** of its three premises. Use `protocol_empty_satisfies` and `full_spatial_elim` with `spatial_free_parts` and `spatial_empty_buffer_parts` (`theories/OwnershipProtocol.v:36–43`, `theories/PrivateOwnership.v:26–46`). This simplifies the translation without licensing the three invalid rules above.

## 5. Qualify completeness and distinguish the two sequential logics (Q2, Q6)

**Editorial · Read.** `paper/theorem-names.md:93–95` and the heading at `theories/SequentialLogic.v:176` leave completeness unqualified. At lines 39–77, 177–179 and 251–283 assertions are arbitrary Rocq predicates, consequence uses semantic entailment and `SeqExists` allows a family of proofs indexed by an arbitrary type. The sequence cut and loop invariant can quantify over states carrying proofs of reachability. No rule imports validity, safety or execution as a premise. This is substantive relative completeness, with considerable expressiveness available to the proof. Only the post must respect pointwise equality of registers and heap. This is a property of the predicate, consistent with the absence of an extensionality axiom.

**Fix.** Label the result “partial-correctness soundness and relative completeness for predicate assertions with semantic entailment and extensional posts.” Mention this once near `dekker.tex:194–200`. In `README.md:119–129` and `paper/sections/open.tex:18–22`, distinguish the new buffer-free logic from Chapter 3's temporal assertion language (`theories/Assertions.v:5–45`, `theories/Specifications.v:5–11`). The latter's soundness remains open here. The “pending” comment in `theories/Languages.v:122–124` could now point to the locked-block result. The theorem index correctly identifies the exchange and need not repeat results already named in the text. Qualify initialization there with “for fragment I” (`SpinLock.v:561–562`).

## What I accept after reading the proofs

* **Q1.** `theories/SequentialLogic.v:9–36,76–77` agrees with `theories/Languages.v:10–59`, `theories/OperationalSemantics.v:12–57,71–79` and `theories/AtomicBlocks.v:17–54`. Invalid or absent addresses fault on both loads and stores. Stores cannot allocate. Expressions are total, the old stack supplies load addresses and only assignment and load change registers. There is no local binder in the command syntax. False assume blocks safely, false assert faults, choice admits either result and either fault, and iteration includes zero repeats and faults after any finite number of successful repeats. The while abbreviation filters exits. Skip is terminal and a sequential fence is inert. I separately checked a blocked sequence, a load through its own destination, and a loop that can exit immediately or fault on its second iteration.
* **Q2.** The load rule freezes the old location and value and substitutes into a stack predicate. It does not require a fresh destination. Store uses a singleton with existential old contents. Meta-level witnesses in `SeqExists` leave c and Q fixed. The frame must be invariant under changes confined to modified registers. `run_frame` uses safety on the smaller heap, and `fault_frame` rules out new faults on the extension (lines 53–74,92–134,147–174). These are ordinary local rules. The exchange and flicker proofs actually use them (`SpinLock.v:46–74`, `theories/BlockLimits.v:33–49`).
* **Q3.** `theories/Machine.v:40–46` looks up the newest write. Appending overrides exactly its address. On a head flush a later write wins if present, otherwise the heap supplies the flushed value. Thus `visible` survives flushing. Backward reconstruction covers aborting prefixes with writes still pending. The converse flushes immediately after each store, so even fences are enabled (`SequentialBlocks.v:14–17,33–86,96–130`). I found no missing finite behavior within the stated boundary.

## Verification record

I copied only the build inputs and Rocq sources under `$TMPDIR/sequential-review.DFnn17lU`, without compiled objects. Rocq 9.3.1 passed `make -j4 check`, including `rocq check -silent -Q theories WMLR WMLR.Audit`. I counted 250 project sources, 40,744 lines and 1,877 “Closed under the global context” results, consistent with `README.md:76–79,92` and `paper/sections/mechanization.tex:4–8`. The copied inputs compared byte-for-byte equal to the working tree after testing.

Additional scratch modules were `Ordinary.v` (generalizations and inversion), `Limits.v` (three failed relaxations), `SpinRule.v` (generalized using the existing split proof and two implementations) and `Probes.v` (semantics, emp and freshness). I compiled each with `rocq compile -Q theories WMLR` and independently checked all four with `rocq check -silent -Q theories WMLR Probes Limits SpinRule Ordinary`. The quoted results are scratch experiments, outside the project's audit. I reviewed the report sources, without rebuilding the PDF.
