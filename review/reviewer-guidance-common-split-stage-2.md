# Reviewer response to stage 1, and the stage 2 handoff

Responds to `review/common-split-stage-1.md` and the uncommitted working
tree on top of `902a2e2`.

**Recommendation.** Proceed to stage 2, after three short results
(section 4). Make the common split the strong temporal conjunction of the
logic, as a primitive connective, and remove the abbreviation. Make the
calculus a single judgment with no mode index. Keep the temporal frame
rule with its side condition.

## 1. What I verified

- A clean copy of the working tree passes `make check` on Rocq 9.3.1:
  1,558 closed reports, exit 0, no axioms reported.
- I read every statement in `CommonAlgebra.v`, `CommonExchange.v`,
  `CommonRules.v`, `CommonForwarding.v` and the additions to
  `CommonLaws.v` against the table in the report. They match.
- `separated_frame` and `original_stm_premise_invalid` are in
  `CommonLaws.v` as I wrote them.
- `owned_safe` is now `owned_safe_pred` at assertion denotations. The
  two are convertible, so the accepted safety predicate is unchanged.
  Once ⋄ is syntax the predicate form has no remaining client, and I ask
  below for it to be removed.

All rows of the table are accepted as stated.

## 2. The common split is the dissertation's own operation

This settles the question of replacement, and it was not in either of
our earlier notes.

The dissertation defines strong temporal separation on memories as a
single operation. In the sequential chapter it is introduced first, as
"the element of the set μ0 ∗ μ1 in which the writes of μ0 all precede
the writes of μ1", and weak temporal separation is its relaxation. The
multiprocessor chapter defines `ν0 ⋉ ν1` as `ν0 ; ν1` when the two are
both temporally and spatially compatible. Both definitions use one pair
of parts. That is `common`.

The slip is in the lifting to assertions. The dissertation observes that
`μ0 ⋉ μ1 = μ` iff `μ0 ; μ1 = μ` and `μ ∈ μ0 ∗ μ1`, with the same `μ0`
and `μ1` on both sides, and then defines
`P ⋉ P′ ≝ (P ; P′) ∧ (P ∗ P′)`. The conjunction lets the two sides pick
different parts.

So ⋄ is not a new connective. It is the assertion that the
dissertation's memory operation determines, and the abbreviation is an
error of the same kind as the others in Section 3.1 of the paper. The
laws the dissertation claimed for `⋉`, and its frame rule, are true of
the operation it defined.

Please check this reading against the dissertation source
(`dissertation.tex`, the paragraphs beginning "Spatial separation
results in a set of states", "Finally, we note the fact that the strong
temporal separation can be defined", and "As in the sequential case, we
may define a strong variant") and say if you disagree.

## 3. Answers to the five questions

### 3.1 Is enough of the algebra recovered? Yes.

Neither surviving qualification is about ⋄.

- **Lock exclusion (E6)** has the same side condition for `∗` and `;`
  already. It is a fact about how the lock is represented.
- **Small exchange** needs no qualification once it is stated properly.
  The three conjunctions are ordered `⋄ ≤ ∗` and `⋄ ≤ ;`, with `∗` and
  `;` incomparable. T7 and T8 hold for every pair `(•,○)` with `• ≤ ○`:
  `(⋄,⋄)`, `(⋄,∗)`, `(⋄,;)`, `(∗,∗)`, `(;,;)`. The refuted "literal"
  cases are the pairs where `• ≤ ○` is false. I would describe the
  result that way and drop the literal and uniform readings from the
  headline.

The full exchange law is the one that matters. `(P ∗ Q) ⋄ (R ∗ S) ⊨
(P ⋄ R) ∗ (Q ⋄ S)` with a shared unit and `⋄ ≤ ∗` is the exchange law of
concurrent algebra studied by Hoare and others, with ⋄ as sequential and
`∗` as concurrent composition. The dissertation cites that work
(its reference for the small exchange laws) when it states these laws.
The law holds for ⋄ and fails for `;`.

One thing to settle in stage 2 before anything else: the unit laws are
proved for denotations of the present grammar. With ⋄ in the grammar the
mark-insensitivity argument needs a ⋄ case. I expect it to go through,
because ⋄ uses the witnesses of `;`. Treat it as the go/no-go.

### 3.2 The forwarding obstruction

`forwarding_uses_overlap` is correct and the class
`disjoint_load_input` is a fair over-approximation: it covers both load
axioms, spatial and common frames, consequence, case splits and
existentials. It shows that a derivation of the buffered read from the
present load axioms must use `frame-tm`.

It does not show that overlap mode is needed, and the report is careful
not to say so. Two different things are being called "overlap":

- **Framing a history at the same address.** This is `frame-tm`. It is
  the dissertation's central rule and Ian's introduction is built on it.
  Its side condition, no `unlock`, is exact by the trilemma. Keep it.
- **The mode index on the judgment.** This is a device of the soundness
  proof. The calculus the paper displays already has no modes.

So my answer to "can the two ownership modes be eliminated" is yes, from
the calculus, and they should be. Section 5 specifies a judgment with no
mode index. Soundness for it is one induction proving two things at
once: disjoint-mode validity, and overlap-mode validity when the command
has no `unlock`. The `frame-tm` case uses the second for its premise.
`owned_overlap_derivable_iff_unlock_free` is most of that argument
already.

Result 4.2 asks whether overlap mode can leave the semantics as well.

I considered replacing `frame-tm` by load and store axioms with a
history prefix, `{R ; (A ⋄ P)}`, which would remove overlap mode
outright. I do not recommend it. It trades one general rule for prefixes
on four axioms, and `frame-tm` over compound commands would be lost.

### 3.3 Replace, retain both, or something else? Replace.

- ⋄ becomes a constructor of the assertion grammar, written `⋉` in the
  paper. It takes the name "strong temporal conjunction".
- `strong_temporal` as an abbreviation leaves the grammar, the axioms
  and the proof system. Anyone who wants `(P ∗ Q) ∧ (P ; Q)` can write
  it. The files that refute its laws keep a local definition and stay
  as the record of why the abbreviation was wrong.
- No residuals for ⋄. The three existing implications stay. Two more
  connectives with no use would cost more than the symmetry is worth.

For a user this is one connective with the laws they expect, and a
frame rule with no side condition beyond the usual one on variables.

### 3.4 Results worth having first

See section 4. The first could change the axioms, so it comes before the
grammar is fixed.

### 3.5 Stage 2

See section 5.

## 4. Three results before stage 2

Each is a search followed by a proof or a countermodel. Report on all
three before changing the grammar.

### 4.1 A right-side frame rule for commands that do not store

The dissertation records that earlier versions had

```
{P} c {Q}
──────────────────────   frame-stm-r
{P ⋉ R} c {Q ⋉ R}
```

and a load axiom with no tail, `{e ⇝ᵢ v} x := [e]ᵢ {e ⇝ᵢ v ∧ x = v}`.
It dropped the rule because it is unsound for store: a store appends
after `R`'s writes. It then sketched a "top of buffer" assertion to
recover it, and did not pursue that.

**Conjecture.** With ⋄ for `⋉`, the rule is sound in both modes for every
command that contains no store, given the variable condition on `R`.

My reasons: a load reads the newest write to its address and `R` is at
other addresses; fence, lock and unlock require the actor's buffer to be
empty, which `R`'s later writes on that processor can only delay; and no
other primitive adds a write.

If it holds:

- `load` and `load-any` lose their tails and become the small axioms.
  The tailed forms are derived.
- ⋄ has a left frame rule for all commands and a right frame rule for
  commands that enqueue nothing. That is the symmetric statement the
  dissertation wanted.

Store keeps its tail either way. If the conjecture fails for some
store-free command, give the countermodel and we keep the tailed load
axioms.

### 4.2 Does overlap mode follow from disjoint mode without `unlock`?

**Conjecture.** If `c` contains no `unlock` then
`owned_safe DisjointMode J n c s local post` implies
`owned_safe OverlapMode J n c s local post`.

If it holds, `frame-tm` is sound for every valid specification of an
`unlock`-free command, not only the derivable ones, and the soundness
theorem needs no second clause. Overlap mode becomes a lemma. If it
fails, the countermodel is worth a sentence in the paper, and the
two-clause induction of section 3.2 stands.

### 4.3 Complete the exchange picture

- Full exchange for the pair `(⋄, ;)`:
  `(P ; Q) ⋄ (R ; S) ⊨ (P ⋄ R) ; (Q ⋄ S)`. I expect a refutation,
  because `Q` and `R` must swap on a shared processor.
- The converse of T9. Also expected to fail.

These fix the statement "full exchange holds for exactly `(⋄, ∗)`".

## 5. Stage 2 handoff

### 5.1 The final logic

**Assertions.** `emp`, barrier, lock, write, pure formulas, `∧`, `∨`,
`∃`, the three implications, and three conjunctions: `P ∗ Q`, `P ; Q`
and `P ⋉ Q`, where `⋉` is the common split. Cell and points-to remain
abbreviations.

**Assertion rules for `⋉`.** Added to `assertion_derivation`:

| Rule | Source |
| --- | --- |
| `emp ⋉ P ⊣⊢ P ⊣⊢ P ⋉ emp` | `common_unit_*` |
| `(P ⋉ Q) ⋉ R ⊣⊢ P ⋉ (Q ⋉ R)` | `together_assoc` |
| monotonicity | `common_mono` |
| `P ⋉ Q ⊢ P ∗ Q` and `P ⋉ Q ⊢ P ; Q` | `common_inclusions` |
| `(P ∗ Q) ⋉ (R ∗ S) ⊢ (P ⋉ R) ∗ (Q ⋉ S)` | `together_exchange` |
| `P ⋉ (Q ; R) ⊢ (P ⋉ Q) ; R` and `(P ; Q) ⋉ R ⊢ P ; (Q ⋉ R)` | `common_over_temporal` |
| `(P ⋉ Q) ; bar ⊣⊢ (P ; bar) ⋉ (Q ; bar)` | `common_barrier_distribution` |
| pure conjuncts, `∨` and `∃` distribute | as for `∗` and `;` |
| introduction from `;` (below) | `separated` |

The small exchange laws over `∗` are derived from full exchange and the
units, and should be derived in the system, not added.

**Introduction.** A user needs a way to obtain `P ⋉ Q` from `P ; Q`.
The semantic fact is `separated`. Give it one syntactic rule: define the
address expressions of an assertion for the fragment built from atoms,
the three conjunctions, pure conjuncts and `∨` (none for `emp`, barrier,
lock and pure formulas), and admit

```
(all addresses of P differ from all addresses of Q) ∧ (P ; Q)  ⊢  P ⋉ Q
```

When one side has no addresses the premise is empty, which gives the
barrier and lock laws `P ; bar ⊢ P ⋉ bar` and `P ; lock ⊢ P ⋉ lock` for
arbitrary `P`. The existing rule that distinct cells compose spatially
iff temporally becomes a consequence. Choose the exact formulation that
proves soundness most directly, and tell me what it is.

**The judgment.** One inductive type `J ⊢ {P} c {Q}`, no mode index, no
`weaken` rule:

- `skip`, `assume`, `assert`, `assign`, `fence`, `lock`, `unlock` as
  now.
- `load`, `store`, `load-any`, `store-any` with `⋉` as the primitive.
  Tail-free load axioms if 4.1 holds.
- `frame-sp`: any command.
- `frame-stm`: `{P} c {Q}` gives `{R ⋉ P} c {R ⋉ Q}`, any command.
- `frame-stm-r`, if 4.1 holds: commands with no store.
- `frame-tm`: commands with no `unlock`.
- `cons`, `seq`, `choice`, `loop`, `disj`, `ex`, `conc` as now.

**Theorems.** Soundness and adequacy for this judgment, under the
present hypotheses, with adequacy's statement unchanged. The
mode-indexed judgment may remain as an internal device of the proof or
go, whichever is shorter. It is not the calculus.

### 5.2 Proof obligations, in order

1. Add the constructor. Extend free variables, substitution, renaming,
   the interpretation, closure under futures, stack agreement and the
   mark-insensitivity lemma. **Stop and report if the unit laws fail.**
2. Re-prove `assertion_derivation_sound` with the new rules.
3. Define the mode-free judgment and prove soundness and adequacy.
4. Replace the abbreviation in the four heap axioms, the derived
   `load-p` and `store-p`, and their clients.
5. Remove `owned_safe_pred` and `owned_valid_pred` if nothing but the
   stage 1 files use them, and restate `CommonRules.v` with assertions.
6. Keep `StrongTemporalCounterexample.v`, `release_order_separates` and
   the refuted `⋉`-abbreviation laws, stated for a locally defined
   `(P ∗ Q) ∧ (P ; Q)`.

The buffered-pool calculus does not mention `strong_temporal` and
should need no change. Say so if that turns out wrong.

### 5.3 Worked examples

Each is a derivation in the new judgment, with every entailment
discharged in the assertion proof system as before.

1. Store then fence on a cell. The history crosses the fence by
   `frame-stm` at the unit and `⋉ ⊢ ;`, with no `frame-tm`.
2. Reading one's own buffered write, by `frame-tm`.
3. The container, the retrying container, message passing, named locks
   and the mailbox, with the machine-level theorems
   (`message_passing_all_runs`, `mailbox_all_runs`) unchanged in
   statement.
4. **Ordered release**, new: `ordered_release` as a derivation that uses
   `frame-stm` across `unlock`, with its precondition inhabited.
5. **A use of the order**, new. A derivation in which a later step
   needs `R ⋉ Q` and would fail from `R ∗ Q`, with a checked theorem
   that the weaker assertion does not entail what the step needs. If no
   such program exists in the lock calculus, say so plainly. The
   connective is still right, but the paper should not claim a use it
   does not have.
6. The small-load derivation of the tailed load axiom, if 4.1 holds.

### 5.4 Acceptance

- A clean clone passes `make check`. No axioms, no admitted proofs.
- `A.strong_temporal` does not occur in `Assertions.v`, the calculus,
  the assertion proof system or any example.
- The derivation type used by the soundness and adequacy theorems has
  no mode argument.
- Every row of the dissertation's two law figures has a checked verdict
  with `⋉` read as the common split, as a rule of the proof system, a
  derivation in it, or a refutation.
- `Audit.v` covers every new theorem, and the report lists each theorem
  that was renamed or removed, old name against new.
- The report states the final rule count of the calculus and of the
  assertion proof system.

### 5.5 What to return

A report in `review/` with the three results of section 4 first, each
marked proved or refuted with its theorem, then the stage 2 checklist
above. I will write the paper from that report. `paper/` and `README.md`
stay as they are until the design is settled.
