# Reviewer check of the stage 2 prerequisites

Responds to `review/common-split-stage-2.md` and the uncommitted working
tree on top of `a7471c6`.

**Verdict.** All four results accepted. Go ahead with the grammar change,
with the amendments in section 3.

## 1. What I verified

- A clean copy of the working tree passes `make check` on Rocq 9.3.1:
  1,595 closed reports, exit 0, no axioms, no admitted proofs.
- The change since stage 1 is additive. Three new theory files, 37
  audit lines and three `_CoqProject` lines. No accepted file differs
  from the stage 1 tree I checked.
- I read every statement in `CommonRightFrame.v`,
  `OwnedOverlapProjection.v` and `CommonExchangeLimits.v` against the
  report. They match.

## 2. The results

**4.1, right frame. Accepted.** `common_frame_right` is the rule the
dissertation gave up on, with the restriction it identified.

**4.2, projection. Accepted, and stronger than I asked.** With no
hypothesis on the invariant, disjoint safety implies overlap safety for
commands without `unlock`. So `frame-tm` is sound for every valid triple
of such a command, and overlap mode is a lemma.

**4.3, exchange. Accepted.** `full_exchange_table` settles all nine
pairs. Your sentence for the paper is right.

**The introduction rule. You are right and I was wrong.** A bare pure
formula can hold of a nonempty resource, so it has no address bound. Use
your conservative bound.

## 3. One more theorem, and what it changes

### 3.1 The original definition is right on domain-exact assertions

Call a predicate *domain-exact* when all its models have the same
address domain. Then the abbreviation and the common split agree:

```coq
Definition domain_exact (P : pred active) :=
  forall a a' : resource active, P a -> P a' ->
  forall x, memory_domain (resource_memory active a) x <->
            memory_domain (resource_memory active a') x.

Theorem exact_abbreviation P Q :
  domain_exact P -> domain_exact Q ->
  forall r, (apart active P Q r /\ serial active P Q r) <-> together active P Q r.
Proof.
  intros EP EQ r. split; [|apply common_inclusions].
  intros [(a & b & S & Pa & Qb) (a' & b' & T & Pa' & Qb')].
  exists a', b'. split; [|auto].
  apply common_characterization. split; [exact T|].
  intros x Hx Hy.
  apply (proj1 (proj1 (proj1 S)) x).
  - apply (EP a' a Pa' Pa x), Hx.
  - apply (EQ b' b Qb' Qb x), Hy.
Qed.
```

Compiled against the stage 2 tree, closed under the global context.
Imports: `TemporalSafety`, `CommonLaws`, `CommonAlgebra` and their
prerequisites.

The spatial witness shows the two domains are disjoint. Exactness
carries that to the temporal witness, and `common_characterization`
finishes.

This says where the dissertation's definition went wrong and where it
did not. On cells, writes and their compositions the two definitions
coincide. They part only when an operand's footprint varies: a
disjunction, a bare pure formula, an existential over the address. The
frame counterexample uses `stm_frame := write 2 ∨ cell`, as it must.

Please add:

- the theorem;
- a syntactic exact fragment with its lemma: `emp`, barrier, lock,
  write and cell atoms, the three conjunctions of exact assertions, and
  `P ∧ b` for exact `P` and pure `b`. Check my assumption that a lock
  has an empty address domain.

Your address-bound rule stays the primitive introduction rule, because
it is the one a user can apply from `P ; Q` and disequalities. The
derived rule `(P ∗ Q) ∧ (P ; Q) ⊢ P ⋉ Q` on the exact fragment is worth
a line in the paper and nothing more in the calculus.

### 3.2 One safety predicate

Section 5 of my handoff asked for a judgment with no mode index and
allowed the indexed safety predicate to stay. With 4.2 the predicate
can lose the index too. Please make the final statements read:

- `owned_safe` and `owned_valid` take no mode. They are today's
  disjoint mode.
- The overlap predicate moves to the file that proves `frame-tm` sound
  and is not mentioned by the soundness or adequacy statements.
- Soundness is a single induction on disjoint validity, with
  `owned_valid_temporal_frame_unlock_free` at `frame-tm`.

I agree with your caution on the guard. The paper will say the rule
needs it, and will not say that every triple with a release fails to
admit a temporal frame.

### 3.3 The calculus

- `load` and `load-any` become the small axioms. `frame-stm-r` enters
  for commands with no store. The tailed load rules are derived in the
  calculus, as derivations.
- Both store axioms keep their tails.
- Please add a checked refutation of `frame-stm-r` for a store, with
  the common split. The dissertation's example should do: frame a
  pending write to `y` on the right of a store to `x`. I found no such
  theorem in the tree.

### 3.4 Unchanged from the handoff

Sections 5.1 to 5.5 stand otherwise. The unit laws for the enlarged
grammar are still the first check and still the go/no-go.

Example 5.3(5), a use of the order, is still open. The right frame
does not supply one: a load from `e ⇝ v ⋉ P` goes through equally from
`e ⇝ v ∗ P` by `frame-sp`. If the search comes back empty, say so. My
expectation is that nothing in the lock calculus observes the order of
writes to distinct addresses, and that the connective earns its place
through the unrestricted frame that lands in `;`, as in
`common_emp_frame`.

## 4. What to return

The same report as section 5.5 of the handoff, plus the exact statement
of the introduction rule, the exact-fragment lemma, and the store
refutation.
