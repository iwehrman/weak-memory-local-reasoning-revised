# Reviewer handoff: finish the algebra of the common split

Responds to the review request of 2026-12-18 and the standalone
`CommonLaws.v` (SHA-256 `39aa8ea9…bb73c24`), checked against `2daab94`.

## What I verified

- A clean copy of `2daab94` passes `make check` on Rocq 9.3.1: 1,483
  closed reports, exit 0.
- `CommonLaws.v` compiles and passes `rocq check`. All nine assumption
  reports are closed.
- I read every statement against the repository definitions. They say
  what the request claims: `together_assoc`, `together_exchange`,
  `fixed_assoc`, `fixed_exchange`, `fixed_address_frame`,
  `ordered_release`, `ordered_release_inhabited`,
  `original_skip_common_witness`, `release_order_separates`.

All nine are accepted.

## Two findings of mine

Both compile with no assumptions. Please bring them into the development
under whatever names fit.

**1. The premise of the original strong-frame example is already
invalid.**

```coq
Theorem original_stm_premise_invalid :
  ~ valid_specification two_processors original_stm_invariant
      original_stm_pre (skip1 P1) original_stm_post.
Proof.
  apply (skip_needs_post _ _ _ _ _ (fun _ => 0%Z) held7).
  - destruct (original_points_held7_pre (fun _ => 0%Z)) as (r & E & P).
    exists r. split; assumption.
  - intros (r & Er & e & l & Hsp & [Heh _] & HL).
    destruct (lock_elim _ _ _ _ HL) as [Hlh _].
    pose proof (proj1 (spatial_parts _ _ _ Hsp)) as Hh.
    unfold hp in Hh, Hlh. specialize (Hh X). unfold heap_override in Hh.
    rewrite Hlh, Heh in Hh. rewrite Er in Hh. cbn in Hh. discriminate.
Qed.
```

So `original_strong_frame_counterexample` does not show `frame-stm`
taking a valid specification to an invalid one. With your
`original_skip_common_witness` this settles question 3: the paper's
paragraph will be replaced by the repaired counterexample, with
`release_order_separates` as the explanation. I will make that change
once this round is in. You need do nothing in `paper/`.

**2. Fixed addresses is stronger than the frame rule needs.** Address
separation of the frame from the precondition is enough, and the
precondition then needs no spatial conjunct.

```coq
Definition separated R P := forall s (a b : resource active),
  persistent_models active s a R -> persistent_models active s b P ->
  forall x, memory_domain (resource_memory active a) x ->
            memory_domain (resource_memory active b) x -> False.

Theorem separated_frame mode J R P cmd Q :
  invariant_fragment J -> frame_variable_condition cmd R ->
  separated R P ->
  owned_valid active mode J P cmd Q ->
  owned_valid active mode J (A.Temporal R P) cmd (A.strong_temporal R Q).
Proof.
  intros HJ Hvars Hsep Hvalid s big (u & v & T & Ru & Pv) n.
  eapply owned_safe_common_frame with (retained := u) (local := v);
    [exact HJ |apply Hvalid; exact Pv |exact Hvars |exact Ru | |exact T].
  apply (common_temporal_spatial active); [|exact T].
  intros x U V. exact (Hsep s u v Ru Pv x U V).
Qed.
```

This is the content of `common_temporal_spatial`: a common split is a
temporal split of address-disjoint parts. I would describe ⋄ that way.

## The goal of this round

Ian wants the most elegant calculus the results support. The best
outcome on offer is this statement:

> The dissertation's assertion algebra holds once strong temporal
> conjunction is read as a common split, and all three conjunctions have
> a frame rule.

You have associativity and full exchange. This round finds out whether
the rest holds. Stage 2 happens only if stage 1 comes out clean.

## Stage 1: semantic laws, no syntax change

Work with predicates on resources, as `CommonLaws.v` does. Write `⋄` for
`together`.

1. **Every `⋉` row of `review/paper-algebra-audit.md`, with ⋄ in its
   place.** Prove or refute each. The rows not yet covered:
   - the unit laws, `P ⋄ emp ≡ P ≡ emp ⋄ P`;
   - `P ⋄ lock ≡ lock ⋄ P` and its relation to `*` and `;`;
   - `bar ⋄ bar ≡ bar`;
   - barrier distribution, `(P ⋄ Q) ; bar ≡ (P ; bar) ⋄ (Q ; bar)`;
   - `P ⋄ bar ≡ P ; bar`;
   - `lock ; bar ≡ lock ⋄ bar`;
   - every T7 and T8 case that has `⋉` on either side, under both
     readings of the premise. Note that `⋄ ⊆ *` and `⋄ ⊆ ;` hold
     outright, so the uniform premise is no longer vacuous. I expect the
     cases with ⋄ outermost to follow from full exchange and the unit
     laws.
2. **Inclusions and closure.** `P ⋄ Q ⊨ P * Q`, `P ⋄ Q ⊨ P ; Q`,
   monotonicity, and closure of ⋄ under futures given closure of both
   parts. The last should be a restatement of
   `resource_common_future_split`.
3. **A frame theorem whose postcondition is a common split.** The
   terminal case of `owned_safe_common_frame` already uses one pair of
   witnesses for both conjuncts. State it so, for both modes and every
   command, so that the rule chains through `seq` with no condition on
   addresses.
4. **Load and store with ⋄.** The axioms `load`, `store`, `load-any` and
   `store-any` have `e ↦ e' ⋉ P` in their preconditions. Restate each
   with ⋄. Say whether each is valid, and whether the paper's derivations
   (store then fence, reading a buffered write, the container, message
   passing, named locks, the mailbox) go through with the ⋄ forms.
5. **Is overlap mode still needed?** It exists to justify `frame-tm`.
   Decide whether the uses of `frame-tm` in the paper's derivations can
   be recovered from the ⋄ frame rule and the assertion laws. I expect
   the answer is no, because reading one's own buffered write frames at
   the same address. Give a proof of recovery or a specific derivation
   that needs overlap mode.

Where a law fails, prefer the smallest witness and run a bounded search
first, as before.

## Stage 2: only if stage 1 has no refutation that matters

Check in with the stage 1 table before starting this.

- Add ⋄ to the assertion syntax in place of the `strong_temporal`
  abbreviation, with its laws as rules of `assertion_derivation`.
- Add an unrestricted strong frame rule to `owned_derivation` and
  re-prove soundness and adequacy.
- Re-derive the examples.

## What to return

A report in `review/` with one table. Each row has the law as a
statement, the theorem name and file, and "proved" or "refuted". For
each refutation add one sentence describing the countermodel. Then one
paragraph each on items 4 and 5.

Acceptance test for stage 1: every `⋉` law of the audit has a checked
verdict for ⋄, and a clean clone passes `make check` with the new
theorems in `Audit.v`.

## Division of work

I write the paper and the README. Please leave `paper/` and `README.md`
as they are and put anything a reader should know in the report. The
paper waits for your results.
