# rubric: correctness

The prefix is in `_common.md`. This rubric only judges "whether the proof really holds and whether the statement matches the specification".

Check each item below in order; any failure means BLOCK.

## C1 Definition consistency

- Does `laplaceTrunc` correspond verbatim to `roadmap/LaplaceMethod/README.md` §2:
  - integrand `Real.exp (-(s * t)) * f t` (the order of factors must not be swapped and then claimed "equivalent")
  - lower bound `(0 : ℝ)`, interval notation `∫ t in (0 : ℝ)..R`
  - parameter order `(f : ℝ → ℝ) (s R : ℝ)`
- If the definition is rewritten, an equivalence lemma must be provided; acceptable only when the roadmap allows it.

## C2 Faithfulness of statements

- Are parameters, hypotheses, and conclusions exactly the same as in `Suggested.lean` (including names)?
- Check for **secretly strengthened hypotheses** (e.g. adding `s ≥ 0` to `laplaceTrunc_nonneg`, which does not need it).
- Check for **secretly weakened conclusions**:
  - `~[atTop]` downgraded to `=O[atTop]` or "there exists a subsequence"
  - `Tendsto` downgraded to "partial sums are bounded"
  - writing `= (1 - e^{-sR})/s` as `≤`
- An asymptotic equivalence must be two-sided divisible (`f/g → 1`); a one-sided inequality is not enough.

## C3 Proof completeness

- Does the repository still contain `sorry` / `admit` / `native_decide` anywhere?
- Does `#print axioms` contain only `propext`, `Classical.choice`, `Quot.sound`?
- Are `axiom` / `constant` / `opaque` / `unsafe` newly introduced?

## C4 Circular reasoning and hidden premises

- Does the theorem being proved depend in reverse on a later, stronger theorem (e.g. A10 directly citing a "full Stirling formula" other than A9)?
- Is the conclusion introduced as a `have` hypothesis (e.g. A5 directly assuming the remainder `O(λ⁻²)` without proving it)?
- Does it cite a "known result" outside the roadmap that is also unproved in the repository?

## C5 Boundary cases

- Are `R = 0` and `R < 0` (sign of a reversed interval integral) handled correctly in both statement and proof?
- Which conclusions still hold when `s ≤ 0`, and which must be excluded (e.g. `norm_laplaceTrunc_le` requires `0 < s`)?
- Does `integral_pow_mul_exp` degenerate to `1/s` when `n = 0`?
- Is `f''(s) > 0` in A6 used to give a positive quadratic lower bound, rather than being mere decoration?

## C6 Duplication with Mathlib

- For every public declaration, first use `exact?` / `grep` to check whether Mathlib already has a synonymous theorem.
- Check in particular: `integral_exp_neg_mul`, `stirling_equivalent`, `integral_exp_neg_mul_sq`.
- If Mathlib already has it: BLOCK, require changing to a citation or downgrading to a corollary with an explanation.

## C7 Naming and scope

- Are all public declarations inside the `AppliedAnalysis.Laplace` namespace?
- Are helper lemmas `private`; do `private` names leak into the public API?
