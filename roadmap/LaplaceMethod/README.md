# Laplace Methods and Asymptotic Expansions

- Status: v4 (A1–A10, B1–B5 implemented)
- Maintainer: human-only file. AI is read-only and must not modify anything in this directory
- Corresponding code directory: `AppliedAnalysis/LaplaceMethod/`

---

## 1. Scope

Formalize the central asymptotic tools of applied mathematics: **leading-order asymptotics of Laplace-type integrals** and their classical corollaries.

- Definition of the truncated Laplace transform, linearity, positivity, and uniform bounds
- Elementary integrals `∫₀^R e^{-st} dt`, `∫₀^∞ tⁿ e^{-st} dt = n!/s^{n+1}`
- Watson's lemma, first-order form (endpoint singularity dominates)
- Leading-order asymptotics of the Laplace method: interior maximum and boundary maximum
- Gaussian integral asymptotics `∫₀^∞ e^{-λ t²} ~ √(π/λ) / 2`
- Stirling's formula and its logarithmic form (as corollaries)
- Convergence of the Laplace transform, continuity in the parameter, Watson second order, relative error order at the boundary point

**Out of scope** (do not do these incidentally):

- Stationary phase, Airy-type uniform asymptotics
- Multi-parameter / multi-dimensional Laplace method (`ℝⁿ`, Hessian case)
- Saddle-point method in the complex plane, steepest-descent paths
- Numerical algorithms and plots

---

## 2. Notation and conventions

```
laplaceTrunc f s R = ∫₀^R e^{-s t} · f t dt        (truncated, always a proper integral)
```

Conventions:

| Item | Convention |
|----|------|
| Truncated integral | always `∫ t in (0 : ℝ)..R, Real.exp (-(s * t)) * f t`, never a Lebesgue integral over the whole space |
| Improper integral | may appear only as `Tendsto (fun R => laplaceTrunc f s R) atTop (𝓝 L)` |
| Asymptotic equivalence | use `~[atTop]` (`Asymptotics.IsEquivalent`), never fake it with `IsBigO` |
| Namespace | `AppliedAnalysis.Laplace` |
| Theorem naming | `laplaceTrunc_*` / `integral_*` / `watson_*` / `laplace_leading_*` |

Hard requirement: every `~[atTop]` conclusion must be obtained by **explicit two-sided squeezing**; do not directly cite an unproved asymptotic expansion.

---

## 3. Available Mathlib foundations

| Capability | Location |
|------|------|
| Interval integrals and FTC | `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`, `MeasureTheory.Integral.IntervalIntegral.*` |
| Monotonicity, derivative, positivity of `Real.exp` | `Real.exp_pos`, `Real.exp_le_exp`, `Real.hasDerivAt_exp`, `Real.exp_neg` |
| Gaussian integral | `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral` |
| Factorial and Gamma | `Nat.factorial`, `Real.Gamma`, `Real.Gamma_nat_eq_factorial` |
| Asymptotic notation | `Asymptotics.IsEquivalent`, `IsBigO`, `=O[atTop]`, `~[atTop]` |
| Logarithms and powers | `Real.log_le_sub_one_of_pos`, `Real.log_pow`, `rpow` family |

If a target theorem already exists in Mathlib (e.g. Stirling's formula): **do not reprove it**; instead cite it and downgrade the item to a corollary in the PR.

---

## 4. Delivery checklist

| # | Target | File | Main declarations | Difficulty |
|---|------|------|----------|------|
| A1 | Definition and basic values | `LaplaceMethod/Defs.lean` | `laplaceTrunc` `laplaceTrunc_zero` `laplaceTrunc_one` | L1 |
| A2 | Linearity and monotonicity | `LaplaceMethod/Basic.lean` | `laplaceTrunc_add` `laplaceTrunc_nonneg` `laplaceTrunc_mono` | L1 |
| A3 | Uniform bound | `LaplaceMethod/Bound.lean` | `norm_laplaceTrunc_le` | L2 |
| A4 | Elementary integrals | `LaplaceMethod/Watson.lean` | `integral_exp_neg_mul` `integral_pow_mul_exp` | L2 |
| A5 | Watson's lemma (first order) | `LaplaceMethod/Watson.lean` | `watson_first_order` | L3 |
| A6 | Interior maximum, leading term | `LaplaceMethod/Method.lean` | `laplace_leading_interior` | L3 |
| A7 | Boundary maximum, leading term | `LaplaceMethod/Method.lean` | `laplace_leading_boundary` | L3 |
| A8 | Gaussian integral asymptotics | `LaplaceMethod/Method.lean` | `integral_exp_neg_mul_sq` | L2 |
| A9 | Stirling's formula | `LaplaceMethod/Applications.lean` | `stirling_equivalent` | L3 |
| A10 | Asymptotics of the log factorial | `LaplaceMethod/Applications.lean` | `log_factorial_asymptotic` | L2 |
| B1 | Convergence of the improper Laplace transform | `LaplaceMethod/Transform.lean` | `laplaceTrunc_tendsto_integral` | L2 |
| B2 | Continuity in the parameter | `LaplaceMethod/Transform.lean` | `laplaceTrunc_continuousOn` | L2 |
| B3 | Watson's lemma (second order) | `LaplaceMethod/Watson.lean` | `watson_second_order` | L3 |
| B4 | Relative error at the boundary point | `LaplaceMethod/Remainder.lean` | `laplace_leading_boundary_remainder` | L4 |
| B5 | Second-term asymptotics at the boundary point | `LaplaceMethod/Remainder.lean` | `laplace_leading_boundary_second_order` | L5 |

> Authoritative signatures are in `Suggested.lean`; if the two disagree, `Suggested.lean` wins, and open a PR to fix this file.

---

## 5. Per-item acceptance details

### A1 Definition and basic values
- `laplaceTrunc f s 0 = 0` goes through `∫_0^0 = 0`.
- `laplaceTrunc_one`: for `f ≡ 1` it degenerates to `∫₀^R e^{-st} dt`; do not cite A4 early (keep the dependency order).

### A2 Linearity and monotonicity
- `laplaceTrunc_add` must explicitly take the two `IntervalIntegrable` hypotheses (premises of the interval-integral addition lemma).
- `laplaceTrunc_nonneg`: with `0 ≤ f` and `0 ≤ s` the integrand is pointwise nonnegative; use `intervalIntegral.integral_nonneg`.
- `laplaceTrunc_mono`: monotone when `f ≤ g` pointwise and both are integrable; do not first prove a version for `f - g` and then detour (a pointless extra rewrite).

### A3 Uniform bound
- Shape of the conclusion: `‖laplaceTrunc f s R‖ ≤ M * (1 - Real.exp (-(s * R))) / s`, with `s > 0` and `‖f‖ ≤ M`.
- Must use `norm_integral_le_of_norm_le_const` or a lemma from the same family, and separately provide an upper bound for `∫₀^R e^{-st}`.

### A4 Elementary integrals
- `integral_exp_neg_mul`: for `s ≠ 0`, `∫₀^R e^{-st} dt = (1 - e^{-sR})/s`.
- `integral_pow_mul_exp`: `Tendsto (fun R => ∫ t in 0..R, t^n * e^{-st}) atTop (𝓝 (n! / s^{n+1}))`, `s > 0`. Induction plus integration by parts; the `n → n+1` recursion must be written out explicitly.

### A5 Watson's lemma (first order)
- Premises: `a ≠ 0`; `g` measurable on `Set.Ioi 0`; locally
  `(fun t => g t - a) =O[𝓝[>] 0] (fun t => t)`.
- Global control: there exists `K` such that `‖g t - a‖ ≤ K * t` for all `t ≥ 0`.
- Conclusion: `(fun λ => ∫ t in Set.Ioi 0, e^{-(λt)} * g t) ~[atTop] (fun λ => a / λ)`.
- The global error bound must yield an `O(λ⁻²)` remainder, which is then compared with the main term `a / λ`.

### A6 Interior maximum
- Premises: `ContDiff ℝ 2 f`; `s` is the unique strict global minimum on `[s-1,s+1]`.
- Also `deriv f s = 0`, `0 < iteratedDeriv 2 f s`, `0 < g s`, and `g` continuous on the integration interval.
- Conclusion: `∫_{s-1}^{s+1} g·e^{-λf} ~ g s · e^{-λ f s} · √(2π / (λ f''(s)))`.
- The proof must separate a quadratic neighbourhood from a tail with a positive exponential gap; do not cite an unformalized Laplace-method result.

### A7 Boundary maximum
- Premises: `ContDiff ℝ 1 f`; `s` is the unique strict minimum on `[s,s+1]`.
- Also `0 < deriv f s`, `0 < g s`, and `g` continuous on the integration interval.
- Conclusion: `∫_s^{s+1} g·e^{-λf} ~ g s · e^{-λ f s} / (λ · deriv f s)`.

### A8 Gaussian integral asymptotics
- Conclusion: `(fun λ => ∫ t in Set.Ioi 0, e^{-(λt²)}) ~[atTop]
  (fun λ => √(π/λ) / 2)`.
- Use the exact formula from `integral_gaussian_Ioi`; note that the half-axis integral must carry the factor `1/2`.
- The substitution and the limiting process must be checkable step by step.

### A9 Stirling's formula
- **Check Mathlib first**: if an equivalent form of `Nat.factorial ~ √(2πn)(n/e)ⁿ` already exists, turn this item into a corollary citation and explain in the PR.
- Otherwise: `(fun n : ℕ => (n.factorial : ℝ)) ~[atTop] (fun n => Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n)`.

### A10 Asymptotics of the log factorial
- Conclusion: `(fun n => Real.log n.factorial - (n * Real.log n - n)) =O[atTop] (fun n => Real.log n)`.
- Must be derived from A9; do not prove it independently (keep the dependency chain one-directional).

### B1 Convergence of the improper Laplace transform
- Premises: `‖f t‖ ≤ M` (for all t), `s > 0`.
- Conclusion: `Tendsto (fun R => laplaceTrunc f s R) atTop (𝓝 (∫ t in Ioi 0, e^{-st} f t))`.
- Use `intervalIntegral_tendsto_integral_Ioi`; the integrand is integrable by domination with `M·e^{-st}`.

### B2 Continuity in the parameter
- For continuous `f` and fixed `R`, `s ↦ laplaceTrunc f s R` is continuous on `univ`.
- Use dominated convergence on a compact interval in `s`; do not cite B1.

### B3 Watson's lemma (second order)
- Premises: `a ≠ 0`; `g` measurable on `Ioi 0`; `g t - (a + b t) = O[𝓝[>] 0] (t²)`; global `‖g t - (a + b t)‖ ≤ K t²`.
- Conclusion: `(fun λ => ∫_{Ioi 0} e^{-λt} g t) ~[atTop] (fun λ => a/λ + b/λ²)`.
- The global O(t²) bound gives an O(λ⁻³) remainder, which is then compared with the main term `a/λ`; `a ≠ 0` guarantees both sides are nonzero.

### B4 Relative error at the boundary point
- Premises: `ContDiff ℝ 2 f`, `s` the unique strict minimum on `(s, s+1]`, `0 < deriv f s`, `0 < g s`, `ContDiff ℝ 1 g`.
- Conclusion: `(∫ g e^{-λf}) / (g s e^{-λ f s} / (λ·deriv f s)) - 1 = O[atTop] (1/λ)`.
- Substitute `u = λ(t-s)`; the Lipschitz property of `g` and the second-order term of `f` each contribute `O(1/λ)`.
### B5 Second-term asymptotics at the boundary point
- Premises: `ContDiff ℝ 3 f`, `s` the unique strict minimum on `(s, s+1]`, `0 < deriv f s`, `0 < g s`, `ContDiff ℝ 2 g`.
- Conclusion: `(∫ g e^{-λf}) / (e^{-λ f s} · (A/λ + B/λ²)) - 1 = O[atTop] (1/λ²)`, where `A = g s / deriv f s` and `B = (deriv g s * deriv f s - g s * iteratedDeriv 2 f s) / (deriv f s) ^ 3`.
- Iterate once more on top of the B4 integration by parts: `λ ∫ q' e^{-λf} = (q'/f')|_s e^{-λ f s} - (q'/f')|_{s+δ} e^{-λ f (s+δ)} + ∫ (q'/f')' e^{-λf}`, `q := g / deriv f`; the tail and the remaining integral each contribute `O(1/λ²)`.
- Reuse the existing `sq_mul_exp_neg_le`, `integral_exp_neg_mul_sub_le`, `boundary_ibp` in `Remainder.lean`; do not rewrite them.

---

## 6. Hard acceptance criteria for every PR

- [ ] implements only one item of the checklist (or an inseparable group within the same file)
- [ ] no `sorry` / `admit` / `native_decide` / `set_option` / `maxHeartbeats`
- [ ] `#print axioms` contains only `propext` `Classical.choice` `Quot.sound`
- [ ] Mathlib and `.lake/` are unmodified
- [ ] the import in the root file `AppliedAnalysis.lean` is updated and `lake build` passes
- [ ] added ≤ 2000 lines, single file ≤ 1000 lines
- [ ] declaration names match `Suggested.lean` exactly

---

## 7. References

- Bender & Orszag, *Advanced Mathematical Methods for Scientists and Engineers*, Ch. 6 (Laplace method)
- de Bruijn, *Asymptotic Methods in Analysis*, Ch. 4 (Watson's lemma)
- Bleistein & Handelsman, *Asymptotic Expansions of Integrals*, Ch. 4
- DLMF §2.3 (definition and basic properties of asymptotic integrals)
