/-
  This file holds the target signatures (spec) of the roadmap. It is **not part of the lake build target**
  and does not participate in CI.

  Rules:
  - declaration names must match the table in `roadmap/LaplaceMethod/README.md`;
  - `sorry` is intentional: this file only fixes the interface, it provides no proofs;
  - during implementation, move the corresponding declarations into `AppliedAnalysis/LaplaceMethod/*.lean`,
    and never let this directory enter the build.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open MeasureTheory
open scoped Asymptotics Topology
namespace AppliedAnalysis.Laplace

/-! ## A1 Definition and basic values -/

/-- Truncated Laplace transform: `∫₀ᴿ e^{-s t} f t dt`. -/
noncomputable def laplaceTrunc (f : ℝ → ℝ) (s R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..R, Real.exp (-(s * t)) * f t

theorem laplaceTrunc_zero (f : ℝ → ℝ) (s : ℝ) : laplaceTrunc f s 0 = 0 := by sorry

theorem laplaceTrunc_one (s R : ℝ) :
    laplaceTrunc (fun _ => 1) s R = ∫ t in (0 : ℝ)..R, Real.exp (-(s * t)) := by sorry

/-! ## A2 Linearity and monotonicity -/

theorem laplaceTrunc_add {f g : ℝ → ℝ} {s R : ℝ}
    (hf : IntervalIntegrable (fun t => Real.exp (-(s * t)) * f t) volume 0 R)
    (hg : IntervalIntegrable (fun t => Real.exp (-(s * t)) * g t) volume 0 R) :
    laplaceTrunc (f + g) s R = laplaceTrunc f s R + laplaceTrunc g s R := by sorry

theorem laplaceTrunc_nonneg {f : ℝ → ℝ} {s R : ℝ}
    (hf : ∀ t, 0 ≤ f t) (hR : 0 ≤ R) : 0 ≤ laplaceTrunc f s R := by sorry

theorem laplaceTrunc_mono {f g : ℝ → ℝ} {s R : ℝ}
    (hfg : ∀ t, f t ≤ g t) (hR : 0 ≤ R)
    (hf : IntervalIntegrable (fun t => Real.exp (-(s * t)) * f t) volume 0 R)
    (hg : IntervalIntegrable (fun t => Real.exp (-(s * t)) * g t) volume 0 R) :
    laplaceTrunc f s R ≤ laplaceTrunc g s R := by sorry

/-! ## A3 Uniform bound -/

theorem norm_laplaceTrunc_le {f : ℝ → ℝ} {s R M : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hs : 0 < s) (hR : 0 ≤ R) :
    ‖laplaceTrunc f s R‖ ≤ M * (1 - Real.exp (-(s * R))) / s := by sorry

/-! ## A4 Elementary integrals -/

theorem integral_exp_neg_mul {s R : ℝ} (hs : s ≠ 0) :
    ∫ t in (0 : ℝ)..R, Real.exp (-(s * t)) = (1 - Real.exp (-(s * R))) / s := by sorry

theorem integral_pow_mul_exp (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, t ^ n * Real.exp (-(s * t))) atTop
      (𝓝 ((n.factorial : ℝ) / s ^ (n + 1))) := by sorry

/-! ## A5 Watson's lemma (first order) -/

theorem watson_first_order {g : ℝ → ℝ} {a K : ℝ}
    (ha : a ≠ 0)
    (hgmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : (fun t : ℝ => g t - a) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t))
    (hglobal : ∀ t : ℝ, 0 ≤ t → ‖g t - a‖ ≤ K * t) :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
      ~[atTop] (fun lam : ℝ => a / lam) := by sorry

/-! ## A6 / A7 Leading-order Laplace method -/

theorem laplace_leading_interior {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hmin : ∀ t ∈ Set.Icc (s - 1) (s + 1), t ≠ s → f s < f t)
    (hderiv : deriv f s = 0) (hf'' : 0 < iteratedDeriv 2 f s)
    (hg : 0 < g s) (hgcont : ContinuousOn g (Set.Icc (s - 1) (s + 1))) :
    (fun lam : ℝ => ∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * f t)))
      ~[atTop] (fun lam : ℝ =>
        g s * Real.exp (-(lam * f s)) *
          Real.sqrt (2 * Real.pi / (lam * iteratedDeriv 2 f s))) := by sorry

theorem laplace_leading_boundary {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hmin : ∀ t ∈ Set.Ioc s (s + 1), f s < f t)
    (hf' : 0 < deriv f s)
    (hg : 0 < g s) (hgcont : ContinuousOn g (Set.Icc s (s + 1))) :
    (fun lam : ℝ => ∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
      ~[atTop] (fun lam : ℝ => g s * Real.exp (-(lam * f s)) / (lam * deriv f s)) := by
  sorry

/-! ## A8 Gaussian integral asymptotics -/

theorem integral_exp_neg_mul_sq :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t ^ 2)))
      ~[atTop] (fun lam : ℝ => Real.sqrt (Real.pi / lam) / 2) := by sorry

/-! ## A9 / A10 Applications -/

theorem stirling_equivalent :
    (fun n : ℕ => (n.factorial : ℝ)) ~[atTop]
      (fun n : ℕ => Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n) := by sorry

theorem log_factorial_asymptotic :
    (fun n : ℕ => Real.log (n.factorial : ℝ) - (n * Real.log n - n))
      =O[atTop] (fun n : ℕ => Real.log n) := by sorry

/-! ## Group B: extensions -/

theorem laplaceTrunc_tendsto_integral {f : ℝ → ℝ} {s M : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hs : 0 < s) :
    Tendsto (fun R : ℝ => laplaceTrunc f s R) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * f t)) := by sorry

theorem laplaceTrunc_continuousOn {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    ContinuousOn (fun s : ℝ => laplaceTrunc f s R) Set.univ := by sorry

theorem watson_second_order {g : ℝ → ℝ} {a b K : ℝ}
    (ha : a ≠ 0)
    (hgmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hlocal : (fun t : ℝ => g t - (a + b * t)) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ 2))
    (hglobal : ∀ t : ℝ, 0 ≤ t → ‖g t - (a + b * t)‖ ≤ K * t ^ 2) :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
      ~[atTop] (fun lam : ℝ => a / lam + b / lam ^ 2) := by sorry

theorem laplace_leading_boundary_remainder {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hmin : ∀ t ∈ Set.Ioc s (s + 1), f s < f t)
    (hf' : 0 < deriv f s)
    (hg : 0 < g s) (hg' : ContDiff ℝ 1 g) :
    (fun lam : ℝ =>
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        / (g s * Real.exp (-(lam * f s)) / (lam * deriv f s)) - 1)
      =O[atTop] (fun lam : ℝ => 1 / lam) := by sorry
/-! ## B5: second-term asymptotics of the boundary-point Laplace integral -/

theorem laplace_leading_boundary_second_order {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hmin : ∀ t ∈ Set.Ioc s (s + 1), f s < f t)
    (hf' : 0 < deriv f s)
    (hg : 0 < g s) (hg' : ContDiff ℝ 2 g) :
    (fun lam : ℝ =>
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        / (Real.exp (-(lam * f s)) *
            (g s / deriv f s / lam +
              (deriv g s * deriv f s - g s * iteratedDeriv 2 f s)
                / (deriv f s) ^ 3 / lam ^ 2))
        - 1)
    =O[atTop] (fun lam : ℝ => 1 / lam ^ 2) := by sorry

end AppliedAnalysis.Laplace
