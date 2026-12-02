import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter
open scoped Asymptotics Topology

/-! ## A8 高斯积分渐近 -/

/-- 高斯积分渐近：`∫₀^∞ e^{-λ t²} ~ √(π/λ) / 2`。
由 Mathlib 的半轴高斯积分精确公式 `integral_gaussian_Ioi` 直接得到。 -/
theorem integral_exp_neg_mul_sq :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t ^ 2)))
      ~[atTop] (fun lam : ℝ => Real.sqrt (Real.pi / lam) / 2) := by
  have h : (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t ^ 2)))
      = fun lam : ℝ => Real.sqrt (Real.pi / lam) / 2 := by
    funext lam
    simpa using integral_gaussian_Ioi lam
  rw [h]

end AppliedAnalysis.Laplace
