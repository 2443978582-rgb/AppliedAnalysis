import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter
open scoped Asymptotics Topology Real Nat

theorem stirling_equivalent :
    (fun n : ℕ => (n.factorial : ℝ)) ~[atTop]
      (fun n : ℕ => Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n) := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (Stirling.factorial_isEquivalent_stirling)

end AppliedAnalysis.Laplace
