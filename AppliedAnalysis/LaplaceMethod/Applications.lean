import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter Asymptotics
open scoped Asymptotics Topology Real Nat

theorem stirling_equivalent :
    (fun n : ℕ => (n.factorial : ℝ)) ~[atTop]
      (fun n : ℕ => Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n) := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (Stirling.factorial_isEquivalent_stirling)

theorem log_factorial_asymptotic :
    (fun n : ℕ => Real.log (n.factorial : ℝ) - (n * Real.log n - n))
      =O[atTop] (fun n : ℕ => Real.log n) := by
  let S : ℕ → ℝ := fun n =>
    Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n
  have hS_ne : ∀ᶠ n : ℕ in atTop, S n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [S]
    positivity
  have hratio : Tendsto (fun n : ℕ => (n.factorial : ℝ) / S n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hS_ne).mp (by
      simpa [S] using stirling_equivalent)
  have hlog_ratio :
      Tendsto (fun n : ℕ => Real.log ((n.factorial : ℝ) / S n)) atTop (𝓝 (Real.log 1)) :=
    hratio.log one_ne_zero
  have hlog : Tendsto (fun n : ℕ => Real.log (n.factorial : ℝ) - Real.log (S n))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ => Real.log ((n.factorial : ℝ) / S n)) =ᶠ[atTop]
        (fun n : ℕ => Real.log (n.factorial : ℝ) - Real.log (S n)) := by
      filter_upwards [hS_ne, eventually_gt_atTop 0] with n hSn hn
      rw [Real.log_div (by positivity) hSn]
    simpa using hlog_ratio.congr' heq
  have hnorm_log : Tendsto (fun n : ℕ => ‖Real.log (n : ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1log : (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) :=
    ((isLittleO_one_left_iff ℝ).mpr hnorm_log).isBigO
  have hcorrection :
      (fun n : ℕ => Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2)
        =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
    have hlog_half :
        (fun n : ℕ => Real.log (n : ℝ) / 2) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
      simpa [div_eq_mul_inv, mul_comm] using
        (isBigO_const_mul_self (1 / 2 : ℝ) (fun n : ℕ => Real.log (n : ℝ)) atTop)
    have hconst : (fun _ : ℕ => Real.log (2 * Real.pi) / 2)
        =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
      simpa using h1log.const_mul_left (Real.log (2 * Real.pi) / 2)
    exact hlog_half.add hconst
  have hmain := ((hlog.isBigO_one ℝ).trans h1log).add hcorrection
  refine hmain.congr' ?_ (by rfl)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  dsimp [S]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div hn0 (Real.exp_ne_zero 1), Real.log_exp]
  ring

end AppliedAnalysis.Laplace
