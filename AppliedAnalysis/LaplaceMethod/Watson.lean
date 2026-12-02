import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.Field

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter
open scoped Asymptotics Topology

/-- Watson 引理（一阶）：若 `g → a`（`a ≠ 0`）且偏差被 `K * t` 全局控制，
则 `∫₀^∞ e^{-λt} g(t) dt ~ a / λ`。 -/
theorem watson_first_order {g : ℝ → ℝ} {a K : ℝ}
    (ha : a ≠ 0)
    (hgmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : (fun t : ℝ => g t - a) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t))
    (hglobal : ∀ t : ℝ, 0 ≤ t → ‖g t - a‖ ≤ K * t) :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
      ~[atTop] (fun lam : ℝ => a / lam) := by
  classical
  -- 规格同时给出局部 Landau 形式 `hg` 与更强的全局线性界 `hglobal`；
  -- 证明只用后者，显式引用 `hg` 以保持签名完整。
  have _ : (fun t : ℝ => g t - a) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) := hg
  -- 取非负常数，便于后续用 `IsBigO.of_bound`
  set K' : ℝ := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right K 0
  have hKK' : K ≤ K' := le_max_left K 0
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖g t - a‖ ≤ K' * t := by
    intro t ht
    exact (hglobal t ht).trans (mul_le_mul_of_nonneg_right hKK' ht)
  have hga : AEStronglyMeasurable (fun t : ℝ => g t - a)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hgmeas.sub aestronglyMeasurable_const
  -- 余项
  set R : ℝ → ℝ :=
    fun lam => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - a) with hR
  -- 基本积分 `∫₀^∞ e^{-λt} = 1/λ`
  have hbase : ∀ lam : ℝ, 0 < lam →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
    intro lam hlam
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lam) zero_lt_one hlam
    rw [Real.Gamma_one, mul_one, Real.rpow_one] at h
    simpa using h
  -- 一阶矩 `∫₀^∞ t e^{-λt} = 1/λ²`
  have htexp : ∀ lam : ℝ, 0 < lam →
      ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * t)) = 1 / lam ^ 2 := by
    intro lam hlam
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := lam) two_pos hlam
    have hg2 : Real.Gamma 2 = 1 := by simp
    rw [hg2, mul_one] at h
    have hexp1 : ((2 : ℝ) - 1) = 1 := by norm_num
    have htwo : ((1 : ℝ) / lam) ^ (2 : ℝ) = 1 / lam ^ 2 := by
      rw [Real.rpow_two, div_pow, one_pow]
    rw [hexp1, htwo] at h
    simpa using h
  -- 支配函数可积
  have hdom : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => t * Real.exp (-(lam * t))) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := lam)
      (by norm_num : (-1 : ℝ) < 1) one_pos hlam
    simpa only [Real.rpow_one, neg_mul] using h
  have hExpInt : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t))) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := lam)
      (by norm_num : (-1 : ℝ) < 0) one_pos hlam
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, Real.rpow_zero, one_mul, neg_mul]
  -- 余项可积，且由一阶矩控制
  have hIntR : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * (g t - a)) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have hdom' : IntegrableOn (fun t : ℝ => K' * (t * Real.exp (-(lam * t))))
        (Set.Ioi (0 : ℝ)) := (hdom lam hlam).const_mul K'
    have hmeasR : AEStronglyMeasurable
        (fun t : ℝ => Real.exp (-(lam * t)) * (g t - a))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((Real.continuous_exp.comp
        (by fun_prop : Continuous fun t : ℝ => -(lam * t))).aestronglyMeasurable).mul hga
    refine hdom'.mono' hmeasR ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hexp : 0 ≤ Real.exp (-(lam * t)) := (Real.exp_pos _).le
    have hle : ‖Real.exp (-(lam * t)) * (g t - a)‖
        ≤ K' * (t * Real.exp (-(lam * t))) := by
      rw [norm_mul, Real.norm_of_nonneg hexp]
      calc Real.exp (-(lam * t)) * ‖g t - a‖
          ≤ Real.exp (-(lam * t)) * (K' * t) :=
            mul_le_mul_of_nonneg_left (hbound t ht0) hexp
        _ = K' * (t * Real.exp (-(lam * t))) := by ring
    exact hle
  have hIntA : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * a) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    exact (hExpInt lam hlam).mul_const a
  have hIntG : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * g t) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have h := (hIntA lam hlam).add (hIntR lam hlam)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp only [Pi.add_apply]
    ring
  have hAval : ∀ lam : ℝ, 0 < lam →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * a = a / lam := by
    intro lam hlam
    rw [integral_mul_const, hbase lam hlam]
    ring
  -- 余项的一阶矩界
  have hRbound : ∀ lam : ℝ, 0 < lam → ‖R lam‖ ≤ K' / lam ^ 2 := by
    intro lam hlam
    have hIntnorm : IntegrableOn
        (fun t : ℝ => ‖Real.exp (-(lam * t)) * (g t - a)‖) (Set.Ioi (0 : ℝ)) :=
      (hIntR lam hlam).norm
    have hdom' : IntegrableOn (fun t : ℝ => K' * (t * Real.exp (-(lam * t))))
        (Set.Ioi (0 : ℝ)) := (hdom lam hlam).const_mul K'
    have hmono : ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t)) * (g t - a)‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), K' * (t * Real.exp (-(lam * t))) := by
      refine integral_mono_ae hIntnorm hdom' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      have hexp : 0 ≤ Real.exp (-(lam * t)) := (Real.exp_pos _).le
      rw [norm_mul, Real.norm_of_nonneg hexp]
      calc Real.exp (-(lam * t)) * ‖g t - a‖
          ≤ Real.exp (-(lam * t)) * (K' * t) :=
            mul_le_mul_of_nonneg_left (hbound t ht0) hexp
        _ = K' * (t * Real.exp (-(lam * t))) := by ring
    calc ‖R lam‖
        = ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - a)‖ := rfl
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t)) * (g t - a)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), K' * (t * Real.exp (-(lam * t))) := hmono
      _ = K' * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * t)) := by
          rw [integral_const_mul]
      _ = K' * (1 / lam ^ 2) := by rw [htexp lam hlam]
      _ = K' / lam ^ 2 := by ring
  -- 余项 = O(1/λ²)
  have hRbig : R =O[atTop] (fun lam : ℝ => (1 : ℝ) / lam ^ 2) := by
    refine Asymptotics.IsBigO.of_bound K' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hnorm : ‖(1 : ℝ) / lam ^ 2‖ = 1 / lam ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm]
    calc ‖R lam‖ ≤ K' / lam ^ 2 := hRbound lam hlam
      _ = K' * (1 / lam ^ 2) := by ring
  -- 1/λ² = o(a/λ)
  have hsmall : (fun lam : ℝ => (1 : ℝ) / lam ^ 2) =o[atTop] (fun lam : ℝ => a / lam) := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards with x hx
      have hx0 : x = 0 := by
        rcases div_eq_zero_iff.mp hx with h | h
        · exact (ha h).elim
        · exact h
      simp [hx0]
    · have hlim : Tendsto (fun lam : ℝ => (1 / a) * lam⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / a)
        simpa using h
      have heq : (fun lam : ℝ => (1 / a) * lam⁻¹)
          =ᶠ[atTop] (fun lam : ℝ => (1 / lam ^ 2) / (a / lam)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hlam0 : lam ≠ 0 := hlam.ne'
        field_simp [hlam0, ha]
      exact Filter.Tendsto.congr' heq hlim
  -- 组装
  have hsub_big : (fun lam : ℝ =>
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t) - a / lam)
      =O[atTop] (fun lam : ℝ => (1 : ℝ) / lam ^ 2) := by
    refine Asymptotics.IsBigO.of_bound K' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hdecomp : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t) - a / lam
        = R lam := by
      have hRlam : R lam
          = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - a) := by
        rw [hR]
      rw [hRlam]
      calc (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t) - a / lam
          = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
              - (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * a) := by
            rw [hAval lam hlam]
        _ = ∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-(lam * t)) * g t - Real.exp (-(lam * t)) * a) := by
            rw [← integral_sub (hIntG lam hlam) (hIntA lam hlam)]
        _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - a) := by
            refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
            ring
    rw [hdecomp]
    have hnorm : ‖(1 : ℝ) / lam ^ 2‖ = 1 / lam ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm]
    calc ‖R lam‖ ≤ K' / lam ^ 2 := hRbound lam hlam
      _ = K' * (1 / lam ^ 2) := by ring
  have hsub : (fun lam : ℝ =>
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t) - a / lam)
      =o[atTop] (fun lam : ℝ => a / lam) :=
    hsub_big.trans_isLittleO hsmall
  exact hsub

end AppliedAnalysis.Laplace
