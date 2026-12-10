import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.Field

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter
open scoped Asymptotics Topology

/-- Watson's lemma (first order): if `g → a` (`a ≠ 0`) and the deviation is globally
controlled by `K * t`, then `∫₀^∞ e^{-λt} g(t) dt ~ a / λ`. -/
theorem watson_first_order {g : ℝ → ℝ} {a K : ℝ}
    (ha : a ≠ 0)
    (hgmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : (fun t : ℝ => g t - a) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t))
    (hglobal : ∀ t : ℝ, 0 ≤ t → ‖g t - a‖ ≤ K * t) :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
      ~[atTop] (fun lam : ℝ => a / lam) := by
  classical
  -- The specification provides both the local Landau form `hg` and the stronger global
  -- linear bound `hglobal`; the proof uses only the latter and cites `hg` to keep the signature intact.
  have _ : (fun t : ℝ => g t - a) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) := hg
  -- Take a nonnegative constant to apply `IsBigO.of_bound` later
  set K' : ℝ := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right K 0
  have hKK' : K ≤ K' := le_max_left K 0
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖g t - a‖ ≤ K' * t := by
    intro t ht
    exact (hglobal t ht).trans (mul_le_mul_of_nonneg_right hKK' ht)
  have hga : AEStronglyMeasurable (fun t : ℝ => g t - a)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hgmeas.sub aestronglyMeasurable_const
  -- Remainder
  set R : ℝ → ℝ :=
    fun lam => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - a) with hR
  -- Basic integral `∫₀^∞ e^{-λt} = 1/λ`
  have hbase : ∀ lam : ℝ, 0 < lam →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
    intro lam hlam
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lam) zero_lt_one hlam
    rw [Real.Gamma_one, mul_one, Real.rpow_one] at h
    simpa using h
  -- First moment `∫₀^∞ t e^{-λt} = 1/λ²`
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
  -- The dominating function is integrable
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
  -- The remainder is integrable and controlled by the first moment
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
  -- First-moment bound for the remainder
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
  -- The remainder is O(1/λ²)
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
  -- Assembly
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

/-- Watson's lemma (second order): if `g → a + b t` (`a ≠ 0`) and the deviation is
globally controlled by `K * t ^ 2`, then `∫₀^∞ e^{-λt} g(t) dt ~ a / λ + b / λ ^ 2`. -/
theorem watson_second_order {g : ℝ → ℝ} {a b K : ℝ}
    (ha : a ≠ 0)
    (hgmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hlocal : (fun t : ℝ => g t - (a + b * t)) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ 2))
    (hglobal : ∀ t : ℝ, 0 ≤ t → ‖g t - (a + b * t)‖ ≤ K * t ^ 2) :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
      ~[atTop] (fun lam : ℝ => a / lam + b / lam ^ 2) := by
  classical
  -- The specification provides both the local Landau form `hlocal` and the stronger global
  -- quadratic bound `hglobal`; the proof uses only the latter and cites `hlocal` to keep the signature intact.
  have _ : (fun t : ℝ => g t - (a + b * t)) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ 2) := hlocal
  set K' : ℝ := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right K 0
  have hKK' : K ≤ K' := le_max_left K 0
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖g t - (a + b * t)‖ ≤ K' * t ^ 2 := by
    intro t ht
    exact (hglobal t ht).trans (mul_le_mul_of_nonneg_right hKK' (sq_nonneg t))
  have hab : Continuous fun t : ℝ => a + b * t := by fun_prop
  have hga : AEStronglyMeasurable (fun t : ℝ => g t - (a + b * t))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hgmeas.sub hab.aestronglyMeasurable
  -- Basic integral `∫₀^∞ e^{-λt} = 1/λ`
  have hbase : ∀ lam : ℝ, 0 < lam →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
    intro lam hlam
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lam) zero_lt_one hlam
    rw [Real.Gamma_one, mul_one, Real.rpow_one] at h
    simpa using h
  -- First moment `∫₀^∞ t e^{-λt} = 1/λ²`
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
  -- Second moment `∫₀^∞ t² e^{-λt} = 2/λ³`
  have ht2exp : ∀ lam : ℝ, 0 < lam →
      ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-(lam * t)) = 2 / lam ^ 3 := by
    intro lam hlam
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := lam)
      (by norm_num : (0 : ℝ) < 3) hlam
    have hg3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have htwo : ((1 : ℝ) / lam) ^ (3 : ℝ) = 1 / lam ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow]
    have hexp1 : ((3 : ℝ) - 1) = 2 := by norm_num
    rw [hg3, htwo, hexp1] at h
    have hrhs : 1 / lam ^ 3 * 2 = 2 / lam ^ 3 := by ring
    rw [hrhs] at h
    simpa [Real.rpow_natCast] using h
  -- The dominating function is integrable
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
  have hdom2 : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(lam * t))) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := lam)
      (by norm_num : (-1 : ℝ) < 2) one_pos hlam
    simpa only [Real.rpow_one, Real.rpow_two, neg_mul, pow_two] using h
  -- Remainder
  set R : ℝ → ℝ :=
    fun lam => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - (a + b * t)) with hR
  have hIntR : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * (g t - (a + b * t)))
        (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have hdom' : IntegrableOn (fun t : ℝ => K' * (t ^ 2 * Real.exp (-(lam * t))))
        (Set.Ioi (0 : ℝ)) := (hdom2 lam hlam).const_mul K'
    have hmeasR : AEStronglyMeasurable
        (fun t : ℝ => Real.exp (-(lam * t)) * (g t - (a + b * t)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((Real.continuous_exp.comp
        (by fun_prop : Continuous fun t : ℝ => -(lam * t))).aestronglyMeasurable).mul hga
    refine hdom'.mono' hmeasR ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hexp : 0 ≤ Real.exp (-(lam * t)) := (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hexp]
    calc Real.exp (-(lam * t)) * ‖g t - (a + b * t)‖
        ≤ Real.exp (-(lam * t)) * (K' * t ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound t ht0) hexp
      _ = K' * (t ^ 2 * Real.exp (-(lam * t))) := by ring
  have hIntConst : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * a) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    exact (hExpInt lam hlam).mul_const a
  have hIntBt : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * (b * t)) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have h := (hdom lam hlam).const_mul b
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    ring
  have hIntA : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * (a + b * t)) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have h := (hIntConst lam hlam).add (hIntBt lam hlam)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp only [Pi.add_apply]
    ring
  have hIntG : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * g t) (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have h := (hIntA lam hlam).add (hIntR lam hlam)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp only [Pi.add_apply]
    ring
  have hAval : ∀ lam : ℝ, 0 < lam →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (a + b * t)
        = a / lam + b / lam ^ 2 := by
    intro lam hlam
    have hbt : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (b * t)
        = b * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      ring
    calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (a + b * t)
        = ∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-(lam * t)) * a + Real.exp (-(lam * t)) * (b * t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          ring
      _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * a)
            + (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (b * t)) := by
          rw [integral_add (hIntConst lam hlam) (hIntBt lam hlam)]
      _ = a * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)))
            + b * (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * t))) := by
          rw [integral_mul_const, hbt]
          ring
      _ = a * (1 / lam) + b * (1 / lam ^ 2) := by rw [hbase lam hlam, htexp lam hlam]
      _ = a / lam + b / lam ^ 2 := by ring
  -- Second-moment bound for the remainder
  have hRbound : ∀ lam : ℝ, 0 < lam → ‖R lam‖ ≤ K' * (2 / lam ^ 3) := by
    intro lam hlam
    have hIntnorm : IntegrableOn
        (fun t : ℝ => ‖Real.exp (-(lam * t)) * (g t - (a + b * t))‖) (Set.Ioi (0 : ℝ)) :=
      (hIntR lam hlam).norm
    have hdom' : IntegrableOn (fun t : ℝ => K' * (t ^ 2 * Real.exp (-(lam * t))))
        (Set.Ioi (0 : ℝ)) := (hdom2 lam hlam).const_mul K'
    have hmono : ∫ t in Set.Ioi (0 : ℝ),
          ‖Real.exp (-(lam * t)) * (g t - (a + b * t))‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), K' * (t ^ 2 * Real.exp (-(lam * t))) := by
      refine integral_mono_ae hIntnorm hdom' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      have hexp : 0 ≤ Real.exp (-(lam * t)) := (Real.exp_pos _).le
      rw [norm_mul, Real.norm_of_nonneg hexp]
      calc Real.exp (-(lam * t)) * ‖g t - (a + b * t)‖
          ≤ Real.exp (-(lam * t)) * (K' * t ^ 2) :=
            mul_le_mul_of_nonneg_left (hbound t ht0) hexp
        _ = K' * (t ^ 2 * Real.exp (-(lam * t))) := by ring
    calc ‖R lam‖
        = ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - (a + b * t))‖ := rfl
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t)) * (g t - (a + b * t))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), K' * (t ^ 2 * Real.exp (-(lam * t))) := hmono
      _ = K' * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-(lam * t)) := by
          rw [integral_const_mul]
      _ = K' * (2 / lam ^ 3) := by rw [ht2exp lam hlam]
  -- The remainder is O(1/λ³)
  have hRbig : R =O[atTop] (fun lam : ℝ => (1 : ℝ) / lam ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (2 * K') ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hnorm : ‖(1 : ℝ) / lam ^ 3‖ = 1 / lam ^ 3 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm]
    calc ‖R lam‖ ≤ K' * (2 / lam ^ 3) := hRbound lam hlam
      _ = 2 * K' * (1 / lam ^ 3) := by ring
  -- `1/λ³ = o(a/λ + b/λ²)`
  have hsmall : (fun lam : ℝ => (1 : ℝ) / lam ^ 3) =o[atTop]
      (fun lam : ℝ => a / lam + b / lam ^ 2) := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · -- The denominator is eventually nonzero
      filter_upwards [eventually_gt_atTop (|b / a| + 1)] with x hx hzero
      have hx0 : x ≠ 0 := by linarith [abs_nonneg (b / a)]
      have hmul : a * x + b = 0 := by
        field_simp [hx0] at hzero
        linarith
      have hxeq : x = -b / a := by
        field_simp [ha]
        linarith
      have hxpos : 0 < x := by linarith [abs_nonneg (b / a)]
      have hxabs : x = |x| := (abs_of_pos hxpos).symm
      have habs : |x| = |b / a| := by rw [hxeq, neg_div, abs_neg]
      rw [hxabs, habs] at hx
      exfalso
      linarith
    · -- The ratio tends to 0
      have h1 : Tendsto (fun lam : ℝ => (1 / a) * (lam⁻¹) ^ 2) atTop (𝓝 0) := by
        have hinv : Tendsto (fun lam : ℝ => (lam⁻¹) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
        simpa using hinv.const_mul (1 / a)
      have h2 : Tendsto (fun lam : ℝ => (1 + (b / a) * lam⁻¹)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        have hlin : Tendsto (fun lam : ℝ => 1 + (b / a) * lam⁻¹) atTop (𝓝 (1 : ℝ)) := by
          have h : Tendsto (fun lam : ℝ => 1 + (b / a) * lam⁻¹) atTop
              (𝓝 (1 + (b / a) * 0)) :=
            tendsto_const_nhds.add
              ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (b / a))
          simpa using h
        simpa using hlin.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      have hlim : Tendsto
          (fun lam : ℝ => (1 / a) * (lam⁻¹) ^ 2 * (1 + (b / a) * lam⁻¹)⁻¹) atTop (𝓝 0) := by
        have h := h1.mul h2
        simpa using h
      have heq : (fun lam : ℝ => (1 / a) * (lam⁻¹) ^ 2 * (1 + (b / a) * lam⁻¹)⁻¹)
          =ᶠ[atTop] (fun lam : ℝ => (1 / lam ^ 3) / (a / lam + b / lam ^ 2)) := by
        filter_upwards [eventually_gt_atTop (|b / a| + 1)] with lam hlam
        have hlam0 : lam ≠ 0 := by linarith [abs_nonneg (b / a)]
        have hne : a * lam + b ≠ 0 := by
          intro hzero
          have hxeq : lam = -b / a := by
            field_simp [ha]
            linarith
          have hxpos : 0 < lam := by linarith [abs_nonneg (b / a)]
          have hxabs : lam = |lam| := (abs_of_pos hxpos).symm
          have habs : |lam| = |b / a| := by rw [hxeq, neg_div, abs_neg]
          rw [hxabs, habs] at hlam
          linarith
        field_simp [hlam0, ha, hne]
      exact Filter.Tendsto.congr' heq hlim
  -- Assembly
  have hsub_big : (fun lam : ℝ =>
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t) - (a / lam + b / lam ^ 2))
      =O[atTop] (fun lam : ℝ => (1 : ℝ) / lam ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (2 * K') ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hdecomp : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
          - (a / lam + b / lam ^ 2) = R lam := by
      have hRlam : R lam
          = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - (a + b * t)) := by
        rw [hR]
      rw [hRlam]
      calc (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t) - (a / lam + b / lam ^ 2)
          = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t)
              - (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (a + b * t)) := by
            rw [hAval lam hlam]
        _ = ∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-(lam * t)) * g t
                - Real.exp (-(lam * t)) * (a + b * t)) := by
            rw [← integral_sub (hIntG lam hlam) (hIntA lam hlam)]
        _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (g t - (a + b * t)) := by
            refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
            ring
    rw [hdecomp]
    have hnorm : ‖(1 : ℝ) / lam ^ 3‖ = 1 / lam ^ 3 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm]
    calc ‖R lam‖ ≤ K' * (2 / lam ^ 3) := hRbound lam hlam
      _ = 2 * K' * (1 / lam ^ 3) := by ring
  have hsub : (fun lam : ℝ =>
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t) - (a / lam + b / lam ^ 2))
      =o[atTop] (fun lam : ℝ => a / lam + b / lam ^ 2) :=
    hsub_big.trans_isLittleO hsmall
  exact hsub

end AppliedAnalysis.Laplace
