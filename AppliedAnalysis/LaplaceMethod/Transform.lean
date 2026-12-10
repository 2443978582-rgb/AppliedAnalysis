import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import AppliedAnalysis.LaplaceMethod.Defs

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Topology

/-- If `f` is uniformly bounded, then the truncated Laplace transform converges to the integral over the infinite interval as the truncation upper bound `R → ∞`. -/
theorem laplaceTrunc_tendsto_integral {f : ℝ → ℝ} {s M : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hs : 0 < s) :
    Tendsto (fun R : ℝ => laplaceTrunc f s R) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * f t)) := by
  classical
  by_cases hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-(s * t)) * f t)
      (volume.restrict (Set.Ioi (0 : ℝ)))
  · -- Measurable case: obtain integrability from the uniform bound, then apply the convergence theorem for truncated integrals
    have hExpInt : IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := s)
        (by norm_num : (-1 : ℝ) < 0) one_pos hs
      refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one, Real.rpow_zero, one_mul, neg_mul]
    have hdom : IntegrableOn (fun t : ℝ => M * Real.exp (-(s * t))) (Set.Ioi (0 : ℝ)) :=
      hExpInt.const_mul M
    have hInt : IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * f t) (Set.Ioi (0 : ℝ)) := by
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hexp : 0 ≤ Real.exp (-(s * t)) := (Real.exp_pos _).le
      rw [norm_mul, Real.norm_of_nonneg hexp]
      calc Real.exp (-(s * t)) * ‖f t‖ ≤ Real.exp (-(s * t)) * M :=
            mul_le_mul_of_nonneg_left (hf t) hexp
        _ = M * Real.exp (-(s * t)) := by ring
    have hlim := intervalIntegral_tendsto_integral_Ioi
      (f := fun t : ℝ => Real.exp (-(s * t)) * f t) (a := 0) hInt tendsto_id
    simpa [laplaceTrunc] using hlim
  · -- Non-measurable case: both sides are 0 by definition, so the truncated integral is eventually identically 0
    have hunion : (⋃ n : ℕ, Set.Ioc (0 : ℝ) n) = Set.Ioi (0 : ℝ) := by
      refine Set.eq_of_subset_of_subset (Set.iUnion_subset fun n => Set.Ioc_subset_Ioi_self) ?_
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact Set.mem_iUnion.mpr ⟨n, hx, hn⟩
    have hex : ∃ n : ℕ, ¬ AEStronglyMeasurable (fun t : ℝ => Real.exp (-(s * t)) * f t)
        (volume.restrict (Set.Ioc (0 : ℝ) n)) := by
      by_contra hcon
      push Not at hcon
      refine hmeas ?_
      have hcov := aestronglyMeasurable_iUnion_iff (f := fun t : ℝ => Real.exp (-(s * t)) * f t)
        (μ := volume) (s := fun n : ℕ => Set.Ioc (0 : ℝ) n) |>.mpr hcon
      simpa [hunion] using hcov
    obtain ⟨n₀, hn₀⟩ := hex
    have hRHS : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * f t) = 0 := by
      refine MeasureTheory.integral_undef ?_
      intro hInt
      exact hmeas hInt.aestronglyMeasurable
    rw [hRHS]
    have hev : ∀ᶠ R : ℝ in atTop, laplaceTrunc f s R = 0 := by
      filter_upwards [eventually_ge_atTop (max (n₀ : ℝ) 0)] with R hR
      have hR0 : 0 ≤ R := le_trans (le_max_right _ _) hR
      have hRn : (n₀ : ℝ) ≤ R := le_trans (le_max_left _ _) hR
      have hnot : ¬ IntervalIntegrable (fun t : ℝ => Real.exp (-(s * t)) * f t) volume 0 R := by
        intro hInt
        have hIoc : IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * f t) (Set.Ioc (0 : ℝ) R) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hR0).mp hInt
        have hsub : Set.Ioc (0 : ℝ) n₀ ⊆ Set.Ioc (0 : ℝ) R :=
          Set.Ioc_subset_Ioc_right hRn
        exact hn₀ (hIoc.mono_set hsub).aestronglyMeasurable
      simp only [laplaceTrunc]
      exact intervalIntegral.integral_undef hnot
    have hev' : (fun R : ℝ => laplaceTrunc f s R) =ᶠ[atTop] (fun _ => (0 : ℝ)) := hev
    exact tendsto_const_nhds.congr' hev'.symm

/-- For a fixed truncation upper bound `R`, the truncated Laplace transform is continuous in the parameter `s`. -/
theorem laplaceTrunc_continuousOn {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    ContinuousOn (fun s : ℝ => laplaceTrunc f s R) Set.univ := by
  have hcont : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-(s * t)) * f t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t : ℝ => Real.exp (-(s * t)) * f t) (μ := volume) (by fun_prop) 0 R
  simpa only [laplaceTrunc] using hcont.continuousOn

end AppliedAnalysis.Laplace
