import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Asymptotics Topology Interval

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

/-! ## A6 Laplace 方法内部极大点首项 -/

private theorem uIoo_abs_sub_lt {s t x' : ℝ} (hne : s ≠ t) (hx : x' ∈ uIoo s t) :
    |x' - s| < |t - s| := by
  rw [uIoo, mem_Ioo] at hx
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] at hx
    rw [abs_of_pos (by linarith : (0:ℝ) < x' - s), abs_of_pos (by linarith : (0:ℝ) < t - s)]
    linarith [hx.2]
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] at hx
    rw [abs_of_neg (by linarith : x' - s < 0), abs_of_neg (by linarith : t - s < 0)]
    linarith [hx.1]

private theorem taylor2_bound {f : ℝ → ℝ} {s c : ℝ} (hf : ContDiff ℝ 2 f)
    (hcdef : c = iteratedDeriv 2 f s) (hderiv : deriv f s = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, |t - s| < δ →
      |(f t - f s) - c / 2 * (t - s) ^ 2| ≤ ε * (t - s) ^ 2 := by
  intro ε hε
  have hg2c : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hopen : IsOpen {y : ℝ | |iteratedDeriv 2 f y - c| < 2 * ε} :=
    isOpen_lt (continuous_abs.comp (hg2c.sub continuous_const)) continuous_const
  have hsmem : s ∈ {y : ℝ | |iteratedDeriv 2 f y - c| < 2 * ε} := by
    show |iteratedDeriv 2 f s - c| < 2 * ε
    rw [← hcdef, sub_self, abs_zero]; positivity
  have hev : ∀ᶠ y in 𝓝 s, |iteratedDeriv 2 f y - c| < 2 * ε := hopen.mem_nhds hsmem
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min δ1 1, lt_min hδ1 zero_lt_one, fun t ht => ?_⟩
  have ht1 : |t - s| < δ1 := lt_of_lt_of_le ht (min_le_left _ _)
  rcases eq_or_ne t s with rfl | hne
  · simp
  · obtain ⟨x', hx', hx'eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := f) (x := t) (x₀ := s) (n := 1) (Ne.symm hne) hf.contDiffOn
    have hwithin : taylorWithinEval f 1 (uIcc s t) s t = f s := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
        Nat.cast_one, inv_one, one_mul, pow_zero, pow_one, iteratedDerivWithin_zero]
      have huniq : UniqueDiffOn ℝ (uIcc s t) := by
        rw [uIcc]; exact uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm hne))
      have hcd : ContDiffAt ℝ 1 f s := hf.contDiffAt.of_le (by norm_num)
      have hmem : s ∈ uIcc s t := left_mem_uIcc
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd hmem, iteratedDeriv_one]
      rw [hderiv]; ring
    rw [hwithin] at hx'eq
    have hxs : |x' - s| < δ1 := lt_trans (uIoo_abs_sub_lt (Ne.symm hne) hx') ht1
    have hge : |iteratedDeriv 2 f x' - c| < 2 * ε := hδ1' (by rw [Real.dist_eq]; exact hxs)
    have hkey : f t - f s = iteratedDeriv 2 f x' * (t - s) ^ 2 / 2 := by
      rw [hx'eq]; norm_num
    rw [hkey]
    have hs2 : 0 ≤ (t - s) ^ 2 := sq_nonneg _
    have hsq : (0:ℝ) < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hcoef : |(iteratedDeriv 2 f x' - c) / 2| < ε := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    have heq : iteratedDeriv 2 f x' * (t - s) ^ 2 / 2 - c / 2 * (t - s) ^ 2
        = (iteratedDeriv 2 f x' - c) / 2 * (t - s) ^ 2 := by ring
    rw [heq, abs_mul, abs_of_nonneg hs2]
    exact le_of_lt (mul_lt_mul_of_pos_right hcoef hsq)

private theorem arg_limit {f : ℝ → ℝ} {s c : ℝ} (hf : ContDiff ℝ 2 f)
    (hcdef : c = iteratedDeriv 2 f s) (hderiv : deriv f s = 0) (u : ℝ) :
    Tendsto (fun lam : ℝ => lam * (f (s + u / Real.sqrt lam) - f s)) atTop
      (𝓝 (c * u ^ 2 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_ne u 0 with h0 | hu
  · subst h0
    filter_upwards with lam
    have hz : lam * (f (s + 0 / Real.sqrt lam) - f s) - c * (0:ℝ) ^ 2 / 2 = 0 := by simp
    rw [Real.dist_eq, hz, abs_zero]
    exact hε
  · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    obtain ⟨δ, hδ, hδ'⟩ :=
      taylor2_bound hf hcdef hderiv (ε / (2 * u ^ 2)) (by positivity)
    filter_upwards [eventually_gt_atTop (max (u ^ 2 / δ ^ 2) 1)] with lam hl
    have hge1 : (1:ℝ) < lam := lt_of_le_of_lt (le_max_right _ _) hl
    have hlam : (0:ℝ) < lam := lt_trans zero_lt_one hge1
    have hsqrt : (0:ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hlarge : u ^ 2 / δ ^ 2 < lam := lt_of_le_of_lt (le_max_left _ _) hl
    have hsqrlarge : |u| / δ < Real.sqrt lam := by
      have heq : Real.sqrt (u ^ 2 / δ ^ 2) = |u| / δ := by
        rw [← div_pow, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hδ]
      have h2 : Real.sqrt (u ^ 2 / δ ^ 2) < Real.sqrt lam :=
        Real.sqrt_lt_sqrt (by positivity) hlarge
      rwa [heq] at h2
    have hsmall : |u / Real.sqrt lam| < δ := by
      rw [abs_div, abs_of_pos hsqrt, div_lt_iff₀ hsqrt]
      have hmul : |u| < √lam * δ := by
        have h := mul_lt_mul_of_pos_right hsqrlarge hδ
        rwa [div_mul_cancel₀ |u| (ne_of_gt hδ)] at h
      simpa [mul_comm] using hmul
    have hbound := hδ' (s + u / Real.sqrt lam) (by rw [add_sub_cancel_left]; exact hsmall)
    rw [add_sub_cancel_left] at hbound
    have hsimp : lam * (u / Real.sqrt lam) ^ 2 = u ^ 2 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hlam)]; field_simp
    have hval : lam * (f (s + u / Real.sqrt lam) - f s) - c * u ^ 2 / 2
        = lam * ((f (s + u / Real.sqrt lam) - f s) - c / 2 * (u / Real.sqrt lam) ^ 2) := by
      rw [← hsimp]; ring
    rw [Real.dist_eq, hval, abs_mul, abs_of_pos hlam]
    calc lam * |(f (s + u / Real.sqrt lam) - f s) - c / 2 * (u / Real.sqrt lam) ^ 2|
        ≤ lam * (ε / (2 * u ^ 2) * (u / Real.sqrt lam) ^ 2) :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt hlam)
      _ = ε / (2 * u ^ 2) * (lam * (u / Real.sqrt lam) ^ 2) := by ring
      _ = ε / (2 * u ^ 2) * u ^ 2 := by rw [hsimp]
      _ < ε := by field_simp; linarith

private theorem pointwise {f g : ℝ → ℝ} {s c : ℝ} (hf : ContDiff ℝ 2 f)
    (hcdef : c = iteratedDeriv 2 f s) (hderiv : deriv f s = 0)
    (hgcont_at : ContinuousAt g s) (u : ℝ) :
    Tendsto (fun lam : ℝ => if |u| ≤ Real.sqrt lam then
        g (s + u / Real.sqrt lam) * Real.exp (-(lam * (f (s + u / Real.sqrt lam) - f s)))
      else 0) atTop (𝓝 (g s * Real.exp (-(c * u ^ 2 / 2)))) := by
  set F : ℝ → ℝ := fun lam => if |u| ≤ Real.sqrt lam then
      g (s + u / Real.sqrt lam) * Real.exp (-(lam * (f (s + u / Real.sqrt lam) - f s)))
    else 0 with hF
  have hinner : Tendsto (fun lam : ℝ => s + u / Real.sqrt lam) atTop (𝓝 s) := by
    have hdiv : Tendsto (fun lam : ℝ => u / Real.sqrt lam) atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop Real.tendsto_sqrt_atTop u
    simpa using tendsto_const_nhds.add hdiv
  have hg_at : Tendsto (fun lam : ℝ => g (s + u / Real.sqrt lam)) atTop (𝓝 (g s)) :=
    hgcont_at.tendsto.comp hinner
  have hexp : Tendsto (fun lam : ℝ => Real.exp (-(lam * (f (s + u / Real.sqrt lam) - f s))))
      atTop (𝓝 (Real.exp (-(c * u ^ 2 / 2)))) := by
    have harg := arg_limit hf hcdef hderiv u
    have hneg : Tendsto (fun lam : ℝ => -(lam * (f (s + u / Real.sqrt lam) - f s)))
        atTop (𝓝 (-(c * u ^ 2 / 2))) := harg.neg
    exact (Real.continuous_exp.tendsto _).comp hneg
  have hbase := hg_at.mul hexp
  refine Tendsto.congr' ?_ hbase
  have hev : ∀ᶠ lam : ℝ in atTop, |u| ≤ Real.sqrt lam := by
    filter_upwards [eventually_ge_atTop (u ^ 2 + 1)] with lam hl
    have h1 : Real.sqrt (u ^ 2) ≤ Real.sqrt lam := by
      apply Real.sqrt_le_sqrt; linarith
    have h2 : Real.sqrt (u ^ 2) = |u| := Real.sqrt_sq_eq_abs u
    rw [h2] at h1; exact h1
  filter_upwards [hev] with lam hl
  simp only [hF]
  rw [if_pos hl]

private theorem sqrtK_limit {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hmin : ∀ t ∈ Set.Icc (s - 1) (s + 1), t ≠ s → f s < f t)
    (hderiv : deriv f s = 0) (hf'' : 0 < iteratedDeriv 2 f s)
    (_hg : 0 < g s) (hgcont : ContinuousOn g (Set.Icc (s - 1) (s + 1))) :
    Tendsto (fun lam : ℝ => Real.sqrt lam *
      ∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * (f t - f s)))) atTop
      (𝓝 (g s * Real.sqrt (2 * Real.pi / iteratedDeriv 2 f s))) := by
  classical
  set c : ℝ := iteratedDeriv 2 f s with hc_def
  have hc : 0 < c := hf''
  obtain ⟨δq, hδq, hδq'⟩ := taylor2_bound hf hc_def hderiv (c / 4) (by linarith)
  -- (1) quadratic lower bound near s
  have hquad : ∀ t, |t - s| < δq → c / 4 * (t - s) ^ 2 ≤ f t - f s := by
    intro t ht
    have h1 := abs_le.mp (hδq' t ht)
    nlinarith [h1.1]
  -- (2) tail lower bound
  have htail : ∃ m > 0, ∀ t ∈ Set.Icc (s - 1) (s + 1), δq ≤ |t - s| → m ≤ f t - f s := by
    by_cases hne : (Set.Icc (s - 1) (s + 1) ∩ {t : ℝ | δq ≤ |t - s|}).Nonempty
    · have hKcpt : IsCompact (Set.Icc (s - 1) (s + 1) ∩ {t : ℝ | δq ≤ |t - s|}) :=
        isCompact_Icc.inter_right
          (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
      have hcont : ContinuousOn (fun t => f t - f s)
          (Set.Icc (s - 1) (s + 1) ∩ {t : ℝ | δq ≤ |t - s|}) :=
        (hf.continuous.sub continuous_const).continuousOn
      obtain ⟨x0, hx0, hmin0⟩ := hKcpt.exists_isMinOn hne hcont
      refine ⟨f x0 - f s, ?_, ?_⟩
      · have hx0I : x0 ∈ Set.Icc (s - 1) (s + 1) := hx0.1
        have hx0δ : δq ≤ |x0 - s| := hx0.2
        have hx0ne : x0 ≠ s := by
          intro h; rw [h, sub_self, abs_zero] at hx0δ; linarith
        have hlt : f s < f x0 := hmin x0 hx0I hx0ne
        linarith
      · intro t ht htδ
        exact hmin0 (show t ∈ Set.Icc (s - 1) (s + 1) ∩ {t : ℝ | δq ≤ |t - s|} from ⟨ht, htδ⟩)
    · exact ⟨1, one_pos, fun t ht htδ =>
        absurd ⟨t, (show t ∈ Set.Icc (s - 1) (s + 1) ∩ {t : ℝ | δq ≤ |t - s|} from ⟨ht, htδ⟩)⟩ hne⟩
  obtain ⟨m, hm, htail'⟩ := htail
  -- (3) bound on |g|
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgcont
  have hsIcc : s ∈ Set.Icc (s - 1) (s + 1) := by
    rw [Set.mem_Icc]; constructor <;> linarith
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM s hsIcc)
  -- continuity of g at s
  have hgcont_at : ContinuousAt g s :=
    hgcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  -- define integrands
  set G : ℝ → ℝ → ℝ := fun lam u =>
      g (s + u / Real.sqrt lam) * Real.exp (-(lam * (f (s + u / Real.sqrt lam) - f s))) with hG
  set F : ℝ → ℝ → ℝ := fun lam u =>
      if |u| ≤ Real.sqrt lam then G lam u else 0 with hF
  -- bounds for domination
  set α : ℝ := min (c / 4) m with hα_def
  have hα0 : 0 < α := lt_min (by linarith) hm
  have hαc : α ≤ c / 4 := min_le_left _ _
  have hαm : α ≤ m := min_le_right _ _
  -- measurability
  have hFmeas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (F lam) volume := by
    filter_upwards with lam
    have hpiece : F lam = (Set.Icc (-Real.sqrt lam) (Real.sqrt lam)).piecewise (G lam) 0 := by
      funext u
      simp only [hF, Set.piecewise, Pi.zero_apply]
      by_cases h : |u| ≤ Real.sqrt lam
      · rw [if_pos h, if_pos (by rw [Set.mem_Icc]; exact abs_le.mp h)]
      · rw [if_neg h, if_neg (by rw [Set.mem_Icc]; intro hh; exact h (abs_le.mpr hh))]
    rw [hpiece]
    apply (ContinuousOn.measurable_piecewise ?_ ?_ measurableSet_Icc).aestronglyMeasurable
    · have hmaps : Set.MapsTo (fun u : ℝ => s + u / Real.sqrt lam)
          (Set.Icc (-Real.sqrt lam) (Real.sqrt lam)) (Set.Icc (s - 1) (s + 1)) := by
        intro u hu
        rw [Set.mem_Icc] at hu
        rw [Set.mem_Icc]
        have hs0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
        have h1 : -1 ≤ u / Real.sqrt lam := by
          rcases eq_or_lt_of_le hs0 with h0 | h0
          · rw [← h0] at hu ⊢
            have hu0 : u = 0 := le_antisymm hu.2 (by linarith [hu.1])
            rw [hu0]; norm_num
          · rw [le_div_iff₀ h0]; nlinarith [hu.1]
        have h2 : u / Real.sqrt lam ≤ 1 := by
          rcases eq_or_lt_of_le hs0 with h0 | h0
          · rw [← h0] at hu ⊢
            have hu0 : u = 0 := le_antisymm hu.2 (by linarith [hu.1])
            rw [hu0]; norm_num
          · rw [div_le_iff₀ h0]; nlinarith [hu.2]
        constructor <;> linarith
      apply ContinuousOn.mul
      · exact hgcont.comp (by fun_prop) hmaps
      · apply Real.continuous_exp.comp_continuousOn
        apply ContinuousOn.neg
        apply ContinuousOn.mul continuousOn_const
        exact ((hf.continuous.comp (by fun_prop)).continuousOn.sub continuousOn_const)
    · exact continuous_zero.continuousOn
  -- domination
  have hdom : ∀ᶠ lam : ℝ in atTop, ∀ᵐ u ∂volume, ‖F lam u‖ ≤ M * Real.exp (-(α * u ^ 2)) := by
    filter_upwards [eventually_ge_atTop 1] with lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    have hsqrt0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
    filter_upwards with u
    by_cases hle : |u| ≤ Real.sqrt lam
    · have htIcc : s + u / Real.sqrt lam ∈ Set.Icc (s - 1) (s + 1) := by
        rw [Set.mem_Icc]
        have habs : |u / Real.sqrt lam| ≤ 1 := by
          rw [abs_div, abs_of_pos hsqrt0, div_le_one hsqrt0]; exact hle
        have := abs_le.mp habs
        constructor <;> linarith [this.1, this.2]
      rw [hF]; simp only; rw [if_pos hle]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul (hM _ htIcc) _ (Real.exp_pos _).le hM0
      apply Real.exp_le_exp.mpr
      by_cases hnear : |u| < δq * Real.sqrt lam
      · have htlt : |s + u / Real.sqrt lam - s| < δq := by
          rw [add_sub_cancel_left, abs_div, abs_of_pos hsqrt0, div_lt_iff₀ hsqrt0]
          simpa [mul_comm] using hnear
        have hphi := hquad _ htlt
        have hphi' : c / 4 * (u / Real.sqrt lam) ^ 2 ≤ f (s + u / Real.sqrt lam) - f s := by
          simpa only [add_sub_cancel_left] using hphi
        have h1 : c / 4 * u ^ 2 ≤ lam * (f (s + u / Real.sqrt lam) - f s) := by
          have h2 := mul_le_mul_of_nonneg_left hphi' (le_of_lt hlam0)
          rwa [show lam * (c / 4 * (u / Real.sqrt lam) ^ 2) = c / 4 * u ^ 2 by
            rw [div_pow, Real.sq_sqrt hlam0.le]; field_simp] at h2
        have h2 : α * u ^ 2 ≤ c / 4 * u ^ 2 := mul_le_mul_of_nonneg_right hαc (sq_nonneg u)
        linarith
      · push Not at hnear
        have htge : δq ≤ |s + u / Real.sqrt lam - s| := by
          rw [add_sub_cancel_left, abs_div, abs_of_pos hsqrt0, le_div_iff₀ hsqrt0]
          simpa [mul_comm] using hnear
        have hphi := htail' _ htIcc htge
        have hu2le : u ^ 2 ≤ lam := by
          have h1 : u ^ 2 ≤ (Real.sqrt lam) ^ 2 := by
            calc u ^ 2 = |u| ^ 2 := by rw [sq_abs]
              _ ≤ (Real.sqrt lam) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hle 2
          rwa [Real.sq_sqrt hlam0.le] at h1
        have h1 : α * u ^ 2 ≤ lam * m := by
          calc α * u ^ 2 ≤ α * lam := by
                exact mul_le_mul_of_nonneg_left hu2le (le_of_lt hα0)
            _ ≤ m * lam := by
                exact mul_le_mul_of_nonneg_right hαm (le_of_lt hlam0)
            _ = lam * m := by ring
        have h2 : lam * m ≤ lam * (f (s + u / Real.sqrt lam) - f s) :=
          mul_le_mul_of_nonneg_left hphi (le_of_lt hlam0)
        linarith
    · rw [hF]; simp only; rw [if_neg hle, norm_zero]
      exact mul_nonneg hM0 (Real.exp_pos _).le
  -- DCT
  have hbound_int : Integrable (fun u : ℝ => M * Real.exp (-(α * u ^ 2))) volume := by
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq hα0).const_mul M
  have hDCT : Tendsto (fun lam : ℝ => ∫ u, F lam u) atTop
      (𝓝 (∫ u, g s * Real.exp (-(c * u ^ 2 / 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => M * Real.exp (-(α * u ^ 2))) hFmeas hdom hbound_int ?_
    filter_upwards with u
    have := pointwise hf hc_def hderiv hgcont_at u
    simpa only [hF] using this
  -- target integral
  have htarget : (∫ u : ℝ, g s * Real.exp (-(c * u ^ 2 / 2)))
      = g s * Real.sqrt (2 * Real.pi / c) := by
    rw [integral_const_mul]
    congr 1
    rw [show (fun u : ℝ => Real.exp (-(c * u ^ 2 / 2))) = fun u => Real.exp ((-(c / 2)) * u ^ 2) by
      funext u; congr 1; ring]
    rw [integral_gaussian (c / 2)]
    congr 1
    field_simp
  -- interval identity ∫ F = ∫ over (-√λ)..√λ of G
  have hFint : ∀ lam : ℝ, (∫ u, F lam u)
      = ∫ u in (-Real.sqrt lam)..(Real.sqrt lam), G lam u := by
    intro lam
    have h1 : (∫ u, F lam u)
        = ∫ u in Set.Icc (-Real.sqrt lam) (Real.sqrt lam), G lam u := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with u
      simp only [hF, Set.indicator]
      by_cases h : |u| ≤ Real.sqrt lam
      · rw [if_pos h, if_pos (by rw [Set.mem_Icc]; exact abs_le.mp h)]
      · rw [if_neg h, if_neg (by rw [Set.mem_Icc]; intro hh; exact h (abs_le.mpr hh))]
    rw [h1, intervalIntegral.integral_of_le (a := -Real.sqrt lam) (b := Real.sqrt lam)
      (by linarith [Real.sqrt_nonneg lam])]
    exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm
  -- substitution
  have hsub : ∀ lam : ℝ, 0 < lam → Real.sqrt lam *
      (∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * (f t - f s))))
      = ∫ u, F lam u := by
    intro lam hlam
    rw [hFint]
    have hne : (Real.sqrt lam)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hlam).ne'
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t => g t * Real.exp (-(lam * (f t - f s))))
      (c := (Real.sqrt lam)⁻¹) (d := s) (a := -Real.sqrt lam) (b := Real.sqrt lam) hne
    have h1e : (Real.sqrt lam)⁻¹ * -Real.sqrt lam + s = s - 1 := by
      rw [mul_neg, inv_mul_cancel₀ (Real.sqrt_pos.mpr hlam).ne']; ring
    have h2e : (Real.sqrt lam)⁻¹ * Real.sqrt lam + s = s + 1 := by
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hlam).ne']; ring
    rw [h1e, h2e] at hcomp
    rw [smul_eq_mul, inv_inv] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hG]
    have harg : (Real.sqrt lam)⁻¹ * x + s = s + x / Real.sqrt lam := by
      rw [div_eq_mul_inv]; ring
    rw [harg]
  -- assemble
  have hK : Tendsto (fun lam : ℝ => Real.sqrt lam *
      ∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * (f t - f s)))) atTop
      (𝓝 (g s * Real.sqrt (2 * Real.pi / c))) := by
    refine Tendsto.congr' ?_ (by rw [htarget] at hDCT; exact hDCT)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
    exact (hsub lam hlam).symm
  simpa only [hc_def] using hK

/-- **A6**：Laplace 方法的内部极大点首项。若 `f` 在 `s` 处取严格极小、
`f'(s)=0`、`f''(s)>0`，且 `g` 在 `s` 附近连续、`g(s)>0`，则
`∫_{s-1}^{s+1} g(t) e^{-λ f(t)} dt ~ g(s) e^{-λ f(s)} √(2π/(λ f''(s)))`。 -/
theorem laplace_leading_interior {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hmin : ∀ t ∈ Set.Icc (s - 1) (s + 1), t ≠ s → f s < f t)
    (hderiv : deriv f s = 0) (hf'' : 0 < iteratedDeriv 2 f s)
    (hg : 0 < g s) (hgcont : ContinuousOn g (Set.Icc (s - 1) (s + 1))) :
    (fun lam : ℝ => ∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * f t)))
      ~[atTop] (fun lam : ℝ =>
        g s * Real.exp (-(lam * f s)) *
          Real.sqrt (2 * Real.pi / (lam * iteratedDeriv 2 f s))) := by
  have hK := sqrtK_limit hf hmin hderiv hf'' hg hgcont
  set c : ℝ := iteratedDeriv 2 f s with hc_def
  have hc : 0 < c := by rw [hc_def]; exact hf''
  have hD0 : 0 < Real.sqrt (2 * Real.pi / c) := by
    apply Real.sqrt_pos.mpr; exact div_pos (by positivity) hc
  have hLne : g s * Real.sqrt (2 * Real.pi / c) ≠ 0 := mul_ne_zero hg.ne' hD0.ne'
  have hQ : Tendsto (fun lam : ℝ =>
      (Real.sqrt lam * ∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * (f t - f s))))
        / (g s * Real.sqrt (2 * Real.pi / c))) atTop (𝓝 1) := by
    have h := hK.div_const (g s * Real.sqrt (2 * Real.pi / c))
    simpa only [div_self hLne] using h
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine hQ.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  simp only [Pi.div_apply]
  have hexpne : Real.exp (-(lam * f s)) ≠ 0 := (Real.exp_pos _).ne'
  have hgs : g s ≠ 0 := hg.ne'
  have hDne : Real.sqrt (2 * Real.pi / c) ≠ 0 := hD0.ne'
  have hsqrtne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hA : (∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * f t)))
      = Real.exp (-(lam * f s)) *
        (∫ t in (s - 1)..(s + 1), g t * Real.exp (-(lam * (f t - f s)))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only []
    rw [show -(lam * f t) = -(lam * (f t - f s)) + -(lam * f s) by ring, Real.exp_add]
    ring
  rw [hA]
  have hsqrtdiv : Real.sqrt (2 * Real.pi / (lam * c))
      = Real.sqrt (2 * Real.pi / c) / Real.sqrt lam := by
    rw [show 2 * Real.pi / (lam * c) = (2 * Real.pi / c) / lam by field_simp]
    exact Real.sqrt_div (le_of_lt (div_pos (by positivity) hc)) lam
  rw [hsqrtdiv]
  field_simp

end AppliedAnalysis.Laplace
