import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import AppliedAnalysis.LaplaceMethod.Method
import AppliedAnalysis.LaplaceMethod.Remainder

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Asymptotics Topology Interval

/-! ## B5 Second-order asymptotic at a boundary point -/

/-- Exponential decay estimate: `e^{-aλ} ≤ 4/(a²λ)` (`a > 0`, `λ ≥ 1`). -/
private lemma exp_neg_mul_le {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam1 : 1 ≤ lam) :
    Real.exp (-(lam * a)) ≤ 4 / (a ^ 2 * lam) := by
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  rw [le_div_iff₀ (by positivity)]
  have hsq := sq_mul_exp_neg_le ha hlam
  rw [show a * lam = lam * a by ring] at hsq
  rw [le_div_iff₀ (by positivity)] at hsq
  have hlamle : lam ≤ lam ^ 2 := by nlinarith [hlam1]
  have hmono := mul_le_mul_of_nonneg_right hlamle
    (show (0 : ℝ) ≤ Real.exp (-(lam * a)) * a ^ 2 by positivity)
  nlinarith [hmono, hsq]

/-- Exponential decay estimate: `λ e^{-aλ} ≤ 4/(a²λ)` (`a > 0`, `λ > 0`). -/
private lemma mul_exp_neg_le {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam : 0 < lam) :
    lam * Real.exp (-(lam * a)) ≤ 4 / (a ^ 2 * lam) := by
  have hsq := sq_mul_exp_neg_le ha hlam
  rw [show a * lam = lam * a by ring] at hsq
  rw [le_div_iff₀ (by positivity)] at hsq
  rw [le_div_iff₀ (by positivity)]
  rw [show lam * Real.exp (-(lam * a)) * (a ^ 2 * lam)
        = lam ^ 2 * Real.exp (-(lam * a)) * a ^ 2 by ring]
  exact hsq

/-- Cubic exponential decay estimate: `λ³ e^{-aλ} ≤ 27/a³` (`a > 0`, `λ ≥ 1`). -/
private lemma pow3_mul_exp_neg_le {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam1 : 1 ≤ lam) :
    lam ^ 3 * Real.exp (-(a * lam)) ≤ 27 / a ^ 3 := by
  have hlam0 : 0 ≤ lam := by linarith
  have hnp3 : 0 ≤ lam ^ 3 := pow_nonneg hlam0 3
  by_cases h : a * lam ≤ 3
  · have hpos : 0 ≤ a * lam := by positivity
    have hle1 : Real.exp (-(a * lam)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)
    have h' : lam * a ≤ 3 := by rwa [mul_comm] at h
    have hle_lam : lam ≤ 3 / a := (le_div_iff₀ ha).mpr h'
    have h2 : lam ^ 3 ≤ (3 / a) ^ 3 := pow_le_pow_left₀ hlam0 hle_lam 3
    calc lam ^ 3 * Real.exp (-(a * lam)) ≤ lam ^ 3 * 1 := mul_le_mul_of_nonneg_left hle1 hnp3
       _ = lam ^ 3 := by ring
       _ ≤ (3 / a) ^ 3 := h2
       _ = 27 / a ^ 3 := by ring
  · have h1 : a * lam / 3 + 1 ≤ Real.exp (a * lam / 3) := Real.add_one_le_exp _
    have hcube_le : (a * lam / 3) ^ 3 ≤ (a * lam / 3 + 1) ^ 3 := by
      apply pow_le_pow_left₀
      · positivity
      · linarith
    have hexp_cube : (a * lam / 3 + 1) ^ 3 ≤ (Real.exp (a * lam / 3)) ^ 3 := by
      apply pow_le_pow_left₀
      · positivity
      · exact h1
    have hexp3 : (Real.exp (a * lam / 3)) ^ 3 = Real.exp (a * lam) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (a * lam / 3) ^ 3 ≤ Real.exp (a * lam) := by
      calc (a * lam / 3) ^ 3 ≤ (a * lam / 3 + 1) ^ 3 := hcube_le
           _ ≤ (Real.exp (a * lam / 3)) ^ 3 := hexp_cube
           _ = Real.exp (a * lam) := hexp3
    have h3 : a ^ 3 * lam ^ 3 / 27 ≤ Real.exp (a * lam) := by
      have heq : (a * lam / 3) ^ 3 = a ^ 3 * lam ^ 3 / 27 := by ring
      rwa [heq] at h2
    have hexpneg : 0 < Real.exp (-(a * lam)) := Real.exp_pos _
    have h4 : a ^ 3 * lam ^ 3 / 27 * Real.exp (-(a * lam)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right h3 hexpneg.le
      rwa [← Real.exp_add, show a * lam + -(a * lam) = 0 by ring, Real.exp_zero] at h
    calc lam ^ 3 * Real.exp (-(a * lam))
        = 27 / a ^ 3 * (a ^ 3 * lam ^ 3 / 27 * Real.exp (-(a * lam))) := by field_simp [ha.ne']
      _ ≤ 27 / a ^ 3 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 27 / a ^ 3 := by ring

/-- Triangle inequality for a sum of four terms. -/
private lemma norm_four_le (a b c d : ℝ) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b + c) d
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le a b
  linarith

/-! ## B5 Second integration-by-parts identity -/

/-- Second integration-by-parts identity: only continuity on the interval and differentiability at interior points are required (avoiding any requirement on the derivative of the global quotient). -/
private lemma boundary_ibp2 {f r : ℝ → ℝ} {s δ lam : ℝ}
    (hfd : Differentiable ℝ f)
    (hf_cont : Continuous f) (hderiv_cont : Continuous (deriv f))
    (hr_cont : ContinuousOn r (Set.Icc s (s + δ)))
    (hr_diff : ∀ x ∈ Set.Ioo s (s + δ), DifferentiableAt ℝ r x)
    (hdr_cont : ContinuousOn (deriv r) (Set.Icc s (s + δ)))
    (hδ : s ≤ s + δ) :
    lam * (∫ t in s..(s + δ), (r t * deriv f t) * Real.exp (-(lam * f t)))
      = r s * Real.exp (-(lam * f s))
        - r (s + δ) * Real.exp (-(lam * f (s + δ)))
        + ∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t)) := by
  have hderivr : ∀ x ∈ Ioo (min s (s + δ)) (max s (s + δ)),
      HasDerivAt r (deriv r x) x := by
    intro x hx
    rw [min_eq_left hδ, max_eq_right hδ] at hx
    exact (hr_diff x hx).hasDerivAt
  have hderivv : ∀ x ∈ Ioo (min s (s + δ)) (max s (s + δ)),
      HasDerivAt (fun t => Real.exp (-(lam * f t)))
        (-(lam * deriv f x) * Real.exp (-(lam * f x))) x := by
    intro x _
    have hfx : HasDerivAt f (deriv f x) x := (hfd x).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => -(lam * f t)) (-(lam * deriv f x)) x := by
      convert (hfx.const_mul lam).neg using 1
      all_goals try rfl
    have h2 := h1.exp
    convert h2 using 1
    ring
  have huI : ContinuousOn r (uIcc s (s + δ)) := by
    rw [uIcc_of_le hδ]
    exact hr_cont
  have hv : ContinuousOn (fun t => Real.exp (-(lam * f t))) (uIcc s (s + δ)) :=
    (Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg)).continuousOn
  have hv'cont : Continuous (fun t : ℝ => -(lam * deriv f t) * Real.exp (-(lam * f t))) :=
    ((continuous_const.mul hderiv_cont).neg).mul
      (Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg))
  have hu' : IntervalIntegrable (deriv r) volume s (s + δ) := by
    have hdr' : ContinuousOn (deriv r) (uIcc s (s + δ)) := by
      rw [uIcc_of_le hδ]
      exact hdr_cont
    exact hdr'.intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := s) (b := s + δ) (u := r)
    (v := fun t => Real.exp (-(lam * f t)))
    (u' := fun t => deriv r t)
    (v' := fun t => -(lam * deriv f t) * Real.exp (-(lam * f t)))
    huI hv hderivr hderivv hu' (hv'cont.intervalIntegrable s (s + δ))
  have hqv' : (∫ x in s..(s + δ), r x * (-(lam * deriv f x) * Real.exp (-(lam * f x))))
      = -lam * (∫ x in s..(s + δ), (r x * deriv f x) * Real.exp (-(lam * f x))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hqv'] at hparts
  linarith [hparts]

/-! ## B5 Error estimate for the second term -/

/-- Error estimate for the second term: `λ²∫_s^{s+1} g e^{-λf} - (λ q_s + r_s) e^{-λ f s} = O(e^{-λ f s}/λ)`. -/
private lemma laplace_second_bound {f g r : ℝ → ℝ} {s δ c a m Mg Mq Mr Mr' K : ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlinear : ∀ t, s ≤ t → t ≤ s + δ → c / 2 * (t - s) ≤ f t - f s)
    (hm : 0 < m) (htail' : ∀ t ∈ Set.Icc (s + δ) (s + 1), m ≤ f t - f s)
    (hMg : ∀ t ∈ Set.Icc s (s + 1), ‖g t‖ ≤ Mg)
    (hMq : ∀ t ∈ Set.Icc s (s + δ), ‖g t / deriv f t‖ ≤ Mq)
    (hMr : ∀ t ∈ Set.Icc s (s + δ), ‖r t‖ ≤ Mr)
    (hMr' : ∀ t ∈ Set.Icc s (s + δ), ‖deriv r t‖ ≤ Mr')
    (hdr_cont : ContinuousOn (deriv r) (Set.Icc s (s + δ)))
    (ha : a = c / 2 * δ)
    (hK : K = 4 * Mq / a ^ 2 + 4 * Mr / a ^ 2 + Mr' / (c / 2) + 27 * Mg / m ^ 3)
    (hIBP1 : ∀ lam : ℝ, 0 < lam →
      lam * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
        = (g s / deriv f s) * Real.exp (-(lam * f s))
          - (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))
          + ∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t)))
    (hIBP2 : ∀ lam : ℝ, 0 < lam →
      lam * (∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t)))
        = r s * Real.exp (-(lam * f s))
          - r (s + δ) * Real.exp (-(lam * f (s + δ)))
          + ∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t)))
    (hsplit : ∀ lam : ℝ, 0 < lam →
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        = (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
          + ∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))) :
    ∀ lam : ℝ, 1 ≤ lam →
      ‖lam ^ 2 * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        - (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))‖
        ≤ K / lam * Real.exp (-(lam * f s)) := by
  intro lam hlam1
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hMq0 : 0 ≤ Mq := le_trans (norm_nonneg _) (hMq s ⟨le_refl s, by linarith⟩)
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg s ⟨le_refl s, by linarith⟩)
  -- Algebraic identity
  have hS_eq : lam ^ 2 * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
      - (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))
      = -(lam * (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))
        - (r (s + δ) * Real.exp (-(lam * f (s + δ))))
        + (∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t)))
        + lam ^ 2 * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))) := by
    have h1 := hIBP1 lam hlam
    have h2 := hIBP2 lam hlam
    have hA : lam ^ 2 * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
        = lam * ((g s / deriv f s) * Real.exp (-(lam * f s)))
          - lam * ((g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))
          + lam * (∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t))) := by
      calc lam ^ 2 * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
          = lam * (lam * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))) := by ring
        _ = lam * ((g s / deriv f s) * Real.exp (-(lam * f s))
              - (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))
              + ∫ t in s..(s + δ),
                  ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                    * Real.exp (-(lam * f t))) := by rw [h1]
        _ = lam * ((g s / deriv f s) * Real.exp (-(lam * f s)))
              - lam * ((g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))
              + lam * (∫ t in s..(s + δ),
                  ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                    * Real.exp (-(lam * f t))) := by ring
    rw [hsplit lam hlam, mul_add, hA, h2]
    ring
  -- Linear lower bound for the exponential integral
  have h_int_exp : (∫ t in s..(s + δ), Real.exp (-(lam * f t)))
      ≤ Real.exp (-(lam * f s)) / (lam * (c / 2)) := by
    have hcont1 : Continuous (fun t : ℝ => Real.exp (-(lam * f t))) := by fun_prop
    have hcont2 : Continuous (fun t : ℝ => Real.exp (-(lam * (f s + c / 2 * (t - s))))) := by
      fun_prop
    have hmono : (∫ t in s..(s + δ), Real.exp (-(lam * f t)))
        ≤ ∫ t in s..(s + δ), Real.exp (-(lam * (f s + c / 2 * (t - s)))) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont1.intervalIntegrable s (s + δ)) (hcont2.intervalIntegrable s (s + δ)) ?_
      intro t ht
      apply Real.exp_le_exp.mpr
      have := hlinear t ht.1 ht.2
      nlinarith [this, hlam.le]
    calc (∫ t in s..(s + δ), Real.exp (-(lam * f t)))
        ≤ ∫ t in s..(s + δ), Real.exp (-(lam * (f s + c / 2 * (t - s)))) := hmono
      _ = Real.exp (-(lam * f s))
            * ∫ t in s..(s + δ), Real.exp (-(lam * (c / 2) * (t - s))) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          show Real.exp (-(lam * (f s + c / 2 * (t - s))))
              = Real.exp (-(lam * f s)) * Real.exp (-(lam * (c / 2) * (t - s)))
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(lam * f s)) * (1 / (lam * (c / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have hk : 0 < lam * (c / 2) := by positivity
          exact integral_exp_neg_mul_sub_le hk (by linarith : s ≤ s + δ)
      _ = Real.exp (-(lam * f s)) / (lam * (c / 2)) := by ring
  -- First term
  have hT1 : ‖-(lam * (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))‖
      ≤ (4 * Mq / a ^ 2) / lam * Real.exp (-(lam * f s)) := by
    rw [norm_neg]
    have hq_bound : ‖g (s + δ) / deriv f (s + δ)‖ ≤ Mq :=
      hMq (s + δ) ⟨by linarith, le_refl _⟩
    have hf_lower : f s + a ≤ f (s + δ) := by
      rw [ha]; linarith [hlinear (s + δ) (by linarith) (le_refl _)]
    have hexp_le : Real.exp (-(lam * f (s + δ)))
        ≤ Real.exp (-(lam * f s)) * Real.exp (-(lam * a)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hf_lower, hlam]
    calc ‖lam * (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))‖
        = lam * ‖g (s + δ) / deriv f (s + δ)‖ * Real.exp (-(lam * f (s + δ))) := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hlam.le,
            Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ lam * Mq * Real.exp (-(lam * f (s + δ))) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hq_bound hlam.le
      _ ≤ lam * Mq * (Real.exp (-(lam * f s)) * Real.exp (-(lam * a))) :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg hlam.le (le_trans (norm_nonneg _) hq_bound))
      _ = Mq * Real.exp (-(lam * f s)) * (lam * Real.exp (-(lam * a))) := by ring
      _ ≤ Mq * Real.exp (-(lam * f s)) * (4 / (a ^ 2 * lam)) := by
          apply mul_le_mul_of_nonneg_left (mul_exp_neg_le ha_pos hlam)
          exact mul_nonneg hMq0 (Real.exp_pos _).le
      _ = (4 * Mq / a ^ 2) / lam * Real.exp (-(lam * f s)) := by
          field_simp [ha_pos.ne', hlam.ne']
  -- Second term
  have hT2 : ‖-(r (s + δ) * Real.exp (-(lam * f (s + δ))))‖
      ≤ (4 * Mr / a ^ 2) / lam * Real.exp (-(lam * f s)) := by
    rw [norm_neg]
    have hr_bound : ‖r (s + δ)‖ ≤ Mr := hMr (s + δ) ⟨by linarith, le_refl _⟩
    have hf_lower : f s + a ≤ f (s + δ) := by
      rw [ha]; linarith [hlinear (s + δ) (by linarith) (le_refl _)]
    have hexp_le : Real.exp (-(lam * f (s + δ)))
        ≤ Real.exp (-(lam * f s)) * Real.exp (-(lam * a)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hf_lower, hlam]
    calc ‖r (s + δ) * Real.exp (-(lam * f (s + δ)))‖
        = ‖r (s + δ)‖ * Real.exp (-(lam * f (s + δ))) := by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Mr * Real.exp (-(lam * f (s + δ))) :=
          mul_le_mul_of_nonneg_right hr_bound (Real.exp_pos _).le
      _ ≤ Mr * (Real.exp (-(lam * f s)) * Real.exp (-(lam * a))) :=
          mul_le_mul_of_nonneg_left hexp_le (le_trans (norm_nonneg _) hr_bound)
      _ = Mr * Real.exp (-(lam * f s)) * Real.exp (-(lam * a)) := by ring
      _ ≤ Mr * Real.exp (-(lam * f s)) * (4 / (a ^ 2 * lam)) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_le ha_pos hlam1)
            (mul_nonneg (le_trans (norm_nonneg _) hr_bound) (Real.exp_pos _).le)
      _ = (4 * Mr / a ^ 2) / lam * Real.exp (-(lam * f s)) := by
          field_simp [ha_pos.ne', hlam.ne']
  -- Third term
  have hT3 : ‖∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t))‖
      ≤ (Mr' / (c / 2)) / lam * Real.exp (-(lam * f s)) := by
    have hdrI : ContinuousOn (deriv r) (uIcc s (s + δ)) := by
      rw [uIcc_of_le (by linarith)]
      exact hdr_cont
    have hq'exp_contOn : ContinuousOn (fun t : ℝ =>
        deriv r t * Real.exp (-(lam * f t))) (uIcc s (s + δ)) :=
      hdrI.mul (Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg)).continuousOn
    have hcontR : Continuous (fun t : ℝ => Mr' * Real.exp (-(lam * f t))) := by fun_prop
    have hchain : (∫ t in s..(s + δ), ‖deriv r t * Real.exp (-(lam * f t))‖)
        ≤ ∫ t in s..(s + δ), Mr' * Real.exp (-(lam * f t)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hq'exp_contOn.norm.intervalIntegrable)
        (hcontR.intervalIntegrable s (s + δ)) ?_
      intro t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hMr' t ht) (Real.exp_pos _).le
    calc ‖∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t))‖
        ≤ ∫ t in s..(s + δ), ‖deriv r t * Real.exp (-(lam * f t))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ t in s..(s + δ), Mr' * Real.exp (-(lam * f t)) := hchain
      _ = Mr' * ∫ t in s..(s + δ), Real.exp (-(lam * f t)) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ Mr' * (Real.exp (-(lam * f s)) / (lam * (c / 2))) :=
          mul_le_mul_of_nonneg_left h_int_exp
            (le_trans (norm_nonneg _) (hMr' s ⟨le_refl s, by linarith⟩))
      _ = (Mr' / (c / 2)) / lam * Real.exp (-(lam * f s)) := by
          field_simp [hlam.ne']
  -- Exponential integral estimate on the tail
  have h_int_tail : (∫ t in (s + δ)..(s + 1), Real.exp (-(lam * f t)))
      ≤ Real.exp (-(lam * (f s + m))) := by
    have hcont1 : Continuous (fun t : ℝ => Real.exp (-(lam * f t))) := by fun_prop
    have hcont2 : Continuous (fun t : ℝ => Real.exp (-(lam * (f s + m)))) := by fun_prop
    have hmono : (∫ t in (s + δ)..(s + 1), Real.exp (-(lam * f t)))
        ≤ ∫ t in (s + δ)..(s + 1), Real.exp (-(lam * (f s + m))) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont1.intervalIntegrable (s + δ) (s + 1))
        (hcont2.intervalIntegrable (s + δ) (s + 1)) ?_
      intro t ht
      apply Real.exp_le_exp.mpr
      have := htail' t ht
      nlinarith [this, hlam.le]
    calc (∫ t in (s + δ)..(s + 1), Real.exp (-(lam * f t)))
        ≤ ∫ t in (s + δ)..(s + 1), Real.exp (-(lam * (f s + m))) := hmono
      _ = ((s + 1) - (s + δ)) * Real.exp (-(lam * (f s + m))) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
      _ ≤ 1 * Real.exp (-(lam * (f s + m))) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
      _ = Real.exp (-(lam * (f s + m))) := by ring
  have hsq_m : lam ^ 2 * Real.exp (-(lam * m)) ≤ 27 / (m ^ 3 * lam) := by
    have hcube := pow3_mul_exp_neg_le hm hlam1
    rw [show m * lam = lam * m by ring] at hcube
    rw [le_div_iff₀ (by positivity)]
    rw [show lam ^ 2 * Real.exp (-(lam * m)) * (m ^ 3 * lam)
          = lam ^ 3 * Real.exp (-(lam * m)) * m ^ 3 by ring]
    have h3 : lam ^ 3 * Real.exp (-(lam * m)) * m ^ 3 ≤ 27 := by
      have h := mul_le_mul_of_nonneg_right hcube (show (0 : ℝ) ≤ m ^ 3 by positivity)
      rwa [div_mul_cancel₀ _ (by positivity : (m : ℝ) ^ 3 ≠ 0)] at h
    exact h3
  -- Fourth term
  have hT4 : ‖lam ^ 2 * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖
      ≤ (27 * Mg / m ^ 3) / lam * Real.exp (-(lam * f s)) := by
    have hnorm : ‖lam ^ 2 * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖
        = lam ^ 2 * ‖∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ lam ^ 2)]
    rw [hnorm]
    have hcont : Continuous (fun t : ℝ => g t * Real.exp (-(lam * f t))) := by
      apply hg_cont.mul
      exact Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg)
    have hcontR : Continuous (fun t : ℝ => Mg * Real.exp (-(lam * f t))) := by fun_prop
    have hchain : (∫ t in (s + δ)..(s + 1), ‖g t * Real.exp (-(lam * f t))‖)
        ≤ ∫ t in (s + δ)..(s + 1), Mg * Real.exp (-(lam * f t)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hcont.norm).intervalIntegrable (s + δ) (s + 1))
        (hcontR.intervalIntegrable (s + δ) (s + 1)) ?_
      intro t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hMg t ⟨by linarith [ht.1], ht.2⟩) (Real.exp_pos _).le
    calc lam ^ 2 * ‖∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))‖
        ≤ lam ^ 2 * (∫ t in (s + δ)..(s + 1), ‖g t * Real.exp (-(lam * f t))‖) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm (by linarith)) (by positivity)
      _ ≤ lam ^ 2 * (∫ t in (s + δ)..(s + 1), Mg * Real.exp (-(lam * f t))) :=
          mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = lam ^ 2 * (Mg * ∫ t in (s + δ)..(s + 1), Real.exp (-(lam * f t))) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ lam ^ 2 * (Mg * Real.exp (-(lam * (f s + m)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_int_tail
              (le_trans (norm_nonneg _) (hMg (s + δ) ⟨by linarith, by linarith⟩))) (by positivity)
      _ = Mg * Real.exp (-(lam * f s)) * (lam ^ 2 * Real.exp (-(lam * m))) := by
          rw [show -(lam * (f s + m)) = -(lam * f s) + -(lam * m) by ring, Real.exp_add]
          ring
      _ ≤ Mg * Real.exp (-(lam * f s)) * (27 / (m ^ 3 * lam)) :=
          mul_le_mul_of_nonneg_left hsq_m (mul_nonneg hMg0 (Real.exp_pos _).le)
      _ = (27 * Mg / m ^ 3) / lam * Real.exp (-(lam * f s)) := by
          field_simp [hm.ne', hlam.ne']
  rw [hS_eq]
  calc ‖-(lam * (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))
          - (r (s + δ) * Real.exp (-(lam * f (s + δ))))
          + (∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t)))
          + lam ^ 2 * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖
      ≤ ‖-(lam * (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))‖
        + ‖-(r (s + δ) * Real.exp (-(lam * f (s + δ))))‖
        + ‖∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t))‖
        + ‖lam ^ 2 * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖ :=
        norm_four_le _ _ _ _
    _ ≤ (4 * Mq / a ^ 2) / lam * Real.exp (-(lam * f s))
        + (4 * Mr / a ^ 2) / lam * Real.exp (-(lam * f s))
        + (Mr' / (c / 2)) / lam * Real.exp (-(lam * f s))
        + (27 * Mg / m ^ 3) / lam * Real.exp (-(lam * f s)) := by
        exact add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
    _ = K / lam * Real.exp (-(lam * f s)) := by
        rw [hK]
        ring_nf

/-! ## B5 Main theorem -/

/-- **B5**: second-order endpoint Laplace asymptotic with the `λ²` correction term; the relative error is `O(1/λ²)`. -/
theorem laplace_leading_boundary_second_order {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hmin : ∀ t ∈ Set.Ioc s (s + 1), f s < f t)
    (hg : 0 < g s) (hg' : ContDiff ℝ 2 g)
    (hf' : 0 < deriv f s) :
    (fun lam : ℝ =>
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        / (Real.exp (-(lam * f s)) *
            (g s / deriv f s / lam +
              (deriv g s * deriv f s - g s * iteratedDeriv 2 f s)
                / (deriv f s) ^ 3 / lam ^ 2)) - 1)
      =O[atTop] (fun lam : ℝ => 1 / lam ^ 2) := by
  classical
  set c : ℝ := deriv f s with hc_def
  have hc : 0 < c := by rw [hc_def]; exact hf'
  -- Continuity
  have hf_cont : Continuous f := hf.continuous
  have hderiv_cont : Continuous (deriv f) := by
    have h := hf.continuous_iteratedDeriv 1 (by norm_num)
    simpa only [iteratedDeriv_one] using h
  have hderiv2_cont : Continuous (deriv (deriv f)) := by
    have h := hf.continuous_iteratedDeriv 2 (by norm_num)
    have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rwa [h2] at h
  have hdiff_deriv : Differentiable ℝ (deriv f) := by
    have h := hf.differentiable_iteratedDeriv 1 (by norm_num)
    simpa only [iteratedDeriv_one] using h
  have hfg_cont : Continuous (deriv g) := by
    have h := hg'.continuous_iteratedDeriv 1 (by norm_num)
    simpa only [iteratedDeriv_one] using h
  have hg_cont : Continuous g := hg'.continuous
  -- `deriv f > c/2` on a neighbourhood
  have hopen : IsOpen {y : ℝ | c / 2 < deriv f y} := isOpen_lt continuous_const hderiv_cont
  have hmem : s ∈ {y : ℝ | c / 2 < deriv f y} := by
    show c / 2 < deriv f s
    rw [hc_def]; linarith
  have hev : ∀ᶠ y in 𝓝 s, c / 2 < deriv f y := hopen.mem_nhds hmem
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.mp hev
  set D : ℝ := min δ₁ 1 with hD_def
  have hD : 0 < D := lt_min hδ₁ zero_lt_one
  set δ : ℝ := D / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  have hδ_lt₁ : δ < δ₁ := by
    have h1 : δ ≤ D := by rw [hδ_def]; linarith
    have h2 : D ≤ δ₁ := min_le_left _ _
    linarith
  have hδ_le_one : δ ≤ 1 := by
    have h1 : δ ≤ D := by rw [hδ_def]; linarith
    have h2 : D ≤ 1 := min_le_right _ _
    linarith
  -- `deriv f > c/2` on the interval `[s, s+δ]`
  have hf'_gt : ∀ t, s ≤ t → t ≤ s + δ → c / 2 < deriv f t := by
    intro t h1 h2
    have habs : |t - s| < δ₁ := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact hδ₁' (y := t) (by rw [Real.dist_eq]; exact habs)
  have hf'_pos : ∀ t, s ≤ t → t ≤ s + δ → 0 < deriv f t := by
    intro t h1 h2
    have := hf'_gt t h1 h2
    linarith
  -- Linear lower bound
  have hdiff_f : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hlinear : ∀ t, s ≤ t → t ≤ s + δ → c / 2 * (t - s) ≤ f t - f s := by
    intro t hst hts
    have hderiv : ∀ x ∈ uIcc s t, HasDerivAt f (deriv f x) x := by
      intro x _
      exact (hdiff_f x).hasDerivAt
    have hint : IntervalIntegrable (deriv f) volume s t := hderiv_cont.intervalIntegrable s t
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f) (f' := deriv f) hderiv hint
    have hmono : (∫ x in s..t, c / 2) ≤ ∫ x in s..t, deriv f x := by
      refine intervalIntegral.integral_mono_on hst
        ((continuous_const : Continuous fun _ : ℝ => c / 2).intervalIntegrable s t) hint ?_
      intro x hx
      exact le_of_lt (hf'_gt x hx.1 (by linarith [hx.2]))
    have hconst : (∫ x in s..t, (c / 2 : ℝ)) = c / 2 * (t - s) := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [hFTC, hconst] at hmono
    linarith
  -- Lower bound on the tail
  have htail : ∃ m > 0, ∀ t ∈ Set.Icc (s + δ) (s + 1), m ≤ f t - f s := by
    obtain ⟨x0, hx0, hmin0⟩ :=
      isCompact_Icc.exists_isMinOn (show (Set.Icc (s + δ) (s + 1)).Nonempty from
        ⟨s + δ, le_refl _, by linarith⟩) ((hf_cont.sub continuous_const).continuousOn)
    refine ⟨f x0 - f s, ?_, fun t ht => hmin0 ht⟩
    have hx0I : s + δ ≤ x0 ∧ x0 ≤ s + 1 := hx0
    have hx0Ioc : x0 ∈ Set.Ioc s (s + 1) := ⟨by linarith [hx0I.1], hx0I.2⟩
    have := hmin x0 hx0Ioc
    linarith
  obtain ⟨m, hm, htail'⟩ := htail
  -- Bound for g
  have hg_contOn : ContinuousOn g (Set.Icc s (s + 1)) := hg_cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_contOn
  -- q = g / f' and its derivative q'
  set q : ℝ → ℝ := fun t => g t / deriv f t with hq_def
  set q' : ℝ → ℝ :=
    fun t => (deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2 with hq'_def
  have hq_contOn : ContinuousOn q (Set.Icc s (s + δ)) := by
    rw [hq_def]
    exact hg_cont.continuousOn.div hderiv_cont.continuousOn
      (fun x hx => (hf'_pos x hx.1 hx.2).ne')
  have hq'_contOn : ContinuousOn q' (Set.Icc s (s + δ)) := by
    rw [hq'_def]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((hfg_cont.mul hderiv_cont).sub (hg_cont.mul hderiv2_cont)).continuousOn
    · exact (hderiv_cont.pow 2).continuousOn
    · intro x hx
      exact pow_ne_zero 2 (hf'_pos x hx.1 hx.2).ne'
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_contOn
  -- r = q' / f'; `ContDiffOn` on an open neighbourhood guarantees differentiability
  set r : ℝ → ℝ := fun t => q' t / deriv f t with hr_def
  set U : Set ℝ := {y : ℝ | c / 2 < deriv f y} with hU_def
  have hU_open : IsOpen U := by
    rw [hU_def]; exact isOpen_lt continuous_const hderiv_cont
  have hsub : Set.Icc s (s + δ) ⊆ U := by
    rw [hU_def]
    intro t ht
    exact hf'_gt t ht.1 ht.2
  have hne : ∀ y ∈ U, deriv f y ≠ 0 := by
    intro y hy
    have hy' : c / 2 < deriv f y := by simpa [hU_def] using hy
    exact (show (0 : ℝ) < deriv f y by linarith [hy', hc]).ne'
  have hne2 : ∀ y ∈ U, (deriv f y) ^ 2 ≠ 0 := fun y hy => pow_ne_zero 2 (hne y hy)
  have hg1 : ContDiff ℝ 1 g := hg'.of_le (by norm_num)
  have hg'1 : ContDiff ℝ 1 (deriv g) := hg'.deriv'
  have hf1 : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf1.of_le (by norm_num)
  have hf''1 : ContDiff ℝ 1 (deriv (deriv f)) := hf1.deriv'
  have hg1U : ContDiffOn ℝ 1 g U := hg1.contDiffOn
  have hg'1U : ContDiffOn ℝ 1 (deriv g) U := hg'1.contDiffOn
  have hf'1U : ContDiffOn ℝ 1 (deriv f) U := hf'1.contDiffOn
  have hf''1U : ContDiffOn ℝ 1 (deriv (deriv f)) U := hf''1.contDiffOn
  have hcd_q'_U : ContDiffOn ℝ 1 q' U := by rw [hq'_def]; fun_prop
  have hcd_r_U : ContDiffOn ℝ 1 r U := by rw [hr_def]; fun_prop
  have hr_cont : ContinuousOn r (Set.Icc s (s + δ)) := hcd_r_U.continuousOn.mono hsub
  have hdr_cont : ContinuousOn (deriv r) (Set.Icc s (s + δ)) :=
    (hcd_r_U.continuousOn_deriv_of_isOpen hU_open (by norm_num)).mono hsub
  have hr_diff : ∀ x ∈ Set.Ioo s (s + δ), DifferentiableAt ℝ r x := by
    intro x hx
    have hxU : x ∈ U := hsub (Set.Ioo_subset_Icc_self hx)
    exact (hcd_r_U.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt (by norm_num)
  obtain ⟨Mr, hMr⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
  obtain ⟨Mr', hMr'⟩ := isCompact_Icc.exists_bound_of_continuousOn hdr_cont
  -- `r * f' = q'` on the interval
  have hrq : ∀ t, s ≤ t → t ≤ s + δ → r t * deriv f t = q' t := by
    intro t h1 h2
    have hne_t : deriv f t ≠ 0 := (hf'_pos t h1 h2).ne'
    simp only [hr_def, hq'_def]
    field_simp
  -- First integration by parts
  have hIBP1 : ∀ lam : ℝ, 0 < lam →
      lam * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
        = (g s / deriv f s) * Real.exp (-(lam * f s))
          - (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))
          + ∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t)) := by
    intro lam hlam
    exact boundary_ibp (f := f) (g := g) (s := s) (δ := δ) (lam := lam)
      hdiff_f hdiff_deriv (hg'.differentiable (by norm_num)) hf_cont hderiv_cont
      hq'_contOn hf'_pos (by linarith) hlam
  -- Second integration by parts
  have hIBP2 : ∀ lam : ℝ, 0 < lam →
      lam * (∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t)))
        = r s * Real.exp (-(lam * f s))
          - r (s + δ) * Real.exp (-(lam * f (s + δ)))
          + ∫ t in s..(s + δ), deriv r t * Real.exp (-(lam * f t)) := by
    intro lam hlam
    have h0 := boundary_ibp2 (f := f) (r := r) (s := s) (δ := δ) (lam := lam)
      hdiff_f hf_cont hderiv_cont hr_cont hr_diff hdr_cont (by linarith : s ≤ s + δ)
    have hcongr : (∫ t in s..(s + δ), (r t * deriv f t) * Real.exp (-(lam * f t)))
        = ∫ t in s..(s + δ),
            ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
              * Real.exp (-(lam * f t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : s ≤ s + δ)] at ht
      show (r t * deriv f t) * Real.exp (-(lam * f t))
          = ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
              * Real.exp (-(lam * f t))
      rw [hrq t ht.1 ht.2]
    rw [hcongr] at h0
    exact h0
  -- Additivity splitting
  have hsplit : ∀ lam : ℝ, 0 < lam →
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        = (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
          + ∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)) := by
    intro lam hlam
    have hcont : Continuous (fun t : ℝ => g t * Real.exp (-(lam * f t))) := by fun_prop
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable s (s + δ))
      (hcont.intervalIntegrable (s + δ) (s + 1))).symm
  -- Constants
  set a : ℝ := c / 2 * δ with ha_def
  set K : ℝ := 4 * Mq / a ^ 2 + 4 * Mr / a ^ 2 + Mr' / (c / 2) + 27 * Mg / m ^ 3 with hK_def
  have hK0 : 0 ≤ K := by
    rw [hK_def]
    have hMq0 : 0 ≤ Mq := le_trans (norm_nonneg _) (hMq s ⟨le_refl s, by linarith⟩)
    have hMr0 : 0 ≤ Mr := le_trans (norm_nonneg _) (hMr s ⟨le_refl s, by linarith⟩)
    have hMr'0 : 0 ≤ Mr' := le_trans (norm_nonneg _) (hMr' s ⟨le_refl s, by linarith⟩)
    have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg s ⟨le_refl s, by linarith⟩)
    have ha2 : (0 : ℝ) < a ^ 2 := pow_pos (by rw [ha_def]; positivity) 2
    have hc2 : (0 : ℝ) < c / 2 := by positivity
    have hm3 : (0 : ℝ) < m ^ 3 := pow_pos hm 3
    have h1 : 0 ≤ 4 * Mq / a ^ 2 := div_nonneg (mul_nonneg (by norm_num) hMq0) ha2.le
    have h2 : 0 ≤ 4 * Mr / a ^ 2 := div_nonneg (mul_nonneg (by norm_num) hMr0) ha2.le
    have h3 : 0 ≤ Mr' / (c / 2) := div_nonneg hMr'0 hc2.le
    have h4 : 0 ≤ 27 * Mg / m ^ 3 := div_nonneg (mul_nonneg (by norm_num) hMg0) hm3.le
    linarith
  have hS_bound : ∀ lam : ℝ, 1 ≤ lam →
      ‖lam ^ 2 * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        - (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))‖
        ≤ K / lam * Real.exp (-(lam * f s)) :=
    laplace_second_bound (f := f) (g := g) (r := r) (s := s) (δ := δ) (c := c)
      (a := a) (m := m) (Mg := Mg) (Mq := Mq) (Mr := Mr) (Mr' := Mr') (K := K)
      hf_cont hg_cont hc hδ hδ_le_one hlinear hm htail'
      hMg hMq hMr hMr' hdr_cont ha_def hK_def hIBP1 hIBP2 hsplit
  -- Assemble the final `IsBigO`
  have hqpos : 0 < g s / deriv f s := div_pos hg hf'
  set L : ℝ := max 1 (2 * |r s| / (g s / deriv f s) + 1) with hL_def
  refine Asymptotics.IsBigO.of_bound (2 * K / (g s / deriv f s)) ?_
  filter_upwards [eventually_ge_atTop L] with lam hlamL
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlamL
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hL2 : 2 * |r s| / (g s / deriv f s) + 1 ≤ lam := le_trans (le_max_right _ _) hlamL
  set S : ℝ := ∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)) with hS_def
  set T : ℝ := Real.exp (-(lam * f s)) *
    (g s / deriv f s / lam +
      (deriv g s * deriv f s - g s * iteratedDeriv 2 f s) / (deriv f s) ^ 3 / lam ^ 2)
    with hT_def
  -- r s = B
  have hrB : r s = (deriv g s * deriv f s - g s * iteratedDeriv 2 f s) / (deriv f s) ^ 3 := by
    rw [hr_def, hq'_def]
    have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    field_simp [hf'.ne']
  -- Lower bound for the denominator
  have h_abs : |r s| ≤ (g s / deriv f s) / 2 * lam := by
    have h1 : 2 * |r s| / (g s / deriv f s) ≤ lam := by linarith [hL2]
    have h2 : 2 * |r s| ≤ lam * (g s / deriv f s) := (div_le_iff₀ hqpos).mp h1
    have h3 : |r s| ≤ lam * (g s / deriv f s) / 2 := by linarith [h2]
    rw [show (g s / deriv f s) / 2 * lam = lam * (g s / deriv f s) / 2 by ring]
    exact h3
  have hden_lb : (g s / deriv f s) / 2 * lam ≤ lam * (g s / deriv f s) + r s := by
    have h4 : -|r s| ≤ r s := neg_abs_le (r s)
    linarith [h_abs, h4]
  have hnum_pos : 0 < lam * (g s / deriv f s) + r s := by
    have hq2 : 0 < (g s / deriv f s) / 2 * lam := by
      have := mul_pos hqpos hlam
      nlinarith
    linarith [hden_lb, hq2]
  have hT_eq : lam ^ 2 * T = (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s)) := by
    rw [hT_def, ← hrB]
    field_simp [hlam.ne']
  have hTpos : 0 < T := by
    have h2 : 0 < lam ^ 2 * T := by
      rw [hT_eq]; exact mul_pos hnum_pos (Real.exp_pos _)
    nlinarith [h2, pow_pos hlam 2]
  have hdenpos : 0 < (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s)) :=
    mul_pos hnum_pos (Real.exp_pos _)
  have hnum := hS_bound lam hlam1
  rw [← hS_def] at hnum
  have hratio : S / T - 1
      = (lam ^ 2 * S - (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s)))
        / ((lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))) := by
    rw [← hT_eq]
    field_simp [hTpos.ne', hlam.ne']
  rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / lam ^ 2 by positivity)]
  calc ‖S / T - 1‖
      = ‖(lam ^ 2 * S - (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s)))
          / ((lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s)))‖ := by rw [hratio]
    _ = ‖lam ^ 2 * S - (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))‖
          / ‖(lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))‖ := norm_div _ _
    _ = ‖lam ^ 2 * S - (lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))‖
          / ((lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))) := by
        rw [Real.norm_of_nonneg hdenpos.le]
    _ ≤ (K / lam * Real.exp (-(lam * f s)))
          / ((lam * (g s / deriv f s) + r s) * Real.exp (-(lam * f s))) :=
        div_le_div_of_nonneg_right hnum hdenpos.le
    _ ≤ (K / lam * Real.exp (-(lam * f s)))
          / ((g s / deriv f s) / 2 * lam * Real.exp (-(lam * f s))) := by
        apply div_le_div_of_nonneg_left (mul_nonneg (div_nonneg hK0 hlam.le) (Real.exp_pos _).le)
          (by positivity : 0 < (g s / deriv f s) / 2 * lam * Real.exp (-(lam * f s)))
        exact mul_le_mul_of_nonneg_right hden_lb (Real.exp_pos _).le
    _ = 2 * K / (g s / deriv f s) * (1 / lam ^ 2) := by
        field_simp [hlam.ne', hqpos.ne']

end AppliedAnalysis.Laplace
