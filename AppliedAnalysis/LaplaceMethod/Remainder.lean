import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import AppliedAnalysis.LaplaceMethod.Method

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Asymptotics Topology Interval

/-! ## B4 Relative error of the leading term at a boundary point -/

/-- Exponential-decay quadratic estimate: `λ² e^{-aλ} ≤ 4/a²` (`a > 0`, `λ > 0`). -/
lemma sq_mul_exp_neg_le {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * Real.exp (-(a * lam)) ≤ 4 / a ^ 2 := by
  have h1 : a * lam / 2 + 1 ≤ Real.exp (a * lam / 2) := Real.add_one_le_exp _
  have h1pos : 0 ≤ a * lam / 2 + 1 := by positivity
  have hsq : (a * lam / 2 + 1) ^ 2 ≤ (Real.exp (a * lam / 2)) ^ 2 :=
    pow_le_pow_left₀ h1pos h1 2
  have hexp2 : (Real.exp (a * lam / 2)) ^ 2 = Real.exp (a * lam) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : (a * lam / 2) ^ 2 ≤ Real.exp (a * lam) := by
    rw [← hexp2]
    exact le_trans (by nlinarith [h1pos]) hsq
  have h3 : a ^ 2 * lam ^ 2 / 4 ≤ Real.exp (a * lam) := by
    have heq : (a * lam / 2) ^ 2 = a ^ 2 * lam ^ 2 / 4 := by ring
    rwa [heq] at h2
  have hexpneg : 0 < Real.exp (-(a * lam)) := Real.exp_pos _
  have h4 : a ^ 2 * lam ^ 2 / 4 * Real.exp (-(a * lam)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h3 hexpneg.le
    rwa [← Real.exp_add, show a * lam + -(a * lam) = 0 by ring, Real.exp_zero] at h
  calc lam ^ 2 * Real.exp (-(a * lam))
      = 4 / a ^ 2 * (a ^ 2 * lam ^ 2 / 4 * Real.exp (-(a * lam))) := by
        field_simp [ha.ne']
    _ ≤ 4 / a ^ 2 * 1 := by
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4 / a ^ 2 := by ring

/-- Exponential integral estimate: `∫_u^v e^{-k(t-u)} ≤ 1/k` (`k > 0`, `u ≤ v`). -/
lemma integral_exp_neg_mul_sub_le {k u v : ℝ} (hk : 0 < k) (_huv : u ≤ v) :
    (∫ t in u..v, Real.exp (-(k * (t - u)))) ≤ 1 / k := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t : ℝ => -(1 / k) * Real.exp (-(k * (t - u))))
        (Real.exp (-(k * (x - u)))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(k * (t - u))) (-k) x := by
      have h := ((hasDerivAt_id x).sub_const u).const_mul k
      convert h.neg using 1
      all_goals try rfl
      ring
    have h2 := hlin.exp
    have h3 := h2.const_mul (-(1 / k))
    convert h3 using 1
    all_goals try rfl
    field_simp [hk.ne']
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(k * (t - u)))) volume u v :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-(k * (t - u))))).intervalIntegrable u v
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -(1 / k) * Real.exp (-(k * (t - u))))
    (f' := fun t : ℝ => Real.exp (-(k * (t - u)))) hderiv hint
  rw [hval]
  have hvaleq : -(1 / k) * Real.exp (-(k * (v - u)))
        - -(1 / k) * Real.exp (-(k * (u - u)))
      = (1 - Real.exp (-(k * (v - u)))) / k := by
    rw [show u - u = 0 by ring, mul_zero, neg_zero, Real.exp_zero]
    field_simp [hk.ne']
    try ring
  rw [hvaleq]
  have hexp : 0 ≤ Real.exp (-(k * (v - u))) := (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ hk.le
  linarith

/-! ## B4 Integration-by-parts identity -/

/-- Integration-by-parts identity: `λ ∫_s^{s+δ} g e^{-λ f}
= (g/f')_s e^{-λ f s} - (g/f')_{s+δ} e^{-λ f (s+δ)} + ∫_s^{s+δ} (g/f')' e^{-λ f}`. -/
lemma boundary_ibp {f g : ℝ → ℝ} {s δ lam : ℝ}
    (hfd : Differentiable ℝ f) (hfd' : Differentiable ℝ (deriv f))
    (hgd : Differentiable ℝ g)
    (hf_cont : Continuous f) (hderiv_cont : Continuous (deriv f))
    (hq'cont : ContinuousOn
      (fun t => (deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
      (Set.Icc s (s + δ)))
    (hpos : ∀ t, s ≤ t → t ≤ s + δ → 0 < deriv f t)
    (hδ : s ≤ s + δ) (hlam : 0 < lam) :
    lam * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
      = (g s / deriv f s) * Real.exp (-(lam * f s))
        - (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))
        + ∫ t in s..(s + δ),
            ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
              * Real.exp (-(lam * f t)) := by
  have hderivq : ∀ x ∈ uIcc s (s + δ),
      HasDerivAt (fun t => g t / deriv f t)
        ((deriv g x * deriv f x - g x * deriv (deriv f) x) / (deriv f x) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hδ] at hx
    exact HasDerivAt.div ((hgd x).hasDerivAt) ((hfd' x).hasDerivAt) (hpos x hx.1 hx.2).ne'
  have hderivv : ∀ x ∈ uIcc s (s + δ),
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
  have huI : ContinuousOn
      (fun t => (deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
      (uIcc s (s + δ)) := by
    rw [uIcc_of_le hδ]
    exact hq'cont
  have hv'cont : Continuous (fun t : ℝ => -(lam * deriv f t) * Real.exp (-(lam * f t))) :=
    ((continuous_const.mul hderiv_cont).neg).mul
      (Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := s) (b := s + δ) (u := fun t => g t / deriv f t)
    (v := fun t => Real.exp (-(lam * f t)))
    (u' := fun t => (deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
    (v' := fun t => -(lam * deriv f t) * Real.exp (-(lam * f t)))
    hderivq hderivv huI.intervalIntegrable (hv'cont.intervalIntegrable s (s + δ))
  have hqv' : (∫ x in s..(s + δ),
        (g x / deriv f x) * (-(lam * deriv f x) * Real.exp (-(lam * f x))))
      = -lam * (∫ x in s..(s + δ), g x * Real.exp (-(lam * f x))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hδ] at hx
    have hxne : deriv f x ≠ 0 := (hpos x hx.1 hx.2).ne'
    field_simp
    try ring
  have hmain : lam * (∫ x in s..(s + δ), g x * Real.exp (-(lam * f x)))
      = -(∫ x in s..(s + δ),
          (g x / deriv f x) * (-(lam * deriv f x) * Real.exp (-(lam * f x)))) := by
    rw [hqv']
    ring
  rw [hmain, hparts]
  ring

/-! ## B4 Main error estimate -/

/-- Main error estimate: `λ∫_s^{s+1} g e^{-λf} - (g/f')_s e^{-λ f s} = O(e^{-λ f s}/λ)`. -/
private lemma laplace_remainder_bound {f g : ℝ → ℝ} {s δ c a m Mg Mq Mqd K : ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlinear : ∀ t, s ≤ t → t ≤ s + δ → c / 2 * (t - s) ≤ f t - f s)
    (hm : 0 < m) (htail' : ∀ t ∈ Set.Icc (s + δ) (s + 1), m ≤ f t - f s)
    (hMg : ∀ t ∈ Set.Icc s (s + 1), ‖g t‖ ≤ Mg)
    (hMq : ∀ t ∈ Set.Icc s (s + δ), ‖g t / deriv f t‖ ≤ Mq)
    (hMqd : ∀ t ∈ Set.Icc s (s + δ),
      ‖(deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2‖ ≤ Mqd)
    (hq'cont : ContinuousOn
      (fun t => (deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
      (Set.Icc s (s + δ)))
    (ha : a = c / 2 * δ)
    (hK : K = 4 * Mq / a ^ 2 + Mqd / (c / 2) + 4 * Mg / m ^ 2)
    (hIBP : ∀ lam : ℝ, 0 < lam →
      lam * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
        = (g s / deriv f s) * Real.exp (-(lam * f s))
          - (g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))
          + ∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t)))
    (hsplit : ∀ lam : ℝ, 0 < lam →
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        = (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
          + ∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))) :
    ∀ lam : ℝ, 1 ≤ lam →
      ‖lam * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        - (g s / deriv f s) * Real.exp (-(lam * f s))‖
        ≤ K / lam * Real.exp (-(lam * f s)) := by
  intro lam hlam1
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hS_eq : lam * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
      - (g s / deriv f s) * Real.exp (-(lam * f s))
      = -((g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))
        + (∫ t in s..(s + δ),
            ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
              * Real.exp (-(lam * f t)))
        + lam * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))) := by
    rw [hsplit lam hlam, mul_add, hIBP lam hlam]
    ring
  -- First term
  have hT1 : ‖(g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))‖
      ≤ (4 * Mq / a ^ 2) / lam * Real.exp (-(lam * f s)) := by
    have hq_bound : ‖g (s + δ) / deriv f (s + δ)‖ ≤ Mq :=
      hMq (s + δ) ⟨by linarith, le_refl _⟩
    have hlin := hlinear (s + δ) (by linarith) (le_refl _)
    have hf_lower : f s + a ≤ f (s + δ) := by
      rw [ha]; linarith
    have hexp_le : Real.exp (-(lam * f (s + δ)))
        ≤ Real.exp (-(lam * f s)) * Real.exp (-(lam * a)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hf_lower, hlam]
    have hexp_a : Real.exp (-(lam * a)) ≤ 4 / (a ^ 2 * lam) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq := sq_mul_exp_neg_le ha_pos hlam
      rw [show a * lam = lam * a by ring] at hsq
      rw [le_div_iff₀ (by positivity)] at hsq
      have hlamle : lam ≤ lam ^ 2 := by nlinarith [hlam1]
      have hmono := mul_le_mul_of_nonneg_right hlamle
        (show (0 : ℝ) ≤ Real.exp (-(lam * a)) * a ^ 2 by positivity)
      nlinarith [hmono, hsq]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖g (s + δ) / deriv f (s + δ)‖ * Real.exp (-(lam * f (s + δ)))
        ≤ Mq * Real.exp (-(lam * f (s + δ))) :=
          mul_le_mul_of_nonneg_right hq_bound (Real.exp_pos _).le
      _ ≤ Mq * (Real.exp (-(lam * f s)) * Real.exp (-(lam * a))) :=
          mul_le_mul_of_nonneg_left hexp_le (le_trans (norm_nonneg _) hq_bound)
      _ = Mq * Real.exp (-(lam * f s)) * Real.exp (-(lam * a)) := by ring
      _ ≤ Mq * Real.exp (-(lam * f s)) * (4 / (a ^ 2 * lam)) :=
          mul_le_mul_of_nonneg_left hexp_a
            (mul_nonneg (le_trans (norm_nonneg _) hq_bound) (Real.exp_pos _).le)
      _ = (4 * Mq / a ^ 2) / lam * Real.exp (-(lam * f s)) := by
          field_simp [ha_pos.ne', hlam.ne']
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
  -- Second term
  have hT2 : ‖∫ t in s..(s + δ),
        ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
          * Real.exp (-(lam * f t))‖
      ≤ (Mqd / (c / 2)) / lam * Real.exp (-(lam * f s)) := by
    have huI : ContinuousOn
        (fun t => (deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
        (uIcc s (s + δ)) := by
      rw [uIcc_of_le (by linarith : s ≤ s + δ)]
      exact hq'cont
    have hq'exp_contOn : ContinuousOn (fun t : ℝ =>
        ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
          * Real.exp (-(lam * f t))) (uIcc s (s + δ)) :=
      huI.mul (Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg)).continuousOn
    have hcontR : Continuous (fun t : ℝ => Mqd * Real.exp (-(lam * f t))) := by fun_prop
    have hchain : (∫ t in s..(s + δ),
          ‖((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
              * Real.exp (-(lam * f t))‖)
        ≤ ∫ t in s..(s + δ), Mqd * Real.exp (-(lam * f t)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hq'exp_contOn.norm.intervalIntegrable)
        (hcontR.intervalIntegrable s (s + δ)) ?_
      intro t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hMqd t ht) (Real.exp_pos _).le
    calc ‖∫ t in s..(s + δ),
          ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
            * Real.exp (-(lam * f t))‖
        ≤ ∫ t in s..(s + δ),
            ‖((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
              * Real.exp (-(lam * f t))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ t in s..(s + δ), Mqd * Real.exp (-(lam * f t)) := hchain
      _ = Mqd * ∫ t in s..(s + δ), Real.exp (-(lam * f t)) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ Mqd * (Real.exp (-(lam * f s)) / (lam * (c / 2))) :=
          mul_le_mul_of_nonneg_left h_int_exp
            (le_trans (norm_nonneg _) (hMqd s ⟨le_refl s, by linarith⟩))
      _ = (Mqd / (c / 2)) / lam * Real.exp (-(lam * f s)) := by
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
  have hlam_m : lam * Real.exp (-(lam * m)) ≤ 4 / (m ^ 2 * lam) := by
    have hsq := sq_mul_exp_neg_le hm hlam
    rw [show m * lam = lam * m by ring] at hsq
    rw [le_div_iff₀ (by positivity)] at hsq
    rw [le_div_iff₀ (by positivity)]
    rw [show lam * Real.exp (-(lam * m)) * (m ^ 2 * lam)
          = lam ^ 2 * Real.exp (-(lam * m)) * m ^ 2 by ring]
    exact hsq
  -- Third term
  have hT3 : ‖lam * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖
      ≤ (4 * Mg / m ^ 2) / lam * Real.exp (-(lam * f s)) := by
    have hcont : Continuous (fun t : ℝ => g t * Real.exp (-(lam * f t))) := by
      apply hg_cont.mul
      exact Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg)
    have hcontR : Continuous (fun t : ℝ => Mg * Real.exp (-(lam * f t))) := by fun_prop
    have hnorm : ‖lam * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖
        = lam * ‖∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))‖ := by
      rw [norm_mul, Real.norm_of_nonneg hlam.le]
    rw [hnorm]
    have hchain : (∫ t in (s + δ)..(s + 1), ‖g t * Real.exp (-(lam * f t))‖)
        ≤ ∫ t in (s + δ)..(s + 1), Mg * Real.exp (-(lam * f t)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hcont.norm).intervalIntegrable (s + δ) (s + 1))
        (hcontR.intervalIntegrable (s + δ) (s + 1)) ?_
      intro t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hMg t ⟨by linarith [ht.1], ht.2⟩) (Real.exp_pos _).le
    calc lam * ‖∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t))‖
        ≤ lam * (∫ t in (s + δ)..(s + 1), ‖g t * Real.exp (-(lam * f t))‖) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm (by linarith)) hlam.le
      _ ≤ lam * (∫ t in (s + δ)..(s + 1), Mg * Real.exp (-(lam * f t))) :=
          mul_le_mul_of_nonneg_left hchain hlam.le
      _ = lam * (Mg * ∫ t in (s + δ)..(s + 1), Real.exp (-(lam * f t))) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ lam * (Mg * Real.exp (-(lam * (f s + m)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_int_tail (le_trans (norm_nonneg _) (hMg (s + δ) ⟨by linarith, by linarith⟩))) hlam.le
      _ = Mg * (lam * (Real.exp (-(lam * f s)) * Real.exp (-(lam * m)))) := by
          rw [show -(lam * (f s + m)) = -(lam * f s) + -(lam * m) by ring, Real.exp_add]
          ring
      _ ≤ Mg * (Real.exp (-(lam * f s)) * (4 / (m ^ 2 * lam))) := by
          apply mul_le_mul_of_nonneg_left _ (le_trans (norm_nonneg _) (hMg (s + δ) ⟨by linarith, by linarith⟩))
          rw [show lam * (Real.exp (-(lam * f s)) * Real.exp (-(lam * m)))
                = Real.exp (-(lam * f s)) * (lam * Real.exp (-(lam * m))) by ring]
          exact mul_le_mul_of_nonneg_left hlam_m (Real.exp_pos _).le
      _ = (4 * Mg / m ^ 2) / lam * Real.exp (-(lam * f s)) := by
          field_simp [hm.ne', hlam.ne']
  rw [hS_eq]
  calc ‖-((g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))
          + (∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t)))
          + lam * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖
      ≤ ‖-((g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ))))
          + (∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t)))‖
        + ‖lam * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖ :=
        norm_add_le _ _
    _ ≤ (‖(g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))‖
          + ‖∫ t in s..(s + δ),
              ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
                * Real.exp (-(lam * f t))‖)
        + ‖lam * (∫ t in (s + δ)..(s + 1), g t * Real.exp (-(lam * f t)))‖ := by
        have h := norm_add_le (-((g (s + δ) / deriv f (s + δ)) * Real.exp (-(lam * f (s + δ)))))
          (∫ t in s..(s + δ),
            ((deriv g t * deriv f t - g t * deriv (deriv f) t) / (deriv f t) ^ 2)
              * Real.exp (-(lam * f t)))
        rw [norm_neg] at h
        linarith
    _ ≤ ((4 * Mq / a ^ 2) / lam * Real.exp (-(lam * f s))
          + (Mqd / (c / 2)) / lam * Real.exp (-(lam * f s)))
        + (4 * Mg / m ^ 2) / lam * Real.exp (-(lam * f s)) :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = K / lam * Real.exp (-(lam * f s)) := by
        rw [hK]
        ring_nf

/-! ## B4 Main theorem -/

/-- **B4**: the relative error of the endpoint Laplace leading term is `O(1/λ)`. -/
theorem laplace_leading_boundary_remainder {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hmin : ∀ t ∈ Set.Ioc s (s + 1), f s < f t)
    (hf' : 0 < deriv f s)
    (hg : 0 < g s) (hg' : ContDiff ℝ 1 g) :
    (fun lam : ℝ =>
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        / (g s * Real.exp (-(lam * f s)) / (lam * deriv f s)) - 1)
      =O[atTop] (fun lam : ℝ => 1 / lam) := by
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
    have h := hf.differentiable_iteratedDeriv' 1
    simpa only [iteratedDeriv_one] using h
  have hfg_cont : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hg'.continuous_iteratedDeriv' 1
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
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg s ⟨le_refl s, by linarith⟩)
  -- q = g / f' and its derivative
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
  obtain ⟨Mqd, hMqd⟩ := isCompact_Icc.exists_bound_of_continuousOn hq'_contOn
  have hMq0 : 0 ≤ Mq := le_trans (norm_nonneg _) (hMq s ⟨le_refl s, by linarith⟩)
  have hMqd0 : 0 ≤ Mqd := le_trans (norm_nonneg _) (hMqd s ⟨le_refl s, by linarith⟩)
  -- Integration-by-parts identity
  have hIBP : ∀ lam : ℝ, 0 < lam →
      lam * (∫ t in s..(s + δ), g t * Real.exp (-(lam * f t)))
        = q s * Real.exp (-(lam * f s)) - q (s + δ) * Real.exp (-(lam * f (s + δ)))
          + ∫ t in s..(s + δ), q' t * Real.exp (-(lam * f t)) := by
    intro lam hlam
    exact boundary_ibp (f := f) (g := g) (s := s) (δ := δ) (lam := lam)
      hdiff_f hdiff_deriv (hg'.differentiable (by norm_num)) hf_cont hderiv_cont
      hq'_contOn hf'_pos (by linarith) hlam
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
  have ha : 0 < a := by rw [ha_def]; positivity
  set K : ℝ := 4 * Mq / a ^ 2 + Mqd / (c / 2) + 4 * Mg / m ^ 2 with hK_def
  -- Main error estimate (extracted as a separate lemma to keep the heartbeat consumption of a single command in check)
  have hS_bound : ∀ lam : ℝ, 1 ≤ lam →
      ‖lam * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
        - q s * Real.exp (-(lam * f s))‖
        ≤ K / lam * Real.exp (-(lam * f s)) :=
    laplace_remainder_bound (f := f) (g := g) (s := s) (δ := δ) (c := c)
      (a := a) (m := m) (Mg := Mg) (Mq := Mq) (Mqd := Mqd) (K := K)
      hf_cont hg_cont hc hδ hδ_le_one hlinear
      hm htail' hMg hMq hMqd hq'_contOn ha_def hK_def hIBP hsplit
  -- Assemble the final `IsBigO`
  refine Asymptotics.IsBigO.of_bound (K * deriv f s / g s) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  set T : ℝ := g s * Real.exp (-(lam * f s)) / (lam * deriv f s) with hT_def
  have hTpos : 0 < T := by
    rw [hT_def]
    exact div_pos (mul_pos hg (Real.exp_pos _)) (mul_pos hlam hf')
  have hlamT : lam * T = q s * Real.exp (-(lam * f s)) := by
    rw [hT_def, hq_def]
    field_simp [hlam.ne', hf'.ne', (Real.exp_pos (-(lam * f s))).ne']
  have hratio : (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t))) / T - 1
      = (lam * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
          - q s * Real.exp (-(lam * f s))) / (q s * Real.exp (-(lam * f s))) := by
    rw [show q s * Real.exp (-(lam * f s)) = lam * T from hlamT.symm]
    field_simp [hTpos.ne', hlam.ne']
  rw [hratio, norm_div]
  have hden : ‖q s * Real.exp (-(lam * f s))‖
      = (g s / deriv f s) * Real.exp (-(lam * f s)) := by
    have hqpos : 0 < q s := by rw [hq_def]; exact div_pos hg hf'
    rw [norm_mul, Real.norm_of_nonneg hqpos.le, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hden, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / lam by positivity)]
  have hdenpos : 0 < (g s / deriv f s) * Real.exp (-(lam * f s)) :=
    mul_pos (div_pos hg hf') (Real.exp_pos _)
  have hnum := hS_bound lam hlam1
  have hstep : ‖lam * (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
          - q s * Real.exp (-(lam * f s))‖ / ((g s / deriv f s) * Real.exp (-(lam * f s)))
      ≤ (K / lam * Real.exp (-(lam * f s))) / ((g s / deriv f s) * Real.exp (-(lam * f s))) :=
    div_le_div_of_nonneg_right hnum hdenpos.le
  have hfinal : (K / lam * Real.exp (-(lam * f s)))
        / ((g s / deriv f s) * Real.exp (-(lam * f s)))
      = K * deriv f s / g s * (1 / lam) := by
    field_simp [hlam.ne', hf'.ne', hg.ne', (Real.exp_pos (-(lam * f s))).ne']
  exact hstep.trans_eq hfinal

end AppliedAnalysis.Laplace
