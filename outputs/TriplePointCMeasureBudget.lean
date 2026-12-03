import TriplePointCBlowupBound
import Mathlib.Tactic.Linarith

noncomputable section
namespace TriplePointC.MeasureBudget
open MeasureTheory Set

/-- Eliminate the three first derivatives of the transverse difference. F
already includes the longitudinal frame drift. Residuals are in the same
Fourier normalization as the three first-order equations. -/
theorem spacetime_symbol {k l τ u v F P Q E G c a : ℂ}
    (curl : k*v=l*u)
    (mom : l*v= -τ*u-k*F+c*l*u+E)
    (transverse : τ*v=k*P+l*Q+G) :
    (k^2+l^2+a^2*τ^2)*v =
      k*l*u + l*(-τ*u-k*F+c*l*u+E) + a^2*τ*(k*P+l*Q+G) := by
  linear_combination k*curl + l*mom + a^2*τ*transverse

/-- The mixed space-time symbol costs 1/(2a) on the longitudinal inputs;
multiplication by a² turns this into a/2 on the transverse flux. -/
theorem mixed_symbol_bound (k l τ a : ℝ) :
    2*a*|k*τ| ≤ k^2+l^2+a^2*τ^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|k|-a*|τ|), sq_abs k, sq_abs τ, sq_nonneg l,
    show (a*|τ|)^2=a^2*τ^2 by rw [mul_pow,sq_abs]]

/-- Optimized tradeoff between the L¹ longitudinal error and the total
variation of a spatial primitive. The curvature cost can grow. -/
theorem tune_budget {Q Z : ℝ} (hq : 0 < Q) (hz : 0 ≤ Z) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ Q/a + a*Z ≤ Q+2*Real.sqrt (Q*Z) := by
  let s := Real.sqrt (Q*Z)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = Q*Z := Real.sq_sqrt (mul_nonneg hq.le hz)
  have hd : 0 < Q+s := by linarith
  refine ⟨Q/(Q+s), div_pos hq hd, (div_le_one hd).mpr (by linarith), ?_⟩
  have he : Q/(Q/(Q+s)) = Q+s := by field_simp
  rw [he]
  change Q+s+Q/(Q+s)*Z ≤ Q+2*s
  have hh : Q/(Q+s)*Z ≤ s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    nlinarith [mul_nonneg hq.le hs]
  linarith

/-- Bounded fields on a finite observation window convert distribution
estimates into square-integral estimates without a time derivative. -/
theorem bounded_square_from_tail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    {M b : ℝ} (hm : ∀ᵐ x ∂μ, |f x| ≤ M) :
    (∫ x, (f x)^2 ∂μ) ≤ μ.real univ*b^2 + μ.real {x | b < |f x|}*M^2 := by
  let S := {x | b < |f x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hi : Integrable (fun x => (f x)^2) μ := by
    apply (integrable_const (M^2)).mono' (hf.pow_const 2).aestronglyMeasurable
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (f x), mul_self_le_mul_self (abs_nonneg _) hx]
  have hj : Integrable (S.indicator (fun _ : X => M^2)) μ :=
    (integrable_const _).indicator hS
  calc
    _ ≤ ∫ x, b^2 + S.indicator (fun _ : X => M^2) x ∂μ := by
      apply integral_mono_ae hi ((integrable_const _).add hj)
      filter_upwards [hm] with x hx
      change (f x)^2 ≤ b^2 + S.indicator (fun _ : X => M^2) x
      by_cases hs : x ∈ S
      · rw [indicator_of_mem hs]
        nlinarith [sq_abs (f x), mul_self_le_mul_self (abs_nonneg _) hx,sq_nonneg b]
      · have hs' : |f x| ≤ b := le_of_not_gt hs
        simp only [Set.indicator_of_not_mem hs,add_zero]
        nlinarith [sq_abs (f x), mul_self_le_mul_self (abs_nonneg _) hs']
    _ = _ := by rw [integral_add (integrable_const _) hj,integral_const,integral_indicator_const _ hS]; rfl

end TriplePointC.MeasureBudget
end
