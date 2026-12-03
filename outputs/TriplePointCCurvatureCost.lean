import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC.CurvatureCost
open Set Filter MeasureTheory

/-- The squared radial profile on an annulus with the conical area weight. -/
theorem radial_cost (L H k : ℝ) (hL : 0 < L) (hLH : L ≤ H) :
    (∫ Y in L..H, Y*(k/Y)^2) = k^2*Real.log (H/L) := by
  have hnonzero {y : ℝ} (hy : y ∈ uIcc L H) : y ≠ 0 := by
    rw [uIcc_of_le hLH] at hy
    exact ne_of_gt (lt_of_lt_of_le hL hy.1)
  have hc : ContinuousOn (fun y : ℝ => y*(k/y)^2) (uIcc L H) :=
    continuousOn_id.mul ((continuousOn_const.div continuousOn_id
      (fun y hy => hnonzero hy)).pow 2)
  have hd (y : ℝ) (hy : y ∈ uIcc L H) :
      HasDerivAt (fun y : ℝ => k^2*Real.log y) (y*(k/y)^2) y := by
    convert (Real.hasDerivAt_log (hnonzero hy)).const_mul (k^2) using 1
    field_simp [hnonzero hy]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    Real.log_div (ne_of_gt (lt_of_lt_of_le hL hLH)) hL.ne']
  ring

/-- Only the positive increment is charged in this dual energy estimate. -/
theorem positive_increment_dual (d b : ℝ) (hb : 0 ≤ b) :
    2*d*b-b^2 ≤ (max d 0)^2 := by
  by_cases hd : 0 ≤ d
  · rw [max_eq_left hd]
    nlinarith [sq_nonneg (d-b)]
  · rw [max_eq_right (le_of_not_ge hd)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) hb, sq_nonneg b]

/-- An actual measure-space pairing bound for any nonnegative square test. -/
theorem integrated_increment_dual {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d b : X → ℝ) (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hdb : Integrable (fun x => d x*b x) μ) (hbb : Integrable (fun x => (b x)^2) μ)
    (hd : Integrable (fun x => (max (d x) 0)^2) μ) :
    2*(∫ x, d x*b x ∂μ)-(∫ x, (b x)^2 ∂μ) ≤ ∫ x, (max (d x) 0)^2 ∂μ := by
  calc
    _ = ∫ x, 2*(d x*b x)-(b x)^2 ∂μ := by
      rw [integral_sub (hdb.const_mul 2) hbb,integral_const_mul]
    _ ≤ _ := by
      apply integral_mono_ae ((hdb.const_mul 2).sub hbb) hd
      filter_upwards [hb] with x hx
      simpa only [mul_assoc] using positive_increment_dual (d x) (b x) hx

/-- Each fixed test is taken to its weak limit before choosing a larger test.
    The dual bounds may depend on the test at finitely many initial indices. -/
theorem energy_tendsto_top_of_weak_tests {Test : Type*}
    (E : ℕ → ℝ) (pair : ℕ → Test → ℝ) (limit penalty : Test → ℝ)
    (weak : ∀ b, Tendsto (fun n => pair n b) atTop (nhds (limit b)))
    (dual : ∀ b, ∀ᶠ n in atTop, 2*pair n b-penalty b ≤ E n)
    (unbounded : ∀ M : ℝ, ∃ b, M < 2*limit b-penalty b) :
    Tendsto E atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨b,hb⟩ := unbounded M
  have hconst : Tendsto (fun _ : ℕ => penalty b) atTop (nhds (penalty b)) :=
    tendsto_const_nhds
  have hh := (((weak b).const_mul 2).sub hconst).eventually (lt_mem_nhds hb)
  filter_upwards [hh,dual b] with n hn he
  exact (le_of_lt hn).trans he

end TriplePointC.CurvatureCost
