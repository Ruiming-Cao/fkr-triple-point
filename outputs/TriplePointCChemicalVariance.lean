import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace TriplePointC.ChemicalVariance

open Real MeasureTheory

private theorem exp_diff_lower {L x y : ℝ} (hL : L ≤ x) (hxy : x ≤ y) :
    exp L * (y - x) ≤ exp y - exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← Real.exp_add, show x + (y-x) = y by ring] at h
  have h' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL) (sub_nonneg.mpr hxy)
  linarith

private theorem exp_sq_lower_ordered {L s t : ℝ} (hL : L ≤ s) (hst : s ≤ t) :
    exp L / 4 * (t - s)^2 ≤ (exp (t/2) - exp (s/2))^2 := by
  have h := exp_diff_lower (L:=L/2) (x:=s/2) (y:=t/2) (by linarith) (by linarith)
  have h0 : 0 ≤ exp (L/2) * (t/2 - s/2) := mul_nonneg (exp_pos _).le (by linarith)
  have hh := mul_self_le_mul_self h0 h
  have he : exp (L/2) * exp (L/2) = exp L := by
    rw [← Real.exp_add, show L/2 + L/2 = L by ring]
  calc
    exp L / 4 * (t-s)^2 = (exp (L/2) * (t/2-s/2)) * (exp (L/2) * (t/2-s/2)) := by rw [← he]; ring
    _ ≤ _ := by simpa only [sq] using hh

/-- Uniformly convex remainder on an exponent range bounded below. -/
theorem exp_variance_lower (L s t : ℝ) (hs : L ≤ s) (ht : L ≤ t) :
    exp L / 4 * (t-s)^2 ≤ exp t - exp s - exp s * (t-s) := by
  have hsq : exp L / 4 * (t-s)^2 ≤ (exp (t/2)-exp (s/2))^2 := by
    rcases le_total s t with h|h
    · exact exp_sq_lower_ordered hs h
    · have h' := exp_sq_lower_ordered ht h
      convert h' using 1 <;> ring
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t-s)/2)) (exp_pos s).le
  rw [← Real.exp_add, show s + (t-s)/2 = t/2+s/2 by ring, Real.exp_add] at h
  have hpow (w : ℝ) : exp (w/2)^2 = exp w := by
    rw [sq, ← Real.exp_add, show w/2+w/2=w by ring]
  apply hsq.trans
  rw [sub_sq, hpow, hpow]
  nlinarith only [h]

/-- Pointwise chemical variance bound on physical velocities. -/
theorem velocity_variance_lower {β M u U : ℝ} (hβ : 0 ≤ β) (hu : -M ≤ u) (hU : -M ≤ U) :
    (β^2 * exp (-β*M) / 4) * (u-U)^2 ≤
      exp (β*u) - exp (β*U) - β*exp (β*U)*(u-U) := by
  have h := exp_variance_lower (-β*M) (β*U) (β*u) (by nlinarith [mul_nonneg hβ (by linarith : 0 ≤ U+M)]) (by nlinarith [mul_nonneg hβ (by linarith : 0 ≤ u+M)])
  convert h using 1 <;> ring

/-- Integration against any positive measure, including compact-window weighted tests. -/
theorem integrated_velocity_variance {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {β M : ℝ} (hβ : 0 ≤ β) (u U : X → ℝ)
    (hb : ∀ᵐ x ∂μ, -M ≤ u x ∧ -M ≤ U x)
    (hi : Integrable (fun x => (u x-U x)^2) μ)
    (hj : Integrable (fun x => exp (β*u x)-exp (β*U x)-β*exp (β*U x)*(u x-U x)) μ) :
    (β^2 * exp (-β*M) / 4) * (∫ x, (u x-U x)^2 ∂μ) ≤
      ∫ x, exp (β*u x)-exp (β*U x)-β*exp (β*U x)*(u x-U x) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) hj
  filter_upwards [hb] with x hx
  exact velocity_variance_lower hβ hx.1 hx.2

end TriplePointC.ChemicalVariance
