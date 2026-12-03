import TriplePointCFanGreen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace TriplePointC.Profile.FanCurvature
open MeasureTheory Set
open Filter
open scoped Topology

/-- Transverse derivative of the physical velocity on the open fan, using its ray parameter. -/
theorem transverse_derivative (c : Plane) (e o x y : ℝ) (hY : e*y ≠ 0) :
    let a := rayParameter c e x y
    HasDerivAt (fun z => (fanState c e o (rayParameter c e x z)).2)
      (2*a/(e*y)*(c.2/2+e*a)^2) y := by
  intro a
  have hq : HasDerivAt (fun z => rayParameter c e x z) (-(c.2/2+e*a)/(e*y)) y := by
    unfold rayParameter
    convert (((hasDerivAt_const y (-x)).sub ((hasDerivAt_id y).const_mul (c.2/2))).div ((hasDerivAt_id y).const_mul e) hY) using 1
    dsimp [a,rayParameter]; field_simp; ring
  have hu := (hasDerivAt_const a (sonicValue c)).sub ((hasDerivAt_id a).pow 2)
  have hv := (((hu.const_mul (c.2/2)).sub ((((hasDerivAt_id a).pow 3).const_mul (2*e)).div_const 3)).add_const o).comp y hq
  convert hv using 1
  dsimp [fanState]; ring

/-- On the open angular sector the derivative is that of the actual full configuration. -/
theorem configuration_transverse_derivative {c : Plane} (A : Configuration c) (x y : ℝ)
    (hY : A.e*y ≠ 0) (hT : 0 < -x-c.2/2*y)
    (h14 : A.b14*(-x-c.2/2*y) < A.e*y)
    (h4 : -x-c.2/2*y < A.a4*(A.e*y)) (h3 : A.a3*(A.e*y)< -x-c.2/2*y) :
    let a := rayParameter c A.e x y
    HasDerivAt (fun z => (A.value (x,z)).2) (2*a/(A.e*y)*(c.2/2+A.e*a)^2) y := by
  apply (transverse_derivative c A.e A.offset x y hY).congr_of_eventuallyEq
  have hT' : ∀ᶠ z : ℝ in 𝓝 y, 0 < -x-c.2/2*z :=
    Filter.Tendsto.eventually_lt (by apply ContinuousAt.tendsto; fun_prop) (by apply ContinuousAt.tendsto; fun_prop) hT
  have h14' : ∀ᶠ z : ℝ in 𝓝 y, A.b14*(-x-c.2/2*z) < A.e*z :=
    Filter.Tendsto.eventually_lt (by apply ContinuousAt.tendsto; fun_prop) (by apply ContinuousAt.tendsto; fun_prop) h14
  have h4' : ∀ᶠ z : ℝ in 𝓝 y, -x-c.2/2*z < A.a4*(A.e*z) :=
    Filter.Tendsto.eventually_lt (by apply ContinuousAt.tendsto; fun_prop) (by apply ContinuousAt.tendsto; fun_prop) h4
  have h3' : ∀ᶠ z : ℝ in 𝓝 y, A.a3*(A.e*z) < -x-c.2/2*z :=
    Filter.Tendsto.eventually_lt (by apply ContinuousAt.tendsto; fun_prop) (by apply ContinuousAt.tendsto; fun_prop) h3
  filter_upwards [hT',h14',h4',h3'] with z hz h14z h4z h3z
  simp [Configuration.value, rayParameter, not_lt_of_ge hz.le, hz.ne', not_lt_of_ge h14z.le,
    not_le_of_gt h4z, h3z]

/-- Two differently oriented incoming rays cannot both be parallel to the transverse axis. -/
theorem incoming_nonzero {c : Plane} (A : Configuration c) :
    -c.2/2-A.e/A.b12 ≠ 0 ∨ -c.2/2-A.e/A.b23 ≠ 0 := by
  by_contra! heq
  have he : A.e ≠ 0 := by rcases A.orientation with h|h <;> rw [h] <;> norm_num
  have h : A.e/A.b12 = A.e/A.b23 := by linarith [heq.1,heq.2]
  have h' := (div_eq_div_iff A.lax12.1.ne A.lax23.1.ne).mp h
  exact A.incomingOrder.ne (mul_left_cancel₀ he h')

/-- Every nonempty fan-angle interval, even one containing the zero-slope ray,
has strictly positive integrated curvature. -/
theorem angular_integral_pos (m e A B : ℝ) (he : e ≠ 0) (hA : 0 ≤ A) (hAB : A < B) :
    0 < ∫ a in A..B, a*(m+e*a)^2 := by
  apply intervalIntegral.integral_pos hAB (by fun_prop)
  · intro a ha
    exact mul_nonneg (hA.trans ha.1.le) (sq_nonneg _)
  · by_cases hz : m+e*B = 0
    · let d := (A+B)/2
      have hAd : A<d := by dsimp [d]; linarith
      have hdB : d<B := by dsimp [d]; linarith
      have hn : m+e*d ≠ 0 := by
        intro h
        have hz' : e*(B-d)=0 := by linarith [hz,h]
        exact hdB.ne' (sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left he))
      exact ⟨d, ⟨hAd.le, hdB.le⟩, mul_pos (hA.trans_lt hAd) (sq_pos_of_ne_zero hn)⟩
    · exact ⟨B, ⟨hAB.le, le_rfl⟩, mul_pos (hA.trans_lt hAB) (sq_pos_of_ne_zero hz)⟩

end TriplePointC.Profile.FanCurvature
