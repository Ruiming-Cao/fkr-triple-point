import TriplePointCModel
import Mathlib.Topology.Order.IntermediateValue

/-! Algebra for the steady, frozen-progress linearization on a constant state.
Here a = C - U₀ > 0 and k is the real transverse wave number. Writing a
complex root as r + i b, its real part r is the forward spatial growth rate. -/

namespace TriplePointC.SteadyFrozenSpectrum

/-- Positive frequencies are covered by the parametrization k = t (a + t²). -/
theorem frequency_parameter {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    ∃ t > 0, t * (a + t^2) = k := by
  let f : ℝ → ℝ := fun t => t * (a + t^2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hb : (0 : ℝ) ≤ k+1 := by linarith
  have hlarge : 1 ≤ a + (k+1)^2 := by nlinarith [sq_nonneg k]
  have htop : k ≤ f (k+1) := by
    dsimp [f]
    nlinarith only [mul_le_mul_of_nonneg_left hlarge hb]
  have hbot : f 0 ≤ k := by simpa [f] using hk.le
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb hc.continuousOn ⟨hbot, htop⟩
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, he⟩
  rintro rfl
  simp [f] at he
  linarith

/-- The real root is negative when a > 0. The quadratic factor gives the
remaining two roots by completing the square. -/
theorem cubic_factorization (a t z : ℝ) :
    z^3 + a*z^2 + (t*(a+t^2))^2 =
      (z + a+t^2) * ((z-t^2/2)^2 + t^2*(4*a+3*t^2)/4) := by ring

/-- The two real equations below are the real and imaginary components of
(r + i b)^3 + a(r + i b)^2 + k² = 0. Changing the sign of b gives
the conjugate root. The positive b below rules out a repeated real root. -/
theorem growing_mode {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ b > 0, let r := t^2/2
             let k := t*(a+t^2)
             0 < r ∧
             r^3 - 3*r*b^2 + a*(r^2-b^2) + k^2 = 0 ∧
             b * (3*r^2-b^2+2*a*r) = 0 := by
  let q := t^2*(4*a+3*t^2)/4
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨Real.sqrt q, Real.sqrt_pos.2 hq, ?_⟩
  dsimp only
  rw [Real.sq_sqrt hq.le]
  dsimp [q]
  exact ⟨by positivity, by ring, by ring⟩

/-- For t² ≥ a the cube of the growing real part is comparable to k². -/
theorem growth_order {a t : ℝ} (ha : 0 ≤ a) (h : a ≤ t^2) :
    8*(t^2/2)^3 ≤ (t*(a+t^2))^2 ∧ (t*(a+t^2))^2 ≤ 32*(t^2/2)^3 := by
  have h₁ : (t^2)^2 ≤ (a+t^2)^2 := by
    nlinarith [mul_nonneg ha (sq_nonneg t), sq_nonneg a]
  have h₂ : (a+t^2)^2 ≤ (2*t^2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*t^2+a by positivity)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)]

end TriplePointC.SteadyFrozenSpectrum

namespace TriplePointC.PhaseMoments

/-- Eliminating either weighted phase from the first two moment equations. -/
theorem eliminate (A B k l h j d : ℝ) (h₁ : A*k*h+B*l*j=0)
    (h₂ : A*k^2*h+B*l^2*j= -d) :
    A*k*(k-l)*h= -d ∧ B*l*(k-l)*j=d := by
  constructor
  · linear_combination h₂-l*h₁
  · linear_combination k*h₁-h₂

end TriplePointC.PhaseMoments
