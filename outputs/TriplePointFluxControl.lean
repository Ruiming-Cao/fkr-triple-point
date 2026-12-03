import TriplePoint

namespace TriplePoint
noncomputable section
open MeasureTheory
open scoped BigOperators

/-- Combining the two available translation estimates removes the viscosity.
    The crossover is ν=h and h is allowed to vanish. -/
theorem two_scale_viscosity_bound {A C h L ν : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hL : 0 < L) (hν : 0 < ν) (hlarge : A ≤ C*(h/L+Real.sqrt ν))
    (hsmall : A ≤ C*(h/Real.sqrt ν)) : A ≤ C*(h/L+Real.sqrt h) := by
  rcases le_total ν h with h₁ | h₂
  · exact hlarge.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (Real.sqrt_le_sqrt h₁) _) hC)
  · have hs : h/Real.sqrt ν ≤ Real.sqrt h := (div_le_iff₀ (Real.sqrt_pos.mpr hν)).mpr
      (by simpa only [← sq,Real.sq_sqrt hh] using
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg h))
    exact hsmall.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hs,div_nonneg hh hL.le]) hC)

/-- On the positive branch, the inverse of the quadratic flux F(u)=u²/2
    has Lipschitz constant 1/c on the image of [c,∞). -/
theorem positive_flux_separation {c u v : ℝ} (hu : c ≤ u) (hv : c ≤ v) (hc : 0 ≤ c) :
    c*|u-v| ≤ |u^2/2-v^2/2| := by
  have he : u^2/2-v^2/2 = ((u+v)/2)*(u-v) := by ring
  rw [he,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (u+v)/2)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Applicable under arbitrary couplings or spatial weights by using their
    measure μ. The ordering of U and V may vary from point to point. -/
theorem integrated_positive_flux_separation {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (U V : α → ℝ) {c : ℝ} (hc : 0 < c) (hpos : ∀ᵐ x ∂μ, c ≤ U x ∧ c ≤ V x)
    (hvel : Integrable (fun x => |U x-V x|) μ)
    (hflux : Integrable (fun x => |(U x)^2/2-(V x)^2/2|) μ) :
    (∫ x, |U x-V x| ∂μ) ≤ (∫ x, |(U x)^2/2-(V x)^2/2| ∂μ)/c := by
  have h := integral_mono_ae (hvel.const_mul c) hflux
    (hpos.mono (fun _ hx => positive_flux_separation hx.1 hx.2 hc.le))
  rw [integral_const_mul] at h
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using h)

/-- With probability weights the two pairwise sums equal twice the velocity
    and flux variances. The inequality also holds for arbitrary finite mass. -/
theorem positive_flux_pairwise_variance {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, c ≤ u i) :
    c^2*(∑ i ∈ s, ∑ j ∈ s, w i*w j*(u i-u j)^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, w i*w j*((u i)^2/2-(u j)^2/2)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hs := pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg _))
    (positive_flux_separation (hu i hi) (hu j hj) hc) 2
  simp only [mul_pow,sq_abs] at hs
  have hp := mul_le_mul_of_nonneg_left hs (mul_nonneg (hw i hi) (hw j hj))
  linarith only [hp,mul_left_comm (c^2) (w i*w j) ((u i-u j)^2)]

/-- Exact decomposition of the sum into imbalance and overlap. -/
theorem sum_eq_abs_sub_add_twice_min (a b : ℝ) :
    a+b = |a-b|+2*min a b := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
    ring

/-- With d=q⁴ and ν=r², balancing the two graph bounds gives 2 C d^(3/4). -/
theorem graph_quarter_scale_bound {V C q r : ℝ} (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 < r)
    (h₁ : V ≤ C*(q^4+r*q^2)) (h₂ : V ≤ C*(q^4+q^4/r)) :
    V ≤ 2*C*q^3 := by
  have hq3 : 0 ≤ q^3 := by positivity
  have hp : q^4 ≤ q^3 := by nlinarith only [mul_le_mul_of_nonneg_right hq1 hq3]
  have h : V ≤ C*(q^3+q^3) := by
    rcases le_total r q with hrq | hqr
    · apply h₁.trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add hp
      nlinarith only [mul_le_mul_of_nonneg_right hrq (sq_nonneg q)]
    · apply h₂.trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add hp
      apply (div_le_iff₀ hr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hqr hq3]
  linarith only [h]

end
end TriplePoint
