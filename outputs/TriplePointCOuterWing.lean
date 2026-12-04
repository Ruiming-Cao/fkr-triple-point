import TriplePointCModel

/-! Coefficient inequalities on the frozen outer wing. The second component
uses the sign convention v₃ - V. -/

namespace TriplePointC.OuterWing

/-- Action of the coefficient matrix on its three components. -/
def action (q κ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.2, κ*x.1, κ*x.2.1-q*x.2.2)

/-- The exponential barrier has exactly one nonzero defect. -/
theorem barrier_action {q D ℓ κ : ℝ} (hl : 0 < ℓ) (hs : ℓ^2 = q+D/2) :
    action q κ (1, ℓ, κ/ℓ) =
      ((κ/ℓ)*1, (κ/ℓ)*ℓ, (κ/ℓ)*(κ/ℓ)-κ*(κ-D*ℓ/2)/ℓ^2) := by
  unfold action
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · dsimp
    field_simp [hl.ne']
  · dsimp
    rw [show q = ℓ^2-D/2 by linarith only [hs]]
    field_simp [hl.ne']
    ring

/-- An index labels an ordered split. Reversal preserves its product weight
and exchanges its two frequencies, whose sum is the total frequency. -/
theorem split_convolution {ι : Type*} [Fintype ι] (rev : ι ≃ ι)
    (freq weight : ι → ℝ) (κ : ℝ)
    (hw : ∀ i, weight (rev i) = weight i)
    (hk : ∀ i, freq i + freq (rev i) = κ) :
    (∑ i, freq i * weight i) = (κ/2) * ∑ i, weight i := by
  have he := rev.sum_comp (fun i => freq i * weight i)
  have hpair : (∑ i, freq i * weight i) + (∑ i, freq (rev i) * weight (rev i))
      = κ * ∑ i, weight i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw, ← add_mul, hk]
  change (∑ i, freq (rev i) * weight (rev i)) = ∑ i, freq i * weight i at he
  rw [he] at hpair
  linarith

/-- The positive defect of the barrier absorbs the symmetrized forcing. -/
theorem absorb {κ κ₁ ℓ d S : ℝ} (hk : 0 ≤ κ) (hl : 0 < ℓ) (hg : κ₁ < κ)
    (hd : ℓ*S/(2*(κ-κ₁)) ≤ d) :
    κ*S/(2*ℓ) ≤ κ*(κ-κ₁)*d/ℓ^2 := by
  have h := (div_le_iff₀ (show 0 < 2*(κ-κ₁) by linarith)).mp hd
  apply (div_le_div_iff₀ (show 0 < 2*ℓ by positivity) (sq_pos_of_pos hl)).2
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hk hl.le)]

end TriplePointC.OuterWing
