import TriplePointC
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.RowMerger
open Set

/-- Value of a Burgers branch seeded by the affine function
    -a*A+a^2/2. The three relevant labels have a=-l,0,l. -/
def branch (a s X : ℝ) : ℝ := -a*X+(1-s)*a^2/2

theorem action_gap (a s X A : ℝ) (hs : 0 < s) :
    -a*A+a^2/2+(X-A)^2/(2*s) - branch a s X =
      (A-(X+s*a))^2/(2*s) := by
  unfold branch
  field_simp
  ring

theorem unique_start (a s X A : ℝ) (hs : 0 < s) :
    -a*A+a^2/2+(X-A)^2/(2*s) = branch a s X ↔ A=X+s*a := by
  rw [← sub_eq_zero, action_gap _ _ _ _ hs, div_eq_zero_iff]
  simp [hs.ne',sub_eq_zero]

/-- Strict separation of the two interface speed cones turns a single
    equal-value event into a time interval on each side with opposite ordering. -/
theorem crossing_order (l v τ t : ℝ) (hsmall : v < l/2)
    (left right : ℝ → ℝ) (meet : left τ = right τ)
    (hL : |left t-left τ - l/2*(t-τ)| ≤ v*|t-τ|)
    (hR : |right t-right τ + l/2*(t-τ)| ≤ v*|t-τ|) :
    (t < τ → left t < right t) ∧ (τ < t → right t < left t) := by
  obtain ⟨l₁,l₂⟩ := abs_le.mp hL
  obtain ⟨r₁,r₂⟩ := abs_le.mp hR
  constructor
  · intro h
    rw [abs_of_neg (sub_neg.mpr h)] at l₂ r₁
    nlinarith only [l₂,r₁,meet,mul_pos (sub_pos.mpr hsmall) (sub_pos.mpr h)]
  · intro h
    rw [abs_of_pos (sub_pos.mpr h)] at l₁ r₂
    nlinarith only [l₁,r₂,meet,mul_pos (sub_pos.mpr hsmall) (sub_pos.mpr h)]

/-- A continuous pair of ordered-speed interfaces whose relative position
    changes sign must meet within the time window. -/
theorem meet_of_end_order {a b : ℝ} {left right : ℝ → ℝ}
    (hab : a ≤ b) (hl : ContinuousOn left (Icc a b)) (hr : ContinuousOn right (Icc a b))
    (ha : left a < right a) (hb : right b < left b) :
    ∃ t ∈ Ioo a b, left t = right t := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab (hl.sub hr)
    (show (0:ℝ) ∈ Icc (left a - right a) (left b - right b) from
      ⟨(sub_neg.mpr ha).le,(sub_pos.mpr hb).le⟩)
  change left t-right t=0 at hz
  have eqv := sub_eq_zero.mp hz
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩, eqv⟩
  · rintro rfl
    exact ha.ne eqv
  · rintro rfl
    exact hb.ne eqv.symm

/-- The action of an arbitrary smooth path perturbation ending at zero.
    The linear endpoint term cancels the kinetic cross term exactly. -/
theorem perturbed_path_action (h a s X : ℝ) (ζ g : ℝ → ℝ)
    (hend : ζ s=0) (hd : ∀ q ∈ uIcc 0 s, HasDerivAt ζ (g q) q)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 s)
    (hg2 : IntervalIntegrable (fun q => (g q)^2) MeasureTheory.volume 0 s) :
    let γ := fun q => X+h*a*(s-q)+ζ q;
    -h*a*(γ 0)+h*a^2/2+(∫ q in (0:ℝ)..s, (deriv γ q)^2/2) =
      -h*a*X+h*(1-s*h)*a^2/2+(∫ q in (0:ℝ)..s, (g q)^2)/2 := by
  dsimp only
  have path (q : ℝ) (hq : q ∈ uIcc 0 s) :
      HasDerivAt (fun q => X+h*a*(s-q)+ζ q) (-h*a+g q) q := by
    convert ((((hasDerivAt_const q s).sub (hasDerivAt_id q)).const_mul (h*a)).const_add X).add
      (hd q hq) using 1
    ring
  have hk : (∫ q in (0:ℝ)..s, (deriv (fun q => X+h*a*(s-q)+ζ q) q)^2/2) =
      ∫ q in (0:ℝ)..s, ((h*a)^2/2 + (-h*a)*g q) + (1/2:ℝ)*(g q)^2 := by
    apply intervalIntegral.integral_congr
    intro q hq
    dsimp only
    rw [(path q hq).deriv]
    ring
  have hconst : IntervalIntegrable (fun _ : ℝ => (h*a)^2/2) MeasureTheory.volume 0 s :=
    intervalIntegrable_const
  rw [hk,intervalIntegral.integral_add (hconst.add (hg.const_mul _)) (hg2.const_mul _),
    intervalIntegral.integral_add hconst (hg.const_mul _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg,
    hend,smul_eq_mul]
  ring

/-- Exact simultaneous value-matching coordinates, with independent additive
    errors in all three branches. -/
theorem triple_value_coordinates (h l s X em e₀ ep : ℝ) (hh : h ≠ 0) (hl : l ≠ 0)
    (left : -h*(-l)*X+h*(1-s*h)*(-l)^2/2+em=e₀)
    (right : -h*l*X+h*(1-s*h)*l^2/2+ep=e₀) :
    s=1/h+(em+ep-2*e₀)/(h^2*l^2) ∧ X=(ep-em)/(2*h*l) := by
  constructor
  · rw [← sub_eq_iff_eq_add']
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hh) (pow_ne_zero 2 hl))).2
    field_simp [hh]
    linear_combination -h*(left+right)
  · apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hh) hl)).2
    linear_combination left-right

end TriplePointC.RowMerger
