import TriplePointCModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC.ProgressFan
open Set

/-- Differentiating along a shock removes the common tangential derivative
    when the row law is λ_x=−R. -/
theorem progress_jump (Gi Gj Ri Rj k : ℝ) (h : Gi-k*Ri=Gj-k*Rj) :
    Gj-Gi=k*(Rj-Ri) := by linarith only [h]

/-- Opposite incoming slopes, and outgoing slope −b. The sign corresponds to
    δ=−η>0 and the comparison of the fourth edge against the third edge. -/
theorem edge_excess (κ b K₃ K₄ R₁ R₂ R₃ R₄ G₁ G₂ G₃ G₄ : ℝ)
    (h12 : G₂-G₁= -κ*(R₂-R₁)) (h23 : G₃-G₂=κ*(R₃-R₂))
    (h14 : G₄-G₁= -b*(R₄-R₁)) :
    (G₃-G₄+K₄*R₄-K₃*R₃)-(K₄-K₃)*R₃ =
      κ*(R₃-2*R₂+R₁)+b*(R₄-R₁)-K₄*(R₃-R₄) := by
  linear_combination h12+h23-h14

/-- The rate prefactor is strictly positive by its defining normalization. -/
theorem normalization_pos : 0 < rateConstant := by
  unfold rateConstant
  apply intervalIntegral.integral_pos (by norm_num)
  · apply ContinuousOn.div
    · unfold temperature zndH
      fun_prop
    · fun_prop
    · intro x hx
      have := hx.2
      linarith
  · intro x hx
    exact div_nonneg (Real.exp_pos _).le (by linarith [hx.2])
  · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
    simp [Real.exp_pos]

/-- The hard gate stays open under a nonnegative longitudinal shift. -/
theorem active_rate_shift (u l a : ℝ) (ht : 1 ≤ temperature u l) (ha : 0 ≤ a) :
    rate (u+a) l=rate u l*Real.exp (activation*Real.sqrt heatRelease*a) := by
  have hadd : temperature (u+a) l=temperature u l+Real.sqrt heatRelease*a := by
    unfold temperature
    ring
  have ht' : 1 ≤ temperature (u+a) l := by rw [hadd]; linarith [mul_nonneg (Real.sqrt_nonneg heatRelease) ha]
  rw [rate,if_pos ht',rate,if_pos ht]
  simp only [hadd,mul_add,Real.exp_add,mul_assoc]

/-- The high-end rate bounds the Lipschitz cost across the active strip.
    The bound follows from the tangent line to exp at zero. -/
theorem active_rate_loss (u l a : ℝ) (hl : l ≤ 1) (ht : 1 ≤ temperature u l) (ha : 0 ≤ a) :
    rate (u+a) l-rate u l ≤ rate (u+a) l*(activation*Real.sqrt heatRelease)*a := by
  let B := activation*Real.sqrt heatRelease*a
  have hshift : rate (u+a) l=rate u l*Real.exp B := active_rate_shift u l a ht ha
  have hr : 0 ≤ rate (u+a) l := by
    rw [hshift,rate,if_pos ht]
    exact mul_nonneg (mul_nonneg (mul_nonneg normalization_pos.le (sub_nonneg.mpr hl))
      (Real.exp_pos _).le) (Real.exp_pos _).le
  have undo : rate (u+a) l*Real.exp (-B)=rate u l := by
    rw [hshift,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have tangent := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-B)) hr
  rw [undo] at tangent
  dsimp [B] at tangent
  linarith only [show rate (u+a) l*(-(activation*Real.sqrt heatRelease*a)+1) =
    rate (u+a) l-rate (u+a) l*(activation*Real.sqrt heatRelease)*a by ring,tangent]

/-- Exact strictly positive second difference for three equally spaced
    active states, including the actual model prefactor and threshold. -/
theorem strict_rate_second_difference (u l A : ℝ) (hl : l < 1)
    (ht : 1 ≤ temperature u l) (ha : 0 < A) :
    0 < rate (u+A+A) l-2*rate (u+A) l+rate u l := by
  have ht' : 1 ≤ temperature (u+A) l := by
    unfold temperature at ht ⊢
    nlinarith [mul_nonneg (Real.sqrt_nonneg heatRelease) ha.le]
  have hs := active_rate_shift (u+A) l A ht' ha.le
  have h0 := active_rate_shift u l A ht ha.le
  have hc : 0 < activation*Real.sqrt heatRelease*A := by
    apply mul_pos _ ha
    exact mul_pos (by norm_num [activation]) (Real.sqrt_pos.2 (by norm_num [heatRelease]))
  have hr : 0 < rate u l := by
    rw [rate,if_pos ht]
    exact mul_pos (mul_pos normalization_pos (by linarith)) (Real.exp_pos _)
  rw [hs,h0]
  have hp := mul_pos hr (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)))
  linarith only [show rate u l*Real.exp (activation*Real.sqrt heatRelease*A)*Real.exp
      (activation*Real.sqrt heatRelease*A)-2*(rate u l*Real.exp (activation*Real.sqrt heatRelease*A))
      +rate u l = rate u l*(Real.exp (activation*Real.sqrt heatRelease*A)-1)^2 by ring, hp]

/-- The RMS shock law and the lower bound on the fan's velocity integral
    suffice to control its lost strip without assuming an asymptotic series. -/
theorem geometric_loss (P κ b δ K₃ K₄ : ℝ) (hp : 0 < P) (hk : 0 < κ)
    (hsmall : 4*κ ≤ P) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (h3 : P ≤ K₃) (h4 : K₄ ≤ 3*P)
    (hmatch : K₃*δ ≤ 8*κ*P*b)
    (hrms : b*(2*P+b)=κ^2+δ/2) :
    b*P ≤ κ^2 ∧ K₄*δ ≤ 24*κ^3 := by
  have low := mul_le_mul_of_nonneg_right h3 hδ
  have hd : δ ≤ 8*κ*b := by
    apply le_of_mul_le_mul_left (a:=P) _ hp
    calc P*δ ≤ K₃*δ := low
         _ ≤ 8*κ*P*b := hmatch
         _ = P*(8*κ*b) := by ring
  have hbp : b*P ≤ κ^2 := by
    nlinarith only [hd,hrms,mul_nonneg (sub_nonneg.mpr hsmall) hb,sq_nonneg b]
  refine ⟨hbp,?_⟩
  have h41 := mul_le_mul_of_nonneg_right h4 hδ
  have h42 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*P by linarith)
  have h43 := mul_le_mul_of_nonneg_left hbp (show 0 ≤ 24*κ by linarith)
  nlinarith only [h41,h42,h43]

/-- A strict incompatibility certificate with an upper budget R₃ times
    fan width, conditional on the stated trace and angular bounds. -/
theorem exceeds_upper_budget (κ b δ M K₃ K₄ R₁ R₂ R₃ R₄ G₁ G₂ G₃ G₄ : ℝ)
    (hk : 0 < κ) (hb : 0 ≤ b) (hM : 0 ≤ M) (h4 : 0 ≤ K₄) (hmono : R₁ ≤ R₄)
    (hlip : R₃-R₄ ≤ M*δ) (hgeo : K₄*δ ≤ 24*κ^3)
    (hgap : 24*M*κ^2 < R₃-2*R₂+R₁)
    (h12 : G₂-G₁= -κ*(R₂-R₁)) (h23 : G₃-G₂=κ*(R₃-R₂))
    (h14 : G₄-G₁= -b*(R₄-R₁)) :
    (K₄-K₃)*R₃ < G₃-G₄+K₄*R₄-K₃*R₃ := by
  have he := edge_excess κ b K₃ K₄ R₁ R₂ R₃ R₄ G₁ G₂ G₃ G₄ h12 h23 h14
  have h₁ := mul_le_mul_of_nonneg_left hlip h4
  have h₂ := mul_le_mul_of_nonneg_left hgeo hM
  have h₃ := mul_lt_mul_of_pos_left hgap hk
  nlinarith only [he,h₁,h₂,h₃,mul_nonneg hb (sub_nonneg.mpr hmono)]

end TriplePointC.ProgressFan
