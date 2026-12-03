import TriplePointCFanStrength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.Profile.IncomingSideReadout

/-- Coordinates with physical transverse coordinate `y` and incoming time `T<0`. -/
def point (c : Plane) (T y : ℝ) : Plane := (-T-c.2/2*y,y)

def longitudinal {c : Plane} (A : Configuration c) (T y : ℝ) : ℝ :=
  (A.value (point c T y)).1

theorem step_values {c : Plane} (A : Configuration c) {T s : ℝ} (hT : T<0) :
    longitudinal A T (A.e*s) = if s<A.b12*T then A.q1.1 else if s<A.b23*T then A.q2.1 else A.q3.1 := by
  have h₁ : -(-T-c.2/2*(A.e*s))-c.2/2*(A.e*s)=T := by ring
  have h₂ : A.e*(A.e*s)=s := by rcases A.orientation with he|he <;> rw [he] <;> ring
  unfold longitudinal point Configuration.value
  dsimp only
  rw [h₁,h₂,if_pos hT]
  split <;> simp_all
  split <;> rfl

private theorem jump_order {c : Plane} (A : Configuration c) : A.q1.1<A.q2.1 ∧ A.q2.1<A.q3.1 := by
  exact ⟨by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos A.lax12.1.le (sub_nonpos.mpr hn))) A.jump12.2.2, by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos A.lax23.1.le (sub_nonpos.mpr hn))) A.jump23.2.2⟩

private theorem mirror_eq {c : Plane} (A : Configuration c) (T s : ℝ) :
    A.e*(longitudinal A T s-longitudinal A T (-s)) =
    longitudinal A T (A.e*s)-longitudinal A T (A.e*(-s)) := by
  rcases A.orientation with he|he <;> rw [he] <;> simp

/-- Fixed physical mirror comparison on the whole incoming half-plane. -/
theorem mirror_nonnegative {c : Plane} (A : Configuration c) {T s : ℝ} (hT : T<0) (hs : 0≤s) :
    0 ≤ A.e*(longitudinal A T s-longitudinal A T (-s)) := by
  rw [mirror_eq,step_values A hT,step_values A hT]
  have h := mul_pos_of_neg_of_neg A.lax12.1 hT
  rw [if_pos (show -s < A.b12*T by linarith)]
  obtain ⟨h12,h23⟩ := jump_order A
  split
  · simp
  · split <;> linarith

/-- A subset of a fixed physical observation window where the full incoming jump is visible. -/
theorem strict_rectangle {c : Plane} (A : Configuration c) :
    ∃ τ ∈ Set.Ioo (-1:ℝ) 0, ∀ T ∈ Set.Ioo τ 0, ∀ s ∈ Set.Ioo (1/2:ℝ) 1,
      A.e*(longitudinal A T s-longitudinal A T (-s))=A.q3.1-A.q1.1 ∧ 0<A.q3.1-A.q1.1 := by
  let τ := -(1/(4-4*A.b23))
  have h23 := A.lax23.1
  have hd : 0 < 4-4*A.b23 := by linarith
  have hq : 0 < 1/(4-4*A.b23) := by positivity
  have hτ : -1 < τ := by dsimp [τ]; have := (div_lt_one hd).mpr (show 1 < 4-4*A.b23 by linarith); linarith
  refine ⟨τ,⟨hτ,neg_lt_zero.mpr hq⟩,?_⟩
  intro T hT s hs
  have hsmall : A.b23*τ<1/2 := by
    calc
      A.b23*τ = -A.b23/(4-4*A.b23) := by dsimp [τ]; ring
      _ < 1/2 := (div_lt_iff₀ hd).mpr (by linarith)
  have hb := mul_lt_mul_of_neg_left hT.1 h23
  have hord := mul_lt_mul_of_neg_right A.incomingOrder hT.2
  have hp := mul_pos_of_neg_of_neg A.lax12.1 hT.2
  have hls : -s<A.b12*T := by linarith [hs.1]
  have hs2 : ¬s<A.b23*T := not_lt.mpr ((hb.trans (hsmall.trans hs.1)).le)
  have hs1 : ¬s<A.b12*T := not_lt.mpr (hord.le.trans (not_lt.mp hs2))
  rw [mirror_eq,step_values A hT.2,step_values A hT.2,if_neg hs1,if_neg hs2,if_pos hls]
  exact ⟨rfl,sub_pos.mpr ((jump_order A).1.trans (jump_order A).2)⟩

/-- Pairing with two step increments; integrating the radial coordinate over the
unit triangle contributes `1/2`. The physical mirror difference has orientation `e`. -/
def angularPair (e d₁ d₂ s₁ s₂ : ℝ) (w : ℝ → ℝ) : ℝ :=
  e/2 * (d₁ * (∫ θ in s₁..1, w θ) + d₂ * (∫ θ in s₂..1, w θ))

theorem angularPair_primitive (e d₁ d₂ s₁ s₂ : ℝ) (F : ℝ → ℝ)
    (hF : ContDiff ℝ 1 F) (h1 : F 1 = 0) :
    angularPair e d₁ d₂ s₁ s₂ (fun θ => -2 * deriv F θ) = e*(d₁*F s₁+d₂*F s₂) := by
  have h (s : ℝ) : (∫ θ in s..1, -2 * deriv F θ) = 2 * F s := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hF.differentiable le_rfl x).hasDerivAt)
      ((hF.continuous_deriv le_rfl).intervalIntegrable s 1), h1]; ring
  unfold angularPair
  rw [h,h]; ring

/-- The fixed polynomial weights extract moments of two signed atoms, including
the zeroth moment. No lower bound on the separation of the atoms is needed. -/
theorem angularPair_moment (e d₁ d₂ s₁ s₂ : ℝ) (j : ℕ) :
    angularPair e d₁ d₂ s₁ s₂ (fun θ => -2 * deriv (fun x : ℝ => x^(j+1)*(1-x)) θ) =
      (e*d₁*s₁*(1-s₁))*s₁^j + (e*d₂*s₂*(1-s₂))*s₂^j := by
  have hF : ContDiff ℝ 1 (fun x : ℝ => x^(j+1)*(1-x)) :=
    (contDiff_id.pow (j+1)).mul (contDiff_const.sub contDiff_id)
  rw [angularPair_primitive e d₁ d₂ s₁ s₂ (fun x : ℝ => x^(j+1)*(1-x)) hF (by simp)]
  simp only [pow_succ]; ring

end TriplePointC.Profile.IncomingSideReadout
