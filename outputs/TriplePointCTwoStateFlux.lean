import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The three normal fluxes are ordered in time, longitudinal, transverse
    coordinates. Only gradients in the original spatial variables enter curl. -/
namespace TriplePointC.TwoStateFlux
noncomputable section

def curl (u v x y : ℝ) := v*x-u*y
def momentum (u v a b t x y : ℝ) :=
  u*t+(u^2/2-a*u)*x+(v-b*u)*y
def entropy (u v a b t x y : ℝ) :=
  u^2/2*t+(u^3/3-v^2/2-a*u^2/2)*x+(u*v-b*u^2/2)*y

/-- Removing the averaged momentum and curl from the entropy jump
    isolates precisely its longitudinal cubic remainder. -/
theorem entropy_jump_remainder (u v U V a b t x y : ℝ) :
    (entropy U V a b t x y-entropy u v a b t x y)
      - (U+u)/2*(momentum U V a b t x y-momentum u v a b t x y)
      + (V+v)/2*(curl U V x y-curl u v x y) = (U-u)^3/12*x := by
  unfold entropy momentum curl
  ring

/-- Microscopic oscillations between two states with different longitudinal
    velocities have no nonzero frequency annihilated by all three symbols. -/
theorem common_zero {u v U V a b t x y : ℝ} (hu : U ≠ u)
    (hc : curl U V x y = curl u v x y)
    (hm : momentum U V a b t x y = momentum u v a b t x y)
    (he : entropy U V a b t x y = entropy u v a b t x y) :
    t=0 ∧ x=0 ∧ y=0 := by
  have h := entropy_jump_remainder u v U V a b t x y
  rw [hc, hm, he] at h
  have hx : x=0 := by
    have hz : (U-u)^3*x=0 := by linarith only [h]
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hu))
  subst x
  unfold curl at hc
  have hy : y=0 := (mul_eq_zero.mp (show (U-u)*y=0 by linarith [hc])).resolve_left
    (sub_ne_zero.mpr hu)
  subst y
  unfold momentum at hm
  have ht : t=0 := (mul_eq_zero.mp (show (U-u)*t=0 by linarith [hm])).resolve_left
    (sub_ne_zero.mpr hu)
  exact ⟨ht,rfl,rfl⟩

theorem equal_longitudinal_pure_time (u v V a b t : ℝ) :
    curl u V 0 0 = curl u v 0 0 ∧
    momentum u V a b t 0 0 = momentum u v a b t 0 0 ∧
    entropy u V a b t 0 0 = entropy u v a b t 0 0 := by
  simp [curl,momentum,entropy]

/-- Normalized plane normal selected by both conservation equations. -/
theorem compression_normal {u v U V : ℝ} (hu : U ≠ u) (a b : ℝ) :
    let k := (V-v)/(U-u)
    let t := a-(U+u)/2-k^2+b*k
    curl U V 1 k = curl u v 1 k ∧
    momentum U V a b t 1 k = momentum u v a b t 1 k ∧
    entropy U V a b t 1 k-entropy u v a b t 1 k=(U-u)^3/12 := by
  dsimp only
  have h : U-u ≠ 0 := sub_ne_zero.mpr hu
  constructor
  · unfold curl
    field_simp
    ring
  constructor
  · unfold momentum
    field_simp
    ring
  · unfold entropy
    field_simp
    ring

end
end TriplePointC.TwoStateFlux
