import TriplePointCFanStrength
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace TriplePointC.Profile

def momentumFlux (c : Plane) (q : State) : Plane :=
  (q.1^2/2-c.1*q.1,q.2-c.2*q.1)

def constraintFlux (q : State) : Plane := (q.2,-q.1)

def entropyFlux (c : Plane) (q : State) : Plane :=
  (q.1^3/3-q.2^2/2-c.1*q.1^2/2,q.1*q.2-c.2*q.1^2/2)

def normalJump (c : Plane) (e b : ℝ) (F : State → Plane) (L R : State) : ℝ :=
  b*((F R).1-(F L).1)+(e+b*c.2/2)*((F R).2-(F L).2)

/-- All three jumps use exactly the two components in the weak tests and
    the normal pointing from Y<b t to Y>b t. -/
theorem shock_physical_fluxes {c : Plane} {e b : ℝ} {L R : State}
    (h : Shock c e b L R) :
    normalJump c e b (momentumFlux c) L R = 0 ∧
    normalJump c e b constraintFlux L R = 0 ∧
    normalJump c e b (entropyFlux c) L R = b*(R.1-L.1)^3/12 ∧
    normalJump c e b (entropyFlux c) L R < 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have he : normalJump c e b (entropyFlux c) L R = b*(R.1-L.1)^3/12 := by
    unfold normalJump entropyFlux
    dsimp only
    linear_combination (R.1+L.1)/2*h₁-(R.2+L.2)/2*h₂
  refine ⟨?_,?_,he,?_⟩
  · unfold normalJump momentumFlux
    dsimp only
    linear_combination h₁
  · unfold normalJump constraintFlux
    dsimp only
    linear_combination h₂
  · rw [he]
    have hd : R.1-L.1 ≠ 0 := fun hd => by simp [hd] at h₃
    nlinarith only [mul_neg_of_neg_of_pos h₃ (sq_pos_of_ne_zero hd)]

/-- Physical angular parameter in the fan sector, defined away from η=0. -/
def rayParameter (c : Plane) (e ξ η : ℝ) : ℝ := (-ξ-c.2/2*η)/(e*η)

/-- Classical physical divergence on the two coordinate slices, at one
    point in a smooth fan.  This formula directly uses the true fan state. -/
def fanDiv (F : State → Plane) (c : Plane) (e off ξ η : ℝ) : ℝ :=
  deriv (fun x => (F (fanState c e off (rayParameter c e x η))).1) ξ+
  deriv (fun y => (F (fanState c e off (rayParameter c e ξ y))).2) η

private theorem fan_chain {c : Plane} {e off ξ η : ℝ} {F : State → Plane}
    (hden : e*η ≠ 0) {X Y : ℝ}
    (hx : HasDerivAt (fun s => (F (fanState c e off s)).1) X (rayParameter c e ξ η))
    (hy : HasDerivAt (fun s => (F (fanState c e off s)).2) Y (rayParameter c e ξ η))
    (hcancel : X+(c.2/2+e*rayParameter c e ξ η)*Y=0) :
    fanDiv F c e off ξ η=0 := by
  let a := rayParameter c e ξ η
  have hξ : HasDerivAt (fun x => rayParameter c e x η) (-1/(e*η)) ξ := by
    unfold rayParameter
    convert (((hasDerivAt_id ξ).neg.sub_const _).div_const (e*η)) using 1 <;> ring
  have hη : HasDerivAt (fun y => rayParameter c e ξ y)
      ((-1/(e*η))*(c.2/2+e*a)) η := by
    unfold rayParameter
    convert (((hasDerivAt_const η (-ξ)).sub ((hasDerivAt_id η).const_mul (c.2/2))).div
      ((hasDerivAt_id η).const_mul e) hden) using 1
    dsimp [a,rayParameter]
    field_simp
    ring
  unfold fanDiv
  have hx' := (hx.comp ξ hξ).deriv
  have hy' := (hy.comp η hη).deriv
  simp only [Function.comp_def] at hx' hy'
  rw [hx',hy']
  change _=0
  change X+(c.2/2+e*a)*Y=0 at hcancel
  linear_combination (-1/(e*η))*hcancel

theorem fan_physical_divergences (c : Plane) {e : ℝ} (off ξ η : ℝ)
    (he : e=1 ∨ e= -1) (hη : η ≠ 0) :
    fanDiv (momentumFlux c) c e off ξ η=0 ∧ fanDiv constraintFlux c e off ξ η=0 ∧
    fanDiv (entropyFlux c) c e off ξ η=0 := by
  let a := rayParameter c e ξ η
  let U := fun s : ℝ => sonicValue c-s^2
  let V := fun s : ℝ => c.2/2*(U s)-2*e*s^3/3+off
  let m := c.2/2+e*a
  let d := -2*a
  have hd : e*η ≠ 0 := mul_ne_zero (by rcases he with H | H <;> rw [H] <;> norm_num) hη
  have hU : HasDerivAt U d a := by
    convert (hasDerivAt_const a (sonicValue c)).sub ((hasDerivAt_id a).pow 2) using 1
    dsimp [U,d]
    ring
  have hV : HasDerivAt V (m*d) a := by
    convert (((hU.const_mul (c.2/2)).sub
      ((((hasDerivAt_id a).pow 3).const_mul (2*e)).div_const 3)).add_const off) using 1
    dsimp [V,m,d]
    ring
  have hs : U a-c.1+m^2-c.2*m=0 := by
    dsimp [U,sonicValue,m]
    rcases he with H | H <;> rw [H] <;> ring
  refine ⟨?_,?_,?_⟩
  · apply fan_chain hd (((hU.pow 2).div_const 2).sub (hU.const_mul c.1))
      (hV.sub (hU.const_mul c.2))
    change _+m*_=0
    linear_combination d*hs
  · apply fan_chain hd hV hU.neg
    change _+m*_=0
    ring
  · apply fan_chain hd (((((hU.pow 3).div_const 3).sub ((hV.pow 2).div_const 2)).sub
      (((hU.pow 2).const_mul c.1).div_const 2)))
      ((hU.mul hV).sub (((hU.pow 2).const_mul c.2).div_const 2))
    change _+m*_=0
    linear_combination (U a)*d*hs

open MeasureTheory
open scoped ContDiff

def fluxPairing (F : State → Plane) (g : Plane → State) (φ : Plane → ℝ) : ℝ :=
  ∫ z, (F (g z)).1*fderiv ℝ φ z (1,0)+(F (g z)).2*fderiv ℝ φ z (0,1) ∂planeMeasure

/-- It suffices to prove a Green formula against the three physical fluxes.
    The weights are the three oriented ray integrals of a test function;
    the hypothesis leaves the geometric integration step explicit. -/
theorem weakEntropy_of_ray_pairings {c : Plane} (a : Configuration c)
    (green : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ s t z : ℝ, ((∀ p,0 ≤ φ p) → 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ z) ∧
      ∀ F : State → Plane, F=momentumFlux c ∨ F=constraintFlux ∨ F=entropyFlux c →
        fluxPairing F a.value φ =
          -(s*normalJump c a.e a.b12 F a.q1 a.q2+
          t*normalJump c a.e a.b23 F a.q2 a.q3+
          z*normalJump c a.e a.b14 F a.q1 a.q4)) : WeakEntropy c a.value := by
  intro φ hφ hcomp
  obtain ⟨s,t,z,hpos,hg⟩ := green φ hφ hcomp
  have h₁ := shock_physical_fluxes a.jump12
  have h₂ := shock_physical_fluxes a.jump23
  have h₃ := shock_physical_fluxes a.jump14
  have hm := hg (momentumFlux c) (Or.inl rfl)
  have hk := hg constraintFlux (Or.inr (Or.inl rfl))
  have he := hg (entropyFlux c) (Or.inr (Or.inr rfl))
  rw [h₁.1,h₂.1,h₃.1] at hm
  rw [h₁.2.1,h₂.2.1,h₃.2.1] at hk
  simp only [mul_zero,add_zero,neg_zero] at hm hk
  refine ⟨hm,?_,?_⟩
  · change (∫ z, (a.value z).2*fderiv ℝ φ z (1,0)-
      (a.value z).1*fderiv ℝ φ z (0,1) ∂planeMeasure)=0
    simpa only [fluxPairing,constraintFlux,neg_mul,sub_eq_add_neg] using hk
  · intro hp
    change 0 ≤ fluxPairing (entropyFlux c) a.value φ
    rw [he]
    obtain ⟨hs,ht,hz⟩ := hpos hp
    exact neg_nonneg.mpr (add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hs h₁.2.2.2.le)
      (mul_nonpos_of_nonneg_of_nonpos ht h₂.2.2.2.le))
      (mul_nonpos_of_nonneg_of_nonpos hz h₃.2.2.2.le))

end TriplePointC.Profile
