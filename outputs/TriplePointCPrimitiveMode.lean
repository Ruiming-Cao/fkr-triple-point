import TriplePointCLogisticMomentum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace TriplePointC.PrimitiveMode
open MeasureTheory Filter
open scoped Topology

/-- Real and imaginary parts of a transverse Fourier mode of the longitudinal
    primitive, with temporal frequency σ+iτ and transverse frequency κ. -/
structure Mode (κ σ τ ν : ℝ) where
  a : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  da : Differentiable ℝ a
  du : Differentiable ℝ u
  dv : Differentiable ℝ v
  ddu : Differentiable ℝ (deriv u)
  ddv : Differentiable ℝ (deriv v)
  dp : ∀ x, HasDerivAt p (-κ^2*u x) x
  dq : ∀ x, HasDerivAt q (-κ^2*v x) x
  realEq : ∀ x, σ*u x-τ*v x+a x*deriv u x-ν*deriv (deriv u) x+p x=0
  imagEq : ∀ x, σ*v x+τ*u x+a x*deriv v x-ν*deriv (deriv v) x+q x=0

variable {κ σ τ ν : ℝ}

def mass (m : Mode κ σ τ ν) (x : ℝ) := (m.u x)^2+(m.v x)^2

def gradient (m : Mode κ σ τ ν) (x : ℝ) := (deriv m.u x)^2+(deriv m.v x)^2

def flux (m : Mode κ σ τ ν) (x : ℝ) :=
  m.a x*mass m x/2-ν*(m.u x*deriv m.u x+m.v x*deriv m.v x)-
    ((m.p x)^2+(m.q x)^2)/(2*κ^2)

theorem flux_derivative (m : Mode κ σ τ ν) (hk : κ ≠ 0) (x : ℝ) :
    HasDerivAt (flux m) ((deriv m.a x/2-σ)*mass m x-ν*gradient m x) x := by
  have hu := (m.du x).hasDerivAt
  have hv := (m.dv x).hasDerivAt
  have hw := (hu.pow 2).add (hv.pow 2)
  have hf := ((hu.mul (m.ddu x).hasDerivAt).add (hv.mul (m.ddv x).hasDerivAt)).const_mul ν
  have hp : HasDerivAt (fun t => (m.p t^2+m.q t^2)/(2*κ^2))
      (-(m.p x*m.u x+m.q x*m.v x)) x := by
    convert (((m.dp x).pow 2).add ((m.dq x).pow 2)).div_const (2*κ^2) using 1
    field_simp [hk]; ring
  convert (((((m.da x).hasDerivAt.mul hw).div_const 2).sub hf).sub hp) using 1
  dsimp [mass,gradient]
  linear_combination -(m.u x)*(m.realEq x) - (m.v x)*(m.imagEq x)

/-- An exact finite-interval integral, including the nonlocal normal flux on each end. -/
theorem interval_balance (m : Mode κ σ τ ν) (hk : κ ≠ 0) (hc : Continuous (deriv m.a))
    (l r : ℝ) :
    (∫ x in l..r, ν*gradient m x+(σ-deriv m.a x/2)*mass m x)=flux m l-flux m r := by
  have hd (x : ℝ) : HasDerivAt (fun t => -flux m t)
      (ν*gradient m x+(σ-deriv m.a x/2)*mass m x) x := by
    convert (flux_derivative m hk x).neg using 1
    ring
  have cc : Continuous (fun x => ν*gradient m x+(σ-deriv m.a x/2)*mass m x) :=
    (continuous_const.mul ((m.ddu.continuous.pow 2).add (m.ddv.continuous.pow 2))).add
      ((continuous_const.sub (hc.div_const 2)).mul ((m.du.continuous.pow 2).add (m.dv.continuous.pow 2)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (cc.intervalIntegrable l r)]
  ring

/-- Equal finite flux limits at both infinities force pointwise vanishing
    wherever σ−a'/2 is positive. This includes every growing mode when a'≤0. -/
theorem vanishing_mode (m : Mode κ σ τ ν) (hk : κ ≠ 0) (hν : 0 ≤ ν)
    (hσ : 0 ≤ σ) (hc : ∀ x, deriv m.a x ≤ 0) {b : ℝ}
    (left : Tendsto (flux m) atBot (𝓝 b)) (right : Tendsto (flux m) atTop (𝓝 b))
    (x : ℝ) (strict : deriv m.a x/2 < σ) : m.u x=0 ∧ m.v x=0 := by
  have grad (t : ℝ) : 0 ≤ gradient m t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have pos (t : ℝ) : 0 ≤ mass m t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have anti : Antitone (flux m) := by
    apply antitone_of_deriv_nonpos (fun t => (flux_derivative m hk t).differentiableAt)
    intro t
    rw [(flux_derivative m hk t).deriv]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc t,hσ]) (pos t)).trans
      (mul_nonneg hν (grad t)))
  have eq (t : ℝ) : flux m t = b := by
    apply le_antisymm (ge_of_tendsto left ((eventually_le_atBot t).mono (fun _ ht => anti ht)))
    exact le_of_tendsto right ((eventually_ge_atTop t).mono (fun _ ht => anti ht))
  have hz := (flux_derivative m hk x).deriv
  rw [show flux m = fun _ => b from funext eq,deriv_const] at hz
  have hm : mass m x=0 := by
    by_contra h
    linarith only [hz,mul_neg_of_neg_of_pos (sub_neg.mpr strict) (lt_of_le_of_ne (pos x) (Ne.symm h)),
      mul_nonneg hν (grad x)]
  dsimp [mass] at hm
  exact ⟨by nlinarith only [hm,sq_nonneg (m.v x),sq_nonneg (m.u x)],
    by nlinarith only [hm,sq_nonneg (m.u x),sq_nonneg (m.v x)]⟩

/-- A genuine decreasing logistic velocity has a'<0 at every finite point,
    so this specialization also covers purely imaginary temporal frequencies. -/
theorem logistic_nonzero_frequency (m : Mode κ σ τ ν) (hk : κ ≠ 0) (hν : 0 ≤ ν)
    (hσ : 0 ≤ σ) (L J δ shift : ℝ) (hJ : 0<J) (hδ : 0<δ)
    (ha : m.a = fun x => LogisticMomentum.velocity L J δ x-shift) {b : ℝ}
    (left : Tendsto (flux m) atBot (𝓝 b)) (right : Tendsto (flux m) atTop (𝓝 b)) :
    ∀ x, m.u x=0 ∧ m.v x=0 := by
  have neg (x : ℝ) : deriv m.a x < 0 := by
    rw [ha,((LogisticMomentum.velocity_jet L J δ x).sub_const shift).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hJ hδ))
      (TriplePoint.moving_logistic_derivatives (x/δ)).2.2.1
  exact fun x => vanishing_mode m hk hν hσ (fun t => (neg t).le) left right x
    (by linarith only [neg x,hσ])

end TriplePointC.PrimitiveMode
