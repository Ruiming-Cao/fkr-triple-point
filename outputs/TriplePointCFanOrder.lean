import TriplePointCProfile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

noncomputable section
namespace TriplePointC.FanOrder
open Set MeasureTheory Filter

/-- The canonical fan has precisely this quadratic longitudinal slope profile
    in the physical ratio z=ξ/η for either allowed orientation. -/
theorem fan_longitudinal (cx cy e off z : ℝ) (he : e^2=1) :
    (Profile.fanState (cx,cy) e off (-e*(z+cy/2))).1=cx-cy*z-z^2 := by
  unfold Profile.fanState Profile.sonicValue
  dsimp only
  linear_combination -(z+cy/2)^2*he

/-- The two derivatives of a homogeneous correction of positive integer order.
    The exponent is represented as m+1 to avoid loss at the first order. -/
theorem homogeneous_partials (m : ℕ) {ξ η dp : ℝ} {P : ℝ → ℝ} (hη : η ≠ 0)
    (hp : HasDerivAt P dp (ξ/η)) :
    HasDerivAt (fun X => η^(m+1)*P (X/η)) (η^m*dp) ξ ∧
    HasDerivAt (fun Y => Y^(m+1)*P (ξ/Y))
      (η^m*(((m:ℝ)+1)*P (ξ/η)-(ξ/η)*dp)) η := by
  constructor
  · convert (hp.comp ξ ((hasDerivAt_id ξ).div_const η)).const_mul (η^(m+1)) using 1
    rw [pow_succ]
    field_simp
    ring
  · convert ((hasDerivAt_id η).pow (m+1)).mul (hp.comp η ((hasDerivAt_const η ξ).div (hasDerivAt_id η) hη)) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq, zero_mul, one_mul, zero_sub,
      mul_one, Function.comp_apply, pow_succ η m]
    field_simp
    ring

/-- Substituting curl into the momentum jet removes both differentiated
    unknowns because the quadratic background is characteristic. -/
theorem reduced_momentum (n cx cy z P Q dP dQ F : ℝ) (curl : dQ=n*P-z*dP) :
    (((cx-cy*z-z^2)-cx)*dP+(-cy-2*z)*P-cy*(n*P-z*dP)+n*Q-z*dQ=F) ↔
      n*Q=(n*(cy+z)+(cy+2*z))*P+F := by
  rw [curl]
  constructor <;> intro h <;> linear_combination h

private theorem coefficient_jet (n cy z : ℝ) :
    HasDerivAt (fun s => n*(cy+s)+(cy+2*s)) (n+2) z := by
  convert (((hasDerivAt_id z).const_add cy).const_mul n).add
    (((hasDerivAt_id z).const_mul 2).const_add cy) using 1
  ring

/-- Differentiate the actual scalar traces; the reduced momentum law must
    hold on a neighborhood before it can be differentiated. -/
theorem scalar_of_fields {P Q F : ℝ → ℝ} {n cy z dp df : ℝ}
    (hp : HasDerivAt P dp z) (hf : HasDerivAt F df z)
    (hq : HasDerivAt Q (n*P z-z*dp) z)
    (hred : (fun s => n*Q s) =ᶠ[nhds z] (fun s => (n*(cy+s)+(cy+2*s))*P s+F s)) :
    (n+1)*((cy+2*z)*dp+(2-n)*P z)= -df := by
  have lhs := hq.const_mul n
  have rhs := (((coefficient_jet n cy z).mul hp).add hf).congr_of_eventuallyEq hred
  have he := lhs.deriv.symm.trans rhs.deriv
  linear_combination -he

/-- Conversely the scalar ODE determines Q and its required curl derivative.
    No new integration constant for Q is introduced once momentum fixes Q. -/
theorem reconstructed_curl {P F : ℝ → ℝ} {n cy z dp df : ℝ} (hn : n ≠ 0)
    (hp : HasDerivAt P dp z) (hf : HasDerivAt F df z)
    (h : (n+1)*((cy+2*z)*dp+(2-n)*P z)= -df) :
    HasDerivAt (fun s => ((n*(cy+s)+(cy+2*s))*P s+F s)/n) (n*P z-z*dp) z := by
  convert ((((coefficient_jet n cy z).mul hp).add hf).div_const n) using 1
  apply (eq_div_iff hn).2
  linear_combination -h

/-- Lean's real logarithm is log|x| on nonzero reals. -/
def factor (n cy z : ℝ) := Real.exp ((2-n)/2*Real.log (cy+2*z))

theorem factor_jet {n cy z : ℝ} (hD : cy+2*z ≠ 0) :
    HasDerivAt (factor n cy) (factor n cy z*(2-n)/(cy+2*z)) z := by
  have hd := (Real.hasDerivAt_log hD).comp z (((hasDerivAt_id z).const_mul 2).const_add cy)
  convert (hd.const_mul ((2-n)/2)).exp using 1
  unfold factor
  dsimp
  field_simp

/-- Exact endpoint constraint over any nonsingular wedge sector, retaining
    the sign of D also on its negative branch. -/
theorem weighted_interval {P f : ℝ → ℝ} {n cy a b : ℝ} (hn : n+1 ≠ 0)
    (hD : ∀ z ∈ uIcc a b, cy+2*z ≠ 0)
    (hp : ∀ z ∈ uIcc a b, HasDerivAt P (deriv P z) z)
    (ode : ∀ z ∈ uIcc a b, (n+1)*((cy+2*z)*deriv P z+(2-n)*P z) = -f z)
    (hi : IntervalIntegrable (fun z => -(factor n cy z*f z)/((n+1)*(cy+2*z))) volume a b) :
    factor n cy b*P b-factor n cy a*P a =
      ∫ z in a..b, -(factor n cy z*f z)/((n+1)*(cy+2*z)) := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro z hz
  convert (factor_jet (n:=n) (hD z hz)).mul (hp z hz) using 1
  field_simp [hn,hD z hz]
  linear_combination -factor n cy z*(cy+2*z)*(ode z hz)

theorem sonic_second_order {cy z p dp df : ℝ} (hD : cy+2*z=0)
    (ode : (2+1)*((cy+2*z)*dp+(2-2)*p)= -df) : df=0 := by
  rw [hD] at ode
  linarith

/-- The coefficient of the adjustable squared outgoing slope is strictly
    negative for this ordering, so an arbitrary scalar first-order residual
    has exactly one cancelling correction. -/
theorem edge_adjustment (l r J residual : ℝ) (hl : l < 0) (hr : 0 < r)
    (hJ : 0 < J) (hj : J=2*(l^2-r^2)) :
    let B := (r-l)*(2-16*l^2/J)-4*l
    B=2*(r-l)^2/(r+l) ∧ B<0 ∧ ∃! δ : ℝ, residual+B*δ=0 := by
  let B := (r-l)*(2-16*l^2/J)-4*l
  have hrl : 0 < r-l := by linarith
  have hsum : r+l < 0 := by
    by_contra! hn
    nlinarith [mul_nonneg hrl.le hn]
  have he : B=2*(r-l)^2/(r+l) := by
    dsimp [B]
    field_simp [hJ.ne',hsum.ne]
    rw [hj]
    ring
  have hb : B<0 := he ▸ div_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_pos hrl)) hsum
  refine ⟨he,hb,-residual/B,?_,?_⟩
  · change residual+B*(-residual/B)=0
    field_simp [hb.ne]
    ring
  · intro y hy
    change residual+B*y=0 at hy
    apply (eq_div_iff hb.ne).2
    linarith only [show y*B=B*y by ring,hy]

end TriplePointC.FanOrder
