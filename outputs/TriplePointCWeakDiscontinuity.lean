import TriplePointCProgressFan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.WeakDiscontinuity
open Filter Set MeasureTheory

/-- Smooth active-side coefficients; strict activity is required when
    differentiating the hard-gated rate itself. -/
def rateU (u l : ℝ) := rateConstant*(1-l)*Real.exp (activation*temperature u l)*
    (activation*Real.sqrt heatRelease)

def rateL (u l : ℝ) := rateConstant*Real.exp (activation*temperature u l)*
    (activation*heatRelease*(1-l)-1)

/-- Directional derivative of the actual rate on any strictly active jet. -/
theorem active_rate_along {U L : ℝ → ℝ} {y du dl : ℝ}
    (hu : HasDerivAt U du y) (hl : HasDerivAt L dl y) (hot : 1 < temperature (U y) (L y)) :
    HasDerivAt (fun z => rate (U z) (L z)) (rateU (U y) (L y)*du+rateL (U y) (L y)*dl) y := by
  have ht := (hu.const_mul (Real.sqrt heatRelease)).add (hl.const_mul heatRelease)
  have hopen : ∀ᶠ z in nhds y, 1 < temperature (U z) (L z) :=
    ht.continuousAt (lt_mem_nhds hot)
  have hf := (((hasDerivAt_const y (1:ℝ)).sub hl).const_mul rateConstant).mul
    ((ht.const_mul activation).exp)
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun z =>
    rateConstant*(1-L z)*Real.exp (activation*temperature (U z) (L z)))
  · convert hf using 1
    dsimp [rateU,rateL,temperature]
    ring
  · filter_upwards [hopen] with z hz
    exact if_pos hz.le

/-- At half progress the reaction derivative is positive and exactly 4R/3. -/
theorem rateL_at_half (u : ℝ) (hot : 1 < temperature u (1/2)) :
    deriv (rate u) (1/2) = rateL u (1/2) ∧
    rateL u (1/2) = 4/3*rate u (1/2) ∧ 0 < rateL u (1/2) := by
  have hd := (active_rate_along (hasDerivAt_const (1/2:ℝ) u) (hasDerivAt_id (1/2:ℝ)) hot).deriv
  have he : rateL u (1/2) = 4/3*rate u (1/2) := by
    rw [rate, if_pos hot.le]
    unfold rateL activation heatRelease
    ring
  refine ⟨by simpa using hd,he,?_⟩
  rw [he,rate,if_pos hot.le]
  exact mul_pos (by norm_num) (mul_pos (mul_pos ProgressFan.normalization_pos (by norm_num)) (Real.exp_pos _))

/-- At equal traces of u and progress, a common normal derivative of u
    leaves only the progress jump in the normal rate derivative. -/
theorem rate_normal_jump {uM uP lM lP : ℝ → ℝ} {y du dM dP : ℝ}
    (huM : HasDerivAt uM du y) (huP : HasDerivAt uP du y)
    (hlM : HasDerivAt lM dM y) (hlP : HasDerivAt lP dP y)
    (hu : uM y=uP y) (hl : lM y=lP y) (hot : 1 < temperature (uM y) (lM y)) :
    deriv (fun z => rate (uM z) (lM z)) y-deriv (fun z => rate (uP z) (lP z)) y =
      rateL (uM y) (lM y)*(dM-dP) := by
  have hP : 1 < temperature (uP y) (lP y) := hu ▸ hl ▸ hot
  rw [(active_rate_along huM hlM hot).deriv,(active_rate_along huP hlP hP).deriv,← hu,← hl]
  ring

/-- For smooth one-sided extensions let m,p be their progress normal
    derivatives on the sheet. Differentiating the two row equations in
    the normal coordinate gives these two x-derivatives. -/
theorem jump_transport {m p : ℝ → ℝ} {x A B du : ℝ}
    (hm : HasDerivAt m (-(A*du+B*m x)) x) (hp : HasDerivAt p (-(A*du+B*p x)) x) :
    HasDerivAt (fun z => m z-p z) (-B*(m x-p x)) x := by
  convert hm.sub hp using 1
  ring

/-- Explicit transport between any two points of the sheet's x line. Only
    the two endpoint traces enter; the reaction coefficient may vary. -/
theorem transport_between (J D : ℝ → ℝ) (a b : ℝ) (hD : Continuous D)
    (hJ : ∀ x ∈ uIcc a b, HasDerivAt J (-D x*J x) x) :
    J b=J a*Real.exp (-(∫ x in a..b,D x)) := by
  let I (x : ℝ) := ∫ s in a..x,D s
  have hi (x : ℝ) : HasDerivAt I (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable a x)
      hD.stronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  have hz (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun z => J z*Real.exp (I z)) 0 x := by
    convert (hJ x hx).mul (hi x).exp using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hz
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume a b)
  simp [I] at he
  rw [Real.exp_neg]
  apply (eq_div_iff (Real.exp_pos _).ne').2
  linarith only [he]

/-- Jumps of second derivatives on sheets y=g(t). Differentiating the
    common v_y trace along x first removes [u_yy] by curl. Differentiating
    the common u_y trace along the moving sheet then removes [u_ty].
    The last equation is differentiated momentum after cancelling the
    common first-order products on the two sides. -/
theorem second_order_jumps (speed u rl J uYY uYT uYX vYX vYY : ℝ)
    (curl : uYY=vYX) (vTraceX : vYX=0) (uTraceX : uYX=0)
    (uTraceT : uYT+speed*uYY=0)
    (momentum : uYT+u*uYX+vYY=rl*J/2) :
    uYY=0 ∧ uYT=0 ∧ vYY=rl*J/2 := by
  have a : uYY=0 := curl.trans vTraceX
  rw [a,mul_zero,add_zero] at uTraceT
  rw [uTraceT,uTraceX,mul_zero,zero_add,zero_add] at momentum
  exact ⟨a,uTraceT,momentum⟩

end TriplePointC.WeakDiscontinuity
