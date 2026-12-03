import TriplePoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.LogisticMomentum
open TriplePoint Filter MeasureTheory
open scoped Topology

def velocity (L J δ x : ℝ) := L-J*movingLogistic (x/δ)

def fluxError (L J δ ν x : ℝ) :=
  (velocity L J δ x-(L-J/2))^2/2-J^2/8-ν*deriv (velocity L J δ) x

private theorem gate_jet (δ x : ℝ) : HasDerivAt (fun t => movingLogistic (t/δ))
    (movingLogisticSlope (x/δ)/δ) x := by
  convert ((moving_logistic_derivatives (x/δ)).1.comp x ((hasDerivAt_id x).div_const δ)) using 1
  ring

theorem velocity_jet (L J δ x : ℝ) : HasDerivAt (velocity L J δ)
    (-(J/δ)*movingLogisticSlope (x/δ)) x := by
  convert ((gate_jet δ x).const_mul J).const_sub L using 1
  ring

theorem flux_error_formula (L J δ ν x : ℝ) :
    fluxError L J δ ν x=(ν*J/δ-J^2/2)*movingLogisticSlope (x/δ) := by
  rw [fluxError,(velocity_jet L J δ x).deriv]
  unfold velocity movingLogisticSlope
  ring

/-- Its derivative gives the strong frozen-progress residual in the normal
    coordinate z=x−ky−σt, where σ−k² is the mean of the two traces. -/
theorem strong_error (L J δ ν x : ℝ) :
    (velocity L J δ x-(L-J/2))*deriv (velocity L J δ) x-
      ν*deriv (deriv (velocity L J δ)) x =
      (ν*J/δ-J^2/2)/δ*movingLogisticSlope (x/δ)*(1-2*movingLogistic (x/δ)) := by
  have hd : HasDerivAt (deriv (velocity L J δ))
      (-(J/δ)*(movingLogisticSlope (x/δ)*(1-2*movingLogistic (x/δ)))/δ) x := by
    have he : deriv (velocity L J δ) = fun t => -(J/δ)*movingLogisticSlope (t/δ) :=
      funext (fun t => (velocity_jet L J δ t).deriv)
    rw [he]
    convert (((moving_logistic_derivatives (x/δ)).2.1.comp x
      ((hasDerivAt_id x).div_const δ)).const_mul (-(J/δ))) using 1
    ring
  rw [hd.deriv,(velocity_jet L J δ x).deriv]
  unfold velocity
  ring

theorem unique_matching_width (L J δ ν x : ℝ) (hJ : 0 < J) (hδ : 0 < δ) :
    fluxError L J δ ν x=0 ↔ δ*J=2*ν := by
  rw [flux_error_formula, mul_eq_zero]
  have hp := (moving_logistic_derivatives (x/δ)).2.2.1.ne'
  simp only [hp,or_false]
  constructor
  · intro h
    field_simp [hδ.ne'] at h
    have hz : J*(δ*J-2*ν)=0 := by linear_combination -h
    linarith only [(mul_eq_zero.mp hz).resolve_left hJ.ne']
  · intro h
    field_simp [hδ.ne']
    linear_combination -J*h

/-- Absolute integrated flux mismatch on an arbitrary finite normal interval. -/
theorem error_interval (L J δ ν a b : ℝ) (hδ : 0 < δ) :
    (∫ x in a..b, |fluxError L J δ ν x|) =
      |ν*J-δ*J^2/2| *(movingLogistic (b/δ)-movingLogistic (a/δ)) := by
  let C := |ν*J-δ*J^2/2|
  have he (x : ℝ) : |fluxError L J δ ν x|= C*(movingLogisticSlope (x/δ)/δ) := by
    rw [flux_error_formula,abs_mul,abs_of_pos (moving_logistic_derivatives (x/δ)).2.2.1]
    have h : ν*J/δ-J^2/2 = (ν*J-δ*J^2/2)/δ := by
      apply (eq_div_iff hδ.ne').2
      rw [sub_mul,div_mul_cancel₀ _ hδ.ne']
      ring
    rw [h,abs_div,abs_of_pos hδ]
    dsimp [C]
    ring
  have hi (x : ℝ) : HasDerivAt (fun t => C*movingLogistic (t/δ)) (|fluxError L J δ ν x|) x :=
    he x ▸ (gate_jet δ x).const_mul C
  have hc : Continuous (fun x => |fluxError L J δ ν x|) := by
    simp_rw [he]
    have hG : Continuous movingLogisticSlope := continuous_iff_continuousAt.mpr
      (fun x => (moving_logistic_derivatives x).2.1.continuousAt)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hi x) (hc.intervalIntegrable a b)]
  dsimp [C]; ring

private def energyPrimitive (z : ℝ) := z^2/2-z^3/3

theorem energy_interval (L J δ ν a b : ℝ) (hδ : 0 < δ) :
    (∫ x in a..b, ν*(deriv (velocity L J δ) x)^2) =
      ν*J^2/δ*((movingLogistic (b/δ)^2/2-movingLogistic (b/δ)^3/3)-
        (movingLogistic (a/δ)^2/2-movingLogistic (a/δ)^3/3)) := by
  let C := ν*J^2/δ
  have hd (x : ℝ) : HasDerivAt (fun t => C*energyPrimitive (movingLogistic (t/δ)))
      (ν*(deriv (velocity L J δ) x)^2) x := by
    rw [(velocity_jet L J δ x).deriv]
    have h := gate_jet δ x
    convert ((((h.pow 2).div_const 2).sub ((h.pow 3).div_const 3)).const_mul C) using 1
    unfold C movingLogisticSlope
    field_simp [hδ.ne']; ring
  have hc : Continuous (fun x => ν*(deriv (velocity L J δ) x)^2) := by
    simp_rw [(velocity_jet L J δ _).deriv]
    have hG : Continuous movingLogisticSlope := continuous_iff_continuousAt.mpr
      (fun x => (moving_logistic_derivatives x).2.1.continuousAt)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a b)]
  dsimp [C,energyPrimitive]; ring

private theorem gate_limits : Tendsto movingLogistic atTop (𝓝 1) ∧
    Tendsto (fun t => movingLogistic (-t)) atTop (𝓝 0) := by
  constructor
  · simpa [movingLogistic] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1).inv₀ (by norm_num))
  · have h : Tendsto (fun t : ℝ => 1+Real.exp t) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) Real.tendsto_exp_atTop
    simpa [Function.comp_def,movingLogistic] using tendsto_inv_atTop_zero.comp h

/-- Whole-line limits along expanding physical windows, with no assumptions
    on the rate of decay of the mollified tails. -/
theorem expanding_window (L J δ ν : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => ∫ x in -(t*δ)..(t*δ), |fluxError L J δ ν x|)
      atTop (𝓝 |ν*J-δ*J^2/2|) ∧
    Tendsto (fun t : ℝ => ∫ x in -(t*δ)..(t*δ), ν*(deriv (velocity L J δ) x)^2)
      atTop (𝓝 (ν*J^2/(6*δ))) := by
  obtain ⟨h1,h0⟩ := gate_limits
  constructor
  · simp_rw [error_interval L J δ ν _ _ hδ, neg_div,mul_div_cancel_right₀ _ hδ.ne']
    simpa using (h1.sub h0).const_mul |ν*J-δ*J^2/2|
  · simp_rw [energy_interval L J δ ν _ _ hδ, neg_div,mul_div_cancel_right₀ _ hδ.ne']
    have h := ((((h1.pow 2).div_const 2).sub ((h1.pow 3).div_const 3)).sub
      (((h0.pow 2).div_const 2).sub ((h0.pow 3).div_const 3))).const_mul (ν*J^2/δ)
    convert h using 2
    ring

/-- Splitting the variation at the kernel maximum gives its exact total variation. -/
theorem kernel_variation :
    Tendsto (fun t : ℝ => ∫ x in -t..t, |deriv movingLogisticSlope x|)
      atTop (𝓝 (1/2:ℝ)) := by
  let ρ := movingLogisticSlope
  have dg (x : ℝ) := (moving_logistic_derivatives x).1
  have dr (x : ℝ) := (moving_logistic_derivatives x).2.1
  have mono : Monotone movingLogistic := monotone_of_deriv_nonneg
    (fun x => (dg x).differentiableAt) (fun x => (dg x).deriv ▸ (moving_logistic_derivatives x).2.2.1.le)
  have gzero : movingLogistic 0 = 1/2 := by norm_num [movingLogistic]
  have rzero : ρ 0 = 1/4 := by dsimp [ρ,movingLogisticSlope]; rw [gzero]; norm_num
  have hc : Continuous (deriv ρ) := by
    have eq : deriv ρ = fun x => ρ x*(1-2*movingLogistic x) := funext (fun x => (dr x).deriv)
    rw [eq]
    exact (continuous_iff_continuousAt.mpr (fun x => (dr x).continuousAt)).mul
      (continuous_const.sub (continuous_const.mul (continuous_iff_continuousAt.mpr
        (fun x => (dg x).continuousAt))))
  have seg (a b : ℝ) : (∫ x in a..b, deriv ρ x) = ρ b-ρ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (dr x).differentiableAt.hasDerivAt)
      (hc.intervalIntegrable a b)
  have eq (t : ℝ) (ht : 0 ≤ t) : (∫ x in -t..t, |deriv ρ x|) = 1/2-ρ (-t)-ρ t := by
    have left : (∫ x in -t..0, |deriv ρ x|) = ∫ x in -t..0, deriv ρ x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (neg_nonpos.mpr ht)] at hx
      apply abs_of_nonneg
      rw [(dr x).deriv]
      exact mul_nonneg (moving_logistic_derivatives x).2.2.1.le
        (by linarith only [mono hx.2,gzero])
    have right : (∫ x in (0:ℝ)..t, |deriv ρ x|) = ∫ x in (0:ℝ)..t, -(deriv ρ x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht] at hx
      apply abs_of_nonpos
      rw [(dr x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (moving_logistic_derivatives x).2.2.1.le
        (by linarith only [mono hx.1,gzero])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.abs.intervalIntegrable (-t) 0)
      (hc.abs.intervalIntegrable 0 t),left,right,intervalIntegral.integral_neg,seg,seg,rzero]
    ring
  obtain ⟨h1,h0⟩ := gate_limits
  have hplus : Tendsto ρ atTop (𝓝 0) := by
    simpa [ρ,movingLogisticSlope] using h1.mul (tendsto_const_nhds.sub h1 : Tendsto
      (fun x => 1-movingLogistic x) atTop (𝓝 (1-1)))
  have hminus : Tendsto (fun x => ρ (-x)) atTop (𝓝 0) := by
    simpa [ρ,movingLogisticSlope] using h0.mul (tendsto_const_nhds.sub h0 : Tendsto
      (fun x => 1-movingLogistic (-x)) atTop (𝓝 (1-0)))
  have lim := (hminus.const_sub (1/2:ℝ)).sub hplus
  apply (show Tendsto (fun t => 1/2-ρ (-t)-ρ t) atTop (𝓝 (1/2:ℝ)) by simpa using lim).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (eq t ht).symm

theorem strong_residual_mass (L J δ ν : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => ∫ x in -(t*δ)..t*δ,
      |(velocity L J δ x-(L-J/2))*deriv (velocity L J δ) x-
        ν*deriv (deriv (velocity L J δ)) x|)
      atTop (𝓝 (|ν*J/δ-J^2/2| /2)) := by
  let C := ν*J/δ-J^2/2
  have point (x : ℝ) :
      |(velocity L J δ x-(L-J/2))*deriv (velocity L J δ) x-
        ν*deriv (deriv (velocity L J δ)) x| = |C|/δ*|deriv movingLogisticSlope (x/δ)| := by
    rw [strong_error,(moving_logistic_derivatives _).2.1.deriv]
    rw [mul_assoc,abs_mul,abs_div,abs_of_pos hδ]
  simp_rw [point,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun s => |deriv movingLogisticSlope s|) hδ.ne',
    neg_div,mul_div_cancel_right₀ _ hδ.ne',smul_eq_mul,←mul_assoc,div_mul_cancel₀ _ hδ.ne']
  simpa [C,div_eq_mul_inv] using kernel_variation.const_mul |C|

end TriplePointC.LogisticMomentum

