import TriplePointCModel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.CrossingKernel
open MeasureTheory

private theorem translate_integral (g : ℝ → ℝ) (b : ℝ) :
    (∫ x : ℝ, g (x+b)) = ∫ t, g t := by
  calc
    _ = ∫ t, g t ∂Measure.map (MeasurableEquiv.addRight b) volume :=
      (integral_map_equiv (MeasurableEquiv.addRight b) g).symm
    _ = _ := by
      change (∫ t, g t ∂Measure.map (fun x : ℝ => x+b) volume)=_
      rw [map_add_right_eq_self]

private theorem subtract_integral (g : ℝ → ℝ) (b : ℝ) :
    (∫ x : ℝ, g (x-b)) = ∫ t, g t := by
  simpa only [sub_eq_add_neg] using translate_integral g (-b)

private theorem scale_integral (g : ℝ → ℝ) (a : ℝ) (ha : a ≠ 0) :
    (∫ y : ℝ, g (a*y)) = |a|⁻¹*(∫ t, g t) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 a ha)).toMeasurableEquiv
  calc
    _ = ∫ t, g t ∂Measure.map e volume := (integral_map_equiv e g).symm
    _ = _ := by
      change (∫ t, g t ∂Measure.map (fun y : ℝ => a*y) volume) = _
      rw [Real.map_volume_mul_left ha,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),abs_inv,smul_eq_mul]

/-- A translated step convolved with the kernel, up to an additive constant.
    The anchored primitive gives the same longitudinal slope at every point. -/
theorem step_derivative (ρ : ℝ → ℝ) (hρ : Continuous ρ) (J δ b c x : ℝ) :
    HasDerivAt (fun t => c-J*(∫ s in (0:ℝ)..(t-b)/δ, ρ s))
      (-(J/δ)*ρ ((x-b)/δ)) x := by
  have hi := intervalIntegral.integral_hasDerivAt_right (hρ.intervalIntegrable 0 ((x-b)/δ))
    hρ.stronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt
  have hx := ((hasDerivAt_id x).sub_const b).div_const δ
  convert ((hi.comp x hx).const_mul J).const_sub c using 1
  ring

/-- Viscous longitudinal energy of a single translated, mollified jump. -/
theorem one_jump (ρ : ℝ → ℝ) (α ν J b : ℝ) (ha : 0 < α) (hn : 0 < ν) :
    (∫ x : ℝ, ν*(J/(α*ν)*ρ ((x-b)/(α*ν)))^2) = J^2/α*(∫ t, ρ t^2) := by
  have h : ∀ x : ℝ, ν*(J/(α*ν)*ρ ((x-b)/(α*ν)))^2 =
      (ν*(J/(α*ν))^2)*(ρ ((x-b)/(α*ν)))^2 := by intro x; ring
  simp_rw [h]
  rw [integral_const_mul, subtract_integral (fun x : ℝ => (ρ (x/(α*ν)))^2) b]
  have hscale := scale_integral (fun t => ρ t^2) (α*ν)⁻¹ (inv_ne_zero (mul_pos ha hn).ne')
  simp only [abs_inv,inv_inv,abs_of_pos (mul_pos ha hn),← div_eq_inv_mul] at hscale
  rw [hscale]
  field_simp [ha.ne',hn.ne']
  ring

theorem calibration (α J K : ℝ) (ha : 0 < α) (hj : 0 < J) :
    J^2/α*K=J^3/12 ↔ α*J=12*K := by
  constructor
  · intro h
    field_simp [ha.ne'] at h
    have hz : J^2*(α*J-12*K)=0 := by linear_combination -h
    linarith only [(mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hj.ne')]
  · intro h
    field_simp [ha.ne']
    linear_combination -J^2*h

theorem distinct_jumps_incompatible (α J₁ J₂ K : ℝ) (ha : 0 < α)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (hneq : J₁ ≠ J₂) :
    ¬(J₁^2/α*K=J₁^3/12 ∧ J₂^2/α*K=J₂^3/12) := by
  rintro ⟨ha₁,ha₂⟩
  exact hneq (mul_left_cancel₀ ha.ne' (((calibration α J₁ K ha h₁).1 ha₁).trans
    ((calibration α J₂ K ha h₂).1 ha₂).symm))

private theorem affine_integral (g : ℝ → ℝ) (a b : ℝ) (ha : a ≠ 0) :
    (∫ y : ℝ, g (a*y+b)) = |a|⁻¹*(∫ t, g t) := by
  rw [scale_integral (fun t : ℝ => g (t+b)) a ha,
    translate_integral g b]

/-- A transverse crossing of two translated mass-one kernels. The profiles
    can have independent widths, shapes, and center offsets (absorbed in f,g). -/
theorem crossing_mass (f g : ℝ → ℝ) (k l : ℝ) (hk : k ≠ l)
    (cf : Continuous f) (cg : Continuous g) (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    (nf : (∫ x, f x)=1) (ng : (∫ x, g x)=1) :
    (∫ y : ℝ, ∫ x : ℝ, f (x-k*y)*g (x-l*y)) = |k-l|⁻¹ := by
  let F := fun (x y : ℝ) => f x*g ((k-l)*y+x)
  have inner (x : ℝ) : (∫ y, F x y)=f x*|k-l|⁻¹ := by
    dsimp [F]
    rw [integral_const_mul,affine_integral _ _ _ (sub_ne_zero.mpr hk),ng,mul_one]
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff (show Continuous (Function.uncurry F) by
      unfold Function.uncurry F; fun_prop).aestronglyMeasurable).2
    constructor
    · filter_upwards with x
      change Integrable (fun y : ℝ => f x * g ((k-l)*y+x)) volume
      apply Integrable.const_mul
      apply Integrable.of_integral_ne_zero
      rw [affine_integral _ _ _ (sub_ne_zero.mpr hk),ng,mul_one]
      exact inv_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hk))
    · have hf : Integrable f := Integrable.of_integral_ne_zero (by rw [nf]; norm_num)
      have hnorm (x y : ℝ) : ‖Function.uncurry F (x,y)‖ = F x y :=
        Real.norm_of_nonneg (mul_nonneg (pf _) (pg _))
      simp_rw [hnorm,inner]
      exact hf.mul_const _
  have shift (y : ℝ) : (∫ x : ℝ, f (x-k*y)*g (x-l*y))=∫ x, F x y := by
    rw [← subtract_integral (fun x : ℝ => F x y) (k*y)]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [F]
    congr 2
    ring
  simp_rw [shift]
  rw [← integral_integral_swap (f:=F) hi]
  simp_rw [inner]
  rw [integral_mul_const,nf,one_mul]

/-- The two diagonal energies are removed before integrating; each separate
    diagonal would have infinite mass on the whole plane. -/
theorem crossing_excess (f g : ℝ → ℝ) (k l J₁ J₂ ν : ℝ) (hk : k ≠ l)
    (cf : Continuous f) (cg : Continuous g) (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    (nf : (∫ x, f x)=1) (ng : (∫ x, g x)=1) :
    (∫ y : ℝ, ∫ x : ℝ,
      ν*((J₁*f (x-k*y)+J₂*g (x-l*y))^2-(J₁*f (x-k*y))^2-(J₂*g (x-l*y))^2))
        = 2*ν*J₁*J₂/|k-l| := by
  have h (x y : ℝ) :
      ν*((J₁*f (x-k*y)+J₂*g (x-l*y))^2-(J₁*f (x-k*y))^2-(J₂*g (x-l*y))^2) =
      (2*ν*J₁*J₂)*(f (x-k*y)*g (x-l*y)) := by ring
  simp_rw [h, integral_const_mul]
  rw [crossing_mass f g k l hk cf cg pf pg nf ng,div_eq_mul_inv]

end TriplePointC.CrossingKernel
