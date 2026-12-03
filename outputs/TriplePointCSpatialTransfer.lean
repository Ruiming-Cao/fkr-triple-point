import TriplePointCHalfWedgeGreen

noncomputable section
namespace TriplePointC.Profile.SpatialTransfer
open MeasureTheory

def D (e : Plane) (f : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ f z e

private theorem D_mul (e z : Plane) (f g : Plane → ℝ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D e (f*g) z = f z * D e g z + g z * D e f z := by
  change (fderiv ℝ (fun w => f w*g w) z) e = _
  simp [fderiv_mul hf hg,D]

/-- At a fixed spatial shift, `P` is the longitudinal integral of the velocity
difference, `g` its transverse derivative and `k` a primitive of `g_y` in `x`. -/
theorem spatial_increment_identity (χ P g k : Plane → ℝ) (z : Plane)
    (hχ : DifferentiableAt ℝ χ z) (hP : DifferentiableAt ℝ P z)
    (hg : DifferentiableAt ℝ g z) (hk : DifferentiableAt ℝ k z)
    (hPy : D (0,1) P z = g z) (hgy : D (0,1) g z = D (1,0) k z) :
    χ z*(g z)^2 + D (0,1) χ z*P z*g z - (D (1,0) χ z*P z+χ z*D (1,0) P z)*k z =
    D (0,1) (χ*P*g) z-D (1,0) (χ*P*k) z := by
  rw [D_mul (0,1) z (χ*P) g (hχ.mul hP) hg,D_mul (1,0) z (χ*P) k (hχ.mul hP) hk,
      D_mul (0,1) z χ P hχ hP,D_mul (1,0) z χ P hχ hP,hPy,hgy]
  simp only [Pi.mul_apply]; ring

/-- The two boundary derivatives vanish after integration against the planar volume.
Only the cutoff must have compact support. -/
theorem spatial_increment_integral (χ P g k : Plane → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hP : ContDiff ℝ 1 P) (hg : ContDiff ℝ 1 g)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport χ)
    (hPy : ∀ z, D (0,1) P z = g z) (hgy : ∀ z, D (0,1) g z = D (1,0) k z) :
    (∫ z, χ z*(g z)^2 + D (0,1) χ z*P z*g z -
        (D (1,0) χ z*P z+χ z*D (1,0) P z)*k z ∂planeMeasure) = 0 := by
  let J := χ*P*g
  let K := χ*P*k
  have hj : ContDiff ℝ 1 J := (hχ.mul hP).mul hg
  have hK : ContDiff ℝ 1 K := (hχ.mul hP).mul hk
  have cj : HasCompactSupport J := hc.mul_right.mul_right
  have cK : HasCompactSupport K := hc.mul_right.mul_right
  have hj0 : (∫ z, D (0,1) J z ∂planeMeasure)=0 := by
    simpa [physicalTest,D] using constant_fullPlane_green 0 1 J hj cj
  have hk0 : (∫ z, D (1,0) K z ∂planeMeasure)=0 := by
    simpa [physicalTest,D] using constant_fullPlane_green 1 0 K hK cK
  letI : IsFiniteMeasureOnCompacts planeMeasure := by unfold planeMeasure; infer_instance
  have ij : Integrable (D (0,1) J) planeMeasure :=
    ((hj.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport (cj.fderiv_apply ℝ _)
  have ik : Integrable (D (1,0) K) planeMeasure :=
    ((hK.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport (cK.fderiv_apply ℝ _)
  calc
    _ = ∫ z, D (0,1) J z-D (1,0) K z ∂planeMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => spatial_increment_identity _ _ _ _ z (hχ.differentiable le_rfl z)
        (hP.differentiable le_rfl z) (hg.differentiable le_rfl z) (hk.differentiable le_rfl z) (hPy z) (hgy z))
    _ = 0 := by rw [integral_sub ij ik,hj0,hk0,sub_self]

end TriplePointC.Profile.SpatialTransfer
