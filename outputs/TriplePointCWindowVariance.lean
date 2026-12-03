import TriplePointCModel

noncomputable section
namespace TriplePointC
open Set Filter MeasureTheory

/-- Exact variance deficit for any real law with a finite second moment.
    Positive values of the integrand measure distance from the two endpoints. -/
theorem window_variance_deficit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u : α → ℝ) (l h : ℝ) (hu : Integrable u μ)
    (hu2 : Integrable (fun x => (u x)^2) μ) :
    let U := ∫ x, u x ∂μ
    Integrable (fun x => (u x-l)*(h-u x)) μ ∧
    (h-U)*(U-l)-(∫ x, (u x-U)^2 ∂μ) = ∫ x, (u x-l)*(h-u x) ∂μ := by
  let U := ∫ x, u x ∂μ
  have hs (k b : ℝ) : Integrable (fun x => (u x)^2+k*u x+b) μ :=
    (hu2.add (hu.const_mul k)).add (integrable_const _)
  have eqi (k b : ℝ) : (∫ x, (u x)^2+k*u x+b ∂μ)=(∫ x, (u x)^2 ∂μ)+k*U+b := by
    have add1 := integral_add (hu2.add (hu.const_mul k)) (integrable_const b)
    simp only [Pi.add_apply] at add1
    rw [add1,integral_add hu2 (hu.const_mul k),integral_const_mul]
    simp [U]
  have gap (x : α) : (u x-l)*(h-u x) = -((u x)^2+(-(h+l))*u x+h*l) := by ring
  have var (x : α) : (u x-U)^2=(u x)^2+(-2*U)*u x+U^2 := by ring
  constructor
  · simpa only [gap] using (hs (-(h+l)) (h*l)).neg
  · change (h-U)*(U-l)-(∫ x, (u x-U)^2 ∂μ)=_
    simp_rw [var,gap]
    rw [integral_neg,eqi,eqi]
    ring

/-- The upper bound also allows outliers: the only correction needed is
    the expectation of the positive loss outside the interval. -/
theorem window_variance_with_leakage {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u : α → ℝ) (l h : ℝ) (hu : Integrable u μ)
    (hu2 : Integrable (fun x => (u x)^2) μ) :
    let U := ∫ x, u x ∂μ
    (∫ x, (u x-U)^2 ∂μ) ≤ (h-U)*(U-l)+(∫ x, max ((u x-l)*(u x-h)) 0 ∂μ) := by
  obtain ⟨hi,he⟩ := window_variance_deficit μ u l h hu hu2
  have neg (x : α) : (u x-l)*(u x-h) = -((u x-l)*(h-u x)) := by ring
  have hup := integral_mono_ae hi.neg hi.neg.pos_part
    (ae_of_all μ fun x => le_max_left (-((u x-l)*(h-u x))) 0)
  dsimp only at he ⊢
  simp_rw [neg]
  simp only [Pi.neg_apply,integral_neg] at hup
  linarith only [hup,he]

/-- Bhatia-Davis for an a.e. interval-bounded law. Equality is equivalent
    to all longitudinal mass lying on the two endpoints. -/
theorem window_variance_bounds_and_equality {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u : α → ℝ) (l h : ℝ) (hm : AEStronglyMeasurable u μ)
    (hw : ∀ᵐ x ∂μ, u x ∈ Icc l h) :
    let U := ∫ x, u x ∂μ
    (∫ x, (u x-U)^2 ∂μ) ≤ (h-U)*(U-l) ∧
    ((∫ x, (u x-U)^2 ∂μ) = (h-U)*(U-l) ↔ ∀ᵐ x ∂μ, u x=l ∨ u x=h) := by
  let M := |l|+|h|
  have hb : ∀ᵐ x ∂μ, |u x|≤M := by
    filter_upwards [hw] with x hx
    apply abs_le.mpr
    exact ⟨by dsimp [M]; linarith [hx.1,neg_abs_le l,abs_nonneg h],
      by dsimp [M]; linarith [hx.2,le_abs_self h,abs_nonneg l]⟩
  have hu := (integrable_const (μ:=μ) M).mono' hm hb
  have hsq : AEStronglyMeasurable (fun x => (u x)^2) μ := by
    simpa only [sq] using hm.mul hm
  have hu2 : Integrable (fun x => (u x)^2) μ := (integrable_const (μ:=μ) (M^2)).mono' hsq <|
    hb.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  obtain ⟨hi,he⟩ := window_variance_deficit μ u l h hu hu2
  have hn : 0 ≤ᵐ[μ] fun x => (u x-l)*(h-u x) :=
    hw.mono fun x hx => mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  dsimp only at he ⊢
  refine ⟨by linarith only [he,integral_nonneg_of_ae hn],?_⟩
  constructor
  · intro hh
    have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (by linarith only [he,hh])
    filter_upwards [ha] with x hx
    rcases mul_eq_zero.mp hx with h1|h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2).symm
  · intro hh
    have hz : (∫ x, (u x-l)*(h-u x) ∂μ)=0 := (integral_eq_zero_iff_of_nonneg_ae hn hi).mpr <|
      hh.mono fun x hx => by rcases hx with hx|hx <;> simp [hx]
    linarith only [he,hz]

end TriplePointC
