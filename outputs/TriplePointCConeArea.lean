import TriplePointCConeGreen

noncomputable section
namespace TriplePointC.Profile

open MeasureTheory Set

/-- A physical half-open wedge. The radial coordinate is the first physical
    coordinate and the angular coordinate is slope, not polar angle. -/
def physicalCone (R a b : ℝ) : Set Plane :=
  {z | z.1 ∈ Ioc 0 R ∧ z.2 ∈ Ioc (z.1*a) (z.1*b)}

theorem measurableSet_physicalCone (R a b : ℝ) : MeasurableSet (physicalCone R a b) :=
  (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_lt (measurable_fst.mul_const a) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.mul_const b)))

/-- Slice-by-slice change of variables on the actual wedge. Only physical
    integrability is required: the right side is an iterated integral. -/
theorem physicalCone_integral_slices (f : Plane → ℝ) {R a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (physicalCone R a b) planeMeasure) :
    (∫ z in physicalCone R a b, f z ∂planeMeasure) =
      ∫ ρ in Ioc 0 R, ρ*(∫ s in a..b, f (ρ,ρ*s)) := by
  classical
  let S := physicalCone R a b
  have hS : MeasurableSet S := measurableSet_physicalCone _ _ _
  change (∫ z in S, f z ∂(volume : Measure ℝ).prod volume) = _
  rw [← integral_indicator hS,integral_prod _ (hf.integrable_indicator hS)]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ (fun ρ => by
    by_cases hρ : ρ ∈ Ioc 0 R
    · rw [indicator_of_mem hρ]
      have hslice : (fun y => S.indicator f (ρ,y)) =
          (Ioc (ρ*a) (ρ*b)).indicator (fun y => f (ρ,y)) := by
        funext y
        by_cases hy : y ∈ Ioc (ρ*a) (ρ*b)
        · rw [indicator_of_mem (show (ρ,y) ∈ S from ⟨hρ,hy⟩),indicator_of_mem hy]
        · rw [indicator_of_not_mem (show (ρ,y) ∉ S from fun h => hy h.2),
            indicator_of_not_mem hy]
      change (∫ y, S.indicator f (ρ,y)) = _
      rw [hslice,integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hρ.1.le)]
      exact (intervalIntegral.smul_integral_comp_mul_left (fun y => f (ρ,y)) ρ).symm
    · rw [indicator_of_not_mem hρ]
      have hz : (fun y => S.indicator f (ρ,y)) = 0 := by
        funext y
        exact indicator_of_not_mem (show (ρ,y) ∉ S from fun h => hρ h.1) _
      change (∫ y, S.indicator f (ρ,y))=0
      rw [hz]
      exact integral_zero _ _)

/-- Set-integral version in exactly the product measure and half-open box
    used by cone_sector_green. -/
theorem physicalCone_area_change (f : Plane → ℝ) {R a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (physicalCone R a b) planeMeasure)
    (hp : IntegrableOn (fun z : Plane => z.1*f (z.1,z.1*z.2))
      (Ioc 0 R ×ˢ Ioc a b) planeMeasure) :
    (∫ z in physicalCone R a b, f z ∂planeMeasure) =
      ∫ z in Ioc 0 R ×ˢ Ioc a b, z.1*f (z.1,z.1*z.2) ∂planeMeasure := by
  rw [physicalCone_integral_slices f hab hf]
  change _ = ∫ z in Ioc 0 R ×ˢ Ioc a b, _ ∂(volume : Measure ℝ).prod volume
  rw [setIntegral_prod _ hp]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ρ _
  change ρ*(∫ s in a..b, f (ρ,ρ*s)) = ∫ s in Ioc a b, ρ*f (ρ,ρ*s)
  rw [intervalIntegral.integral_of_le hab,integral_const_mul]

/-- The wedge is the exact image of the half-open parameter box; positivity
    of its first coordinate supplies the inverse slope y/ρ. -/
theorem physicalCone_image (R a b : ℝ) :
    (fun z : Plane => (z.1,z.1*z.2)) '' (Ioc 0 R ×ˢ Ioc a b) = physicalCone R a b := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq.1,mul_lt_mul_of_pos_left hq.2.1 hq.1.1,
      mul_le_mul_of_nonneg_left hq.2.2 hq.1.1.le⟩
  · intro hz
    refine ⟨(z.1,z.2/z.1),⟨hz.1,?_,?_⟩,?_⟩
    · exact (lt_div_iff₀ hz.1.1).mpr (by simpa [mul_comm] using hz.2.1)
    · exact (div_le_iff₀ hz.1.1).mpr (by simpa [mul_comm] using hz.2.2)
    · apply Prod.ext
      · rfl
      · change z.1*(z.2/z.1)=z.2
        field_simp [hz.1.1.ne']

private theorem bounded_set_integrable {S : Set Plane} {K : ℝ} {f : Plane → ℝ}
    (hS : MeasurableSet S) (hfin : planeMeasure S < ⊤) (hf : Measurable f)
    (hbound : ∀ z ∈ S, |f z| ≤ K) : IntegrableOn f S planeMeasure := by
  have hc : IntegrableOn (fun _ : Plane => K) S planeMeasure :=
    integrableOn_const.mpr (Or.inr hfin)
  apply hc.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with z hz
  exact (Real.norm_eq_abs _).le.trans (hbound z hz)

/-- Bounded Borel test integrands need only a bound on the physical wedge.
    Both integrability conditions of the area formula follow from it. -/
theorem physicalCone_area_bounded (f : Plane → ℝ) {R a b K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hf : Measurable f) (hbound : ∀ z ∈ physicalCone R a b, |f z| ≤ K) :
    (∫ z in physicalCone R a b, f z ∂planeMeasure) =
      ∫ z in Ioc 0 R ×ˢ Ioc a b, z.1*f (z.1,z.1*z.2) ∂planeMeasure := by
  let g := fun z : Plane => (z.1,z.1*z.2)
  have hg : Continuous g := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hinc : Ioc (0:ℝ) R ×ˢ Ioc a b ⊆ Icc 0 R ×ˢ Icc a b :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hcompact : IsCompact (Icc (0:ℝ) R ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  letI : IsFiniteMeasureOnCompacts planeMeasure := by unfold planeMeasure; infer_instance
  apply physicalCone_area_change f hab
  · apply bounded_set_integrable (measurableSet_physicalCone R a b) _ hf hbound
    rw [← physicalCone_image]
    exact (measure_mono (Set.image_mono (f := g) hinc)).trans_lt ((hcompact.image hg).measure_lt_top)
  · apply bounded_set_integrable (measurableSet_Ioc.prod measurableSet_Ioc)
      ((measure_mono hinc).trans_lt hcompact.measure_lt_top)
      (measurable_fst.mul (hf.comp hg.measurable)) (K := R*K)
    intro z hz
    rw [abs_mul,abs_of_pos hz.1.1]
    apply (mul_le_mul_of_nonneg_left (hbound _ _) hz.1.1.le).trans
    · exact mul_le_mul_of_nonneg_right hz.1.2 hK
    · rw [← physicalCone_image]
      exact ⟨z,hz,rfl⟩

end TriplePointC.Profile
