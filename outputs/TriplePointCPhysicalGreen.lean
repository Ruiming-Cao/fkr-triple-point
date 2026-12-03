import TriplePointCConeArea
import TriplePointCProfileValue
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace TriplePointC.Profile

open Set MeasureTheory

def coneChart (z : Plane) : Plane := (z.1,z.1*z.2)

/-- The physical integrand in fluxPairing, for an arbitrary spatial flux. -/
def physicalTest (G : Plane → Plane) (φ : Plane → ℝ) (z : Plane) : ℝ :=
  (G z).1*fderiv ℝ φ z (1,0)+(G z).2*fderiv ℝ φ z (0,1)

private theorem cone_directions (L : Plane →L[ℝ] ℝ) (ρ s : ℝ) :
    L (1,s) = L (1,0)+s*L (0,1) ∧ L (0,ρ) = ρ*L (0,1) := by
  have he (t : ℝ) : ((0,t) : Plane) = t • ((0,1) : Plane) := by
    ext <;> simp
  have hadd : ((1,s) : Plane) = (1,0)+(0,s) := by ext <;> simp
  have h (t : ℝ) : L (0,t) = t*L (0,1) :=
    (congrArg L (he t)).trans (L.map_smul t _)
  exact ⟨by rw [hadd,map_add,h s],h ρ⟩

theorem cone_test_derivatives {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (ρ s : ℝ) :
    HasDerivAt (fun x => φ (coneChart (x,s)))
      (fderiv ℝ φ (coneChart (ρ,s)) (1,s)) ρ ∧
    HasDerivAt (fun y => φ (coneChart (ρ,y)))
      (fderiv ℝ φ (coneChart (ρ,s)) (0,ρ)) s := by
  have hr : HasDerivAt (fun x => coneChart (x,s)) (1,s) ρ := by
    simpa [coneChart] using (hasDerivAt_id ρ).prodMk ((hasDerivAt_id ρ).mul_const s)
  have hs : HasDerivAt (fun y => coneChart (ρ,y)) (0,ρ) s := by
    simpa [coneChart] using (hasDerivAt_const s ρ).prodMk ((hasDerivAt_id s).const_mul ρ)
  exact ⟨(hφ _).hasFDerivAt.comp_hasDerivAt ρ hr,(hφ _).hasFDerivAt.comp_hasDerivAt s hs⟩

/-- A physical wedge Green formula for the very same first derivatives
    used in WeakEntropy.  Only the open angular sector fixes the flux;
    changing its values on boundary rays does not change the formula. -/
theorem physicalCone_green (G : Plane → Plane) (A B : ℝ → ℝ) (φ : Plane → ℝ)
    {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hBr : ∀ s ∈ Icc a b, HasDerivAt B (-A s) s) (hφ : ContDiff ℝ 1 φ)
    (hG : ∀ ρ ∈ Ioc 0 R, ∀ s ∈ Ioo a b, G (coneChart (ρ,s))=(A s,B s+s*A s))
    (hi : IntegrableOn (physicalTest G φ) (physicalCone R a b) planeMeasure)
    (houter : ∀ s ∈ Icc a b, φ (coneChart (R,s))=0) :
    (∫ z in physicalCone R a b, physicalTest G φ z ∂planeMeasure) =
      ∫ ρ in (0:ℝ)..R, B b*φ (ρ,ρ*b)-B a*φ (ρ,ρ*a) := by
  let P := fun z => φ (coneChart z)
  let Pr := fun z : Plane => fderiv ℝ φ (coneChart z) (1,z.2)
  let Ps := fun z : Plane => fderiv ℝ φ (coneChart z) (0,z.1)
  let D := fun z : Plane => z.1*A z.2*Pr z+B z.2*Ps z
  have hc : Continuous coneChart := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hP : Continuous P := hφ.continuous.comp hc
  have hPr : Continuous Pr := ((hφ.continuous_fderiv le_rfl).comp hc).clm_apply
    (continuous_const.prodMk continuous_snd)
  have hPs : Continuous Ps := ((hφ.continuous_fderiv le_rfl).comp hc).clm_apply
    (continuous_const.prodMk continuous_fst)
  have hd := cone_test_derivatives (hφ.differentiable le_rfl)
  have hg := cone_sector_green A B P Pr Ps hR hab hA hB hP.continuousOn
    hPr.continuousOn hPs.continuousOn hBr (fun ρ _ s _ => (hd ρ s).1)
    (fun ρ _ s _ => (hd ρ s).2) houter
  have hAc := hA.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (Icc (0:ℝ) R ×ˢ Icc a b) (Icc a b) from fun _ hx => hx.2)
  have hBc := hB.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (Icc (0:ℝ) R ×ˢ Icc a b) (Icc a b) from fun _ hx => hx.2)
  have hDc : ContinuousOn D (Icc 0 R ×ˢ Icc a b) :=
    ((continuous_fst.continuousOn.mul hAc).mul hPr.continuousOn).add (hBc.mul hPs.continuousOn)
  letI : IsFiniteMeasureOnCompacts planeMeasure := by unfold planeMeasure; infer_instance
  have hDi : IntegrableOn D (Ioc 0 R ×ˢ Ioc a b) planeMeasure :=
    (hDc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  change (∫ z in Ioc 0 R ×ˢ Ioc a b, D z ∂planeMeasure)=_ at hg
  rw [physicalCone_integral_slices _ hab hi]
  calc
    _ = ∫ z in Ioc 0 R ×ˢ Ioc a b, D z ∂planeMeasure := by
      rw [show planeMeasure = (volume : Measure ℝ).prod volume from rfl,setIntegral_prod D hDi]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro ρ hρ
      change ρ*(∫ s in a..b, physicalTest G φ (coneChart (ρ,s)))=∫ s in Ioc a b, D (ρ,s)
      rw [intervalIntegral.integral_of_le hab,← integral_const_mul]
      apply integral_congr_ae
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo a b =ᵐ[volume] Ioc a b)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [physicalTest,D,Pr,Ps]
      rw [hG ρ hρ s hs]
      dsimp only
      obtain ⟨hr',hs'⟩ := cone_directions (fderiv ℝ φ (coneChart (ρ,s))) ρ s
      rw [hr',hs']
      ring
    _ = _ := hg

/-- Every continuous state flux of the configuration is integrable against
    a C¹ physical test on a bounded wedge, including nonconstant fan slices. -/
theorem Configuration.physicalTest_integrable {c : Plane} (v : Configuration c)
    {F : State → Plane} (hF : Continuous F) {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (R a b : ℝ) : IntegrableOn (physicalTest (F ∘ v.value) φ)
      (physicalCone R a b) planeMeasure := by
  let H := fun x : State × Plane =>
    (F x.1).1*fderiv ℝ φ x.2 (1,0)+(F x.1).2*fderiv ℝ φ x.2 (0,1)
  have hH : Continuous H := by
    exact ((hF.comp continuous_fst).fst.mul
      (((hφ.continuous_fderiv le_rfl).comp continuous_snd).clm_apply continuous_const)).add
      ((hF.comp continuous_fst).snd.mul
      (((hφ.continuous_fderiv le_rfl).comp continuous_snd).clm_apply continuous_const))
  have hc : Continuous coneChart := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  let K := coneChart '' (Icc (0:ℝ) R ×ˢ Icc a b)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hc
  have hi : physicalCone R a b ⊆ K := by
    rw [← physicalCone_image]
    exact Set.image_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  obtain ⟨M,hM⟩ := v.value_bounded
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:State) M).prod hK).exists_bound_of_continuousOn
    hH.continuousOn
  letI : IsFiniteMeasureOnCompacts planeMeasure := by unfold planeMeasure; infer_instance
  have hfinite := (measure_mono (μ := planeMeasure) hi).trans_lt hK.measure_lt_top
  have hconst : IntegrableOn (fun _ : Plane => C) (physicalCone R a b) planeMeasure :=
    integrableOn_const.mpr (Or.inr hfinite)
  apply hconst.mono' (hH.measurable.comp (v.measurable_value.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_physicalCone R a b)] with z hz
  exact hC (v.value z,z) ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hM z,hi hz⟩

/-- On a smooth angular piece of an actual Configuration, it suffices to
    identify its physical flux only at radius one. The representative at the
    adjacent shock rays is unrestricted. -/
theorem Configuration.physicalCone_green {c : Plane} (v : Configuration c)
    {F : State → Plane} (hF : Continuous F) (A B : ℝ → ℝ) (φ : Plane → ℝ)
    {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hBr : ∀ s ∈ Icc a b, HasDerivAt B (-A s) s) (hφ : ContDiff ℝ 1 φ)
    (hunit : ∀ s ∈ Ioo a b, F (v.value (1,s))=(A s,B s+s*A s))
    (houter : ∀ s ∈ Icc a b, φ (coneChart (R,s))=0) :
    (∫ z in physicalCone R a b, physicalTest (F ∘ v.value) φ z ∂planeMeasure) =
      ∫ ρ in (0:ℝ)..R, B b*φ (ρ,ρ*b)-B a*φ (ρ,ρ*a) := by
  apply TriplePointC.Profile.physicalCone_green _ A B φ hR hab hA hB hBr hφ _
    (v.physicalTest_integrable hF hφ R a b) houter
  intro ρ hρ s hs
  have hscale := v.value_scale hρ.1 ((1,s) : Plane)
  change F (v.value (ρ,ρ*s))=_
  simp only [mul_one] at hscale
  rw [hscale,hunit s hs]

/-- In a constant sector there is no angular derivative left to prove.
    The two oriented fluxes are the physical normal components F_y-s F_x. -/
theorem Configuration.constantCone_green {c : Plane} (v : Configuration c)
    {F : State → Plane} (hF : Continuous F) {q : State} (φ : Plane → ℝ)
    {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) (hφ : ContDiff ℝ 1 φ)
    (hstate : ∀ s ∈ Ioo a b, v.value (1,s)=q)
    (houter : ∀ s ∈ Icc a b, φ (coneChart (R,s))=0) :
    (∫ z in physicalCone R a b, physicalTest (F ∘ v.value) φ z ∂planeMeasure) =
      ∫ ρ in (0:ℝ)..R, ((F q).2-b*(F q).1)*φ (ρ,ρ*b)-
        ((F q).2-a*(F q).1)*φ (ρ,ρ*a) := by
  apply v.physicalCone_green hF (fun _ => (F q).1) (fun s => (F q).2-s*(F q).1)
    φ hR hab continuousOn_const
    (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn _ hφ _ houter
  · intro s _
    simpa using (hasDerivAt_const s (F q).2).sub ((hasDerivAt_id s).mul_const (F q).1)
  · intro s hs
    rw [hstate s hs]
    simp

end TriplePointC.Profile
