import TriplePointCPhysicalGreen

noncomputable section
namespace TriplePointC.Profile

open MeasureTheory Set

def halfWedge (σ k : ℝ) : Set Plane := {z | 0 < σ*z.2 ∧ z.1 < k*z.2}

private theorem halfLine_ftc {g d : ℝ → ℝ} (cg : HasCompactSupport g)
    (cd : HasCompactSupport d) (hd : Continuous d) (der : ∀ x, HasDerivAt g (d x) x) :
    (∫ x in Iio (0:ℝ), d x) = g 0 ∧
    (∫ x in Ioi (0:ℝ), d x) = -g 0 ∧ (∫ x, d x) = 0 := by
  have hc : IsCompact (tsupport g ∪ tsupport d) := cg.union cd
  obtain ⟨l,hl⟩ := hc.bddBelow
  obtain ⟨r,hr⟩ := hc.bddAbove
  let a := min l 0 - 1
  let b := max r 0 + 1
  have hla : a < l := lt_of_lt_of_le (sub_one_lt _) (min_le_left _ _)
  have hrb : r < b := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have gz1 : g a = 0 := by
    by_contra h
    exact (not_le_of_gt hla) (hl (Or.inl (subset_tsupport _ h)))
  have gz2 : g b = 0 := by
    by_contra h
    exact (not_le_of_gt hrb) (hr (Or.inl (subset_tsupport _ h)))
  have dz : ∀ x, x ≤ a → d x = 0 := by
    intro x h; by_contra hx
    exact (not_le_of_gt (h.trans_lt hla)) (hl (Or.inr (subset_tsupport _ hx)))
  have hi : Integrable d := hd.integrable_of_hasCompactSupport cd
  have lo := intervalIntegral.integral_Iic_sub_Iic (a := a) (b := (0:ℝ))
    hi.integrableOn hi.integrableOn
  have fta (v : ℝ) : (∫ x in a..v, d x) = g v-g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (hd.intervalIntegrable _ _)
  have iz : (∫ x in Iic a, d x) = 0 := setIntegral_eq_zero_of_forall_eq_zero (fun x hx => dz x hx)
  rw [iz,sub_zero,fta,gz1,sub_zero] at lo
  have all : (∫ x, d x) = 0 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a:=a) (b:=b),fta,gz1,gz2,sub_zero]
    intro x hx
    exact ⟨hla.trans_le (hl (Or.inr (subset_tsupport _ hx))),
      (hr (Or.inr (subset_tsupport _ hx))).trans hrb.le⟩
  have sum := intervalIntegral.integral_Iic_add_Ioi (b:=(0:ℝ)) hi.integrableOn hi.integrableOn
  rw [all,lo] at sum
  exact ⟨integral_Iic_eq_integral_Iio.symm.trans lo, by linarith, all⟩

private def hwShear (k : ℝ) : Plane ≃ₜ Plane where
  toFun z := (z.1+k*z.2,z.2)
  invFun z := (z.1-k*z.2,z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def hx (φ : Plane → ℝ) (z : Plane) := fderiv ℝ φ z (1,0)
private def hy (φ : Plane → ℝ) (z : Plane) := fderiv ℝ φ z (0,1)

private theorem compact_slice {F : Plane → ℝ} (hf : HasCompactSupport F) (a : ℝ) :
    HasCompactSupport (fun x => F (x,a)) ∧ HasCompactSupport (fun y => F (a,y)) := by
  constructor
  · apply HasCompactSupport.intro (hf.image continuous_fst)
    intro x h; by_contra hn
    exact h ⟨(x,a),subset_tsupport _ hn,rfl⟩
  · apply HasCompactSupport.intro (hf.image continuous_snd)
    intro y h; by_contra hn
    exact h ⟨(a,y),subset_tsupport _ hn,rfl⟩

private theorem partial_facts {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    Continuous (hx φ) ∧ Continuous (hy φ) ∧
    HasCompactSupport (hx φ) ∧ HasCompactSupport (hy φ) := by
  exact ⟨(hφ.continuous_fderiv le_rfl).clm_apply continuous_const,
    (hφ.continuous_fderiv le_rfl).clm_apply continuous_const,
    hc.fderiv_apply ℝ _, hc.fderiv_apply ℝ _⟩

private theorem coord_ftc {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (a : ℝ) :
    ((∫ x in Iio (0:ℝ), hx φ (x,a)) = φ (0,a) ∧ (∫ x, hx φ (x,a))=0) ∧
    ((∫ y in Iio (0:ℝ), hy φ (a,y)) = φ (a,0) ∧
     (∫ y in Ioi (0:ℝ), hy φ (a,y)) = -φ (a,0) ∧ (∫ y, hy φ (a,y))=0) := by
  obtain ⟨cx,cy,sx,sy⟩ := partial_facts hφ hc
  have dx (x : ℝ) : HasDerivAt (fun t => φ (t,a)) (hx φ (x,a)) x :=
    ((hφ.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x a))
  have dy (y : ℝ) : HasDerivAt (fun t => φ (a,t)) (hy φ (a,y)) y :=
    ((hφ.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y a).prodMk (hasDerivAt_id y))
  have fx := halfLine_ftc (compact_slice hc a).1 (compact_slice sx a).1
    (cx.comp (continuous_id.prodMk continuous_const)) dx
  exact ⟨⟨fx.1,fx.2.2⟩,halfLine_ftc (compact_slice hc a).2 (compact_slice sy a).2
    (cy.comp (continuous_const.prodMk continuous_id)) dy⟩

private theorem const_test_hi (X V : ℝ) {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    Continuous (physicalTest (fun _ => (X,V)) φ) ∧
      HasCompactSupport (physicalTest (fun _ => (X,V)) φ) := by
  obtain ⟨cx,cy,sx,sy⟩ := partial_facts hφ hc
  exact ⟨(continuous_const.mul cx).add (continuous_const.mul cy),
    (sx.mul_left (f:=fun _ => X)).add (sy.mul_left (f:=fun _ => V))⟩

theorem constant_fullPlane_green (X V : ℝ) (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    (∫ z, physicalTest (fun _ => (X,V)) φ z ∂planeMeasure) = 0 := by
  obtain ⟨cx,cy,sx,sy⟩ := partial_facts hφ hc
  change (∫ z, X*hx φ z+V*hy φ z ∂(volume : Measure ℝ).prod volume) = 0
  have ix := (cx.integrable_of_hasCompactSupport (μ:=(volume : Measure ℝ).prod volume) sx)
  have iy := (cy.integrable_of_hasCompactSupport (μ:=(volume : Measure ℝ).prod volume) sy)
  rw [integral_add (ix.const_mul X) (iy.const_mul V),integral_const_mul,integral_const_mul,
    integral_prod_symm _ ix,integral_prod _ iy]
  simp only [(coord_ftc hφ hc _).1.2,(coord_ftc hφ hc _).2.2.2,integral_zero,mul_zero,add_zero]

private theorem hw_shear_integral (σ k : ℝ) (f : Plane → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    (∫ z in halfWedge σ k, f z ∂planeMeasure) =
    ∫ z in Iio (0:ℝ) ×ˢ {y:ℝ | 0<σ*y}, f (hwShear k z) ∂planeMeasure := by
  classical
  let S := halfWedge σ k
  let D := Iio (0:ℝ) ×ˢ {y:ℝ | 0<σ*y}
  have ms : MeasurableSet S := (measurableSet_lt measurable_const
    (measurable_snd.const_mul σ)).inter (measurableSet_lt measurable_fst (measurable_snd.const_mul k))
  have md : MeasurableSet D := measurableSet_Iio.prod
    (measurableSet_lt measurable_const (measurable_id.const_mul σ))
  have hp : Integrable (f ∘ hwShear k) ((volume : Measure ℝ).prod volume) :=
    (hf.comp (hwShear k).continuous).integrable_of_hasCompactSupport
      (hc.comp_isClosedEmbedding (hwShear k).isClosedEmbedding)
  change (∫ z in S, f z ∂(volume : Measure ℝ).prod volume) =
    ∫ z in D, (f ∘ hwShear k) z ∂(volume : Measure ℝ).prod volume
  rw [← integral_indicator ms,← integral_indicator md,integral_prod_symm _
    ((hf.integrable_of_hasCompactSupport hc).indicator ms),integral_prod_symm _ (hp.indicator md)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (∫ x : ℝ, S.indicator f (x,y)) = _
  rw [← (measurePreserving_add_right volume (k*y)).integral_comp
    (MeasurableEquiv.addRight (k*y)).measurableEmbedding (fun x : ℝ => S.indicator f (x,y))]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change S.indicator f (x+k*y,y) = D.indicator (f ∘ hwShear k) (x,y)
  have hm : (x+k*y,y) ∈ S ↔ (x,y) ∈ D := by
    change (0<σ*y ∧ x+k*y<k*y) ↔ (x<0 ∧ 0<σ*y)
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases hz : (x,y) ∈ D
  · rw [indicator_of_mem (hm.mpr hz),indicator_of_mem hz]; rfl
  · rw [indicator_of_not_mem (fun h => hz (hm.mp h)),indicator_of_not_mem hz]

private theorem orthant_green (σ X V : ℝ) (hs : σ=1 ∨ σ= -1)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ z in Iio (0:ℝ) ×ˢ {y:ℝ | 0<σ*y}, physicalTest (fun _ => (X,V)) φ z ∂planeMeasure) =
    X*(∫ y in {y:ℝ | 0<σ*y}, φ (0,y)) - σ*V*(∫ x in Iio (0:ℝ), φ (x,0)) := by
  let A := Iio (0:ℝ)
  let B := {y:ℝ | 0<σ*y}
  let μ := (volume : Measure ℝ).restrict A
  let ρ := (volume : Measure ℝ).restrict B
  obtain ⟨cx,cy,sx,sy⟩ := partial_facts hφ hc
  have subm : μ.prod ρ ≤ (volume : Measure ℝ).prod volume := by
    dsimp [μ,ρ]; rw [Measure.prod_restrict]; exact Measure.restrict_le_self
  have ix : Integrable (hx φ) (μ.prod ρ) := (cx.integrable_of_hasCompactSupport sx).mono_measure subm
  have iy : Integrable (hy φ) (μ.prod ρ) := (cy.integrable_of_hasCompactSupport sy).mono_measure subm
  change (∫ z in A ×ˢ B, X*hx φ z+V*hy φ z ∂(volume : Measure ℝ).prod volume) = _
  rw [← Measure.prod_restrict]
  change (∫ z, X*hx φ z+V*hy φ z ∂μ.prod ρ) = _
  rw [integral_add (ix.const_mul X) (iy.const_mul V),integral_const_mul,integral_const_mul,
    integral_prod_symm _ ix,integral_prod _ iy]
  have gx (y : ℝ) : (∫ x, hx φ (x,y) ∂μ) = φ (0,y) := (coord_ftc hφ hc y).1.1
  have gy (x : ℝ) : (∫ y, hy φ (x,y) ∂ρ) = -σ*φ (x,0) := by
    rcases hs with h|h
    · subst σ; simpa [ρ,B] using (coord_ftc hφ hc x).2.2.1
    · subst σ; simpa [ρ,B] using (coord_ftc hφ hc x).2.1
  simp_rw [gx,gy,integral_const_mul]
  dsimp [μ,ρ,A,B]
  ring

/-- Green formula for a constant vector on an oblique open half-wedge.
The oblique ray is parametrized by its signed physical y-coordinate. -/
theorem halfWedge_green (σ k X V : ℝ) (hs : σ=1 ∨ σ= -1)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ z in halfWedge σ k, physicalTest (fun _ => (X,V)) φ z ∂planeMeasure) =
    (X-k*V)*(∫ y in {y:ℝ | 0<σ*y}, φ (k*y,y)) - σ*V*(∫ x in Iio (0:ℝ), φ (x,0)) := by
  obtain ⟨hf,hfc⟩ := const_test_hi X V hφ hc
  rw [hw_shear_integral σ k _ hf hfc]
  let ψ := φ ∘ hwShear k
  have hsmooth : ContDiff ℝ 1 (hwShear k) := by
    exact (contDiff_fst.add (contDiff_const.mul contDiff_snd)).prodMk contDiff_snd
  have hψ := hφ.comp hsmooth
  have hψc := hc.comp_isClosedEmbedding (hwShear k).isClosedEmbedding
  have eq (z : Plane) : physicalTest (fun _ => (X,V)) φ (hwShear k z) =
      physicalTest (fun _ => (X-k*V,V)) ψ z := by
    let L := fderiv ℝ φ (hwShear k z)
    have dx := ((hφ.differentiable le_rfl) (hwShear k z)).hasFDerivAt.comp_hasDerivAt z.1
      (((hasDerivAt_id z.1).add_const (k*z.2)).prodMk (hasDerivAt_const z.1 z.2))
    have dy := ((hφ.differentiable le_rfl) (hwShear k z)).hasFDerivAt.comp_hasDerivAt
      (f:=fun y : ℝ => (z.1+k*y,y)) z.2
      (((hasDerivAt_const z.2 z.1).add ((hasDerivAt_id z.2).const_mul k)).prodMk
        (hasDerivAt_id z.2))
    have dx' := ((hψ.differentiable le_rfl) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    have dy' := ((hψ.differentiable le_rfl) z).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    have ex : fderiv ℝ ψ z (1,0)=L (1,0) := dx'.unique dx
    have ey : fderiv ℝ ψ z (0,1)=L (k,1) := by
      simpa only [zero_add,mul_one] using dy'.unique dy
    have vec : ((k,1):Plane)=k • ((1,0):Plane)+(0,1) := by ext <;> simp
    have splitL : L (k,1)=k*L (1,0)+L (0,1) := by rw [vec,map_add,map_smul]; rfl
    change X*L (1,0)+V*L (0,1)=(X-k*V)*fderiv ℝ ψ z (1,0)+V*fderiv ℝ ψ z (0,1)
    rw [ex,ey,splitL]; ring
  simp_rw [eq]
  rw [orthant_green σ (X-k*V) V hs ψ hψ hψc]
  simp [ψ,hwShear]

end TriplePointC.Profile
