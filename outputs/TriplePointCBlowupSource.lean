import TriplePointCBlowupBound

noncomputable section
namespace TriplePointC
open Set MeasureTheory Filter
open scoped Topology

/-- Evaluation point in the moving blowup; the components agree with blowup. -/
def sourcePoint (p : Point) (c : Vel) (r : ℝ) (z : Point) : Point :=
  ((p.1.1+r*(z.1.1+z.2*c.1),p.1.2+r*(z.1.2+z.2*c.2)),p.2+r*z.2)

/-- Doubled momentum and entropy source densities grouped in a single pair. -/
def reactionSources (W : Flow) (q : Point) : Vel :=
  (rate (W.u q) (W.progress q),W.u q*rate (W.u q) (W.progress q))

def rescaledReactionSources (W : Flow) (p : Point) (c : Vel) (r : ℝ) (z : Point) : Vel :=
  r • reactionSources W (sourcePoint p c r z)

private theorem measurable_rate_pair : Measurable (fun q : Vel => rate q.1 q.2) := by
  unfold rate temperature
  apply Measurable.ite
  · exact measurableSet_le measurable_const (by fun_prop)
  · fun_prop
  · exact measurable_const

/-- The hard switch is kept pointwise, including its closed equality branch. -/
theorem reaction_source_neighborhood {W : Flow} {T : ℝ} (hw : LocallyBoundedFlow T W)
    {p : Point} (hp : p∈cylinder T) :
    ∃ ε C : ℝ, 0<ε ∧ 0≤C ∧
      AEMeasurable (reactionSources W) (volume.restrict (Metric.closedBall p ε)) ∧
      ∀ᵐ q ∂volume.restrict (Metric.closedBall p ε), ‖reactionSources W q‖≤C := by
  have hop : IsOpen (cylinder T) :=
    (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : Space → ℝ))).prod isOpen_Ioo
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hop.mem_nhds hp)
  let D := Metric.closedBall p ε
  have hm : (volume : Measure Point).restrict D≤volume.restrict (cylinder T) :=
    Measure.restrict_mono hsub le_rfl
  have hu := hw.1.mono_measure hm
  have hl := hw.2.2.1.mono_measure hm
  have hR := measurable_rate_pair.comp_aemeasurable (hu.prodMk hl)
  have hpair : AEMeasurable (reactionSources W) (volume.restrict D) :=
    hR.prodMk (hu.mul hR)
  obtain ⟨M,hM⟩ := hw.2.2.2.2 D (isCompact_closedBall _ _) hsub
  let active := fun q : Vel => rateConstant*(1-q.2)*Real.exp (activation*temperature q.1 q.2)
  let pair := fun q : Vel => (active q,q.1*active q)
  have hc : Continuous pair := by unfold pair active temperature; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨ε,max C 0,hε,le_max_right _ _,hpair,?_⟩
  filter_upwards [hM,ae_mono hm hw.2.2.2.1] with q hq hprog
  have hU : |W.u q|≤M := by linarith only [hq,abs_nonneg (W.v q)]
  have hh := hC (W.u q,W.progress q) ⟨abs_le.mp hU,hprog⟩
  unfold reactionSources rate
  by_cases hfire : 1≤temperature (W.u q) (W.progress q)
  · simp only [if_pos hfire]
    exact hh.trans (le_max_left _ _)
  · simp only [if_neg hfire,mul_zero]
    exact (show ‖((0,0) : Vel)‖≤0 by simp).trans (le_max_right _ _)

/-- On every compact blowup window the representative is integrable and
    both reaction source densities obey the same linear rate in the radius. -/
theorem selected_blowup_source_budget {d : Data} {T : ℝ} {W : Flow} (hW : IsSelected d T W)
    {p : Point} (hp : p∈cylinder T) (c : Vel) {r : ℕ → ℝ} (hr : ∀ n, 0<r n)
    (ht : Tendsto r atTop (𝓝 0)) :
    ∃ C : ℝ, 0≤C ∧ ∀ K : Set Point, IsCompact K → ∀ᶠ n in atTop,
      IntegrableOn (rescaledReactionSources W p c (r n)) K volume ∧
      (∫ z in K, ‖rescaledReactionSources W p c (r n) z‖)≤(r n*C)*volume.real K := by
  obtain ⟨ε,C,hε,hC,hm,hB⟩ := reaction_source_neighborhood hW.1.2.1 hp
  refine ⟨C,hC,?_⟩
  intro K hK
  let g := hm.mk (reactionSources W)
  have hg : Measurable g := hm.measurable_mk
  have hrep := hm.ae_eq_mk
  filter_upwards [eventually_on_blowup hε (hrep.and hB) c hr ht hK] with n hn
  have hS : Measurable (sourcePoint p c (r n)) := by unfold sourcePoint; fun_prop
  have hvae : reactionSources W ∘ sourcePoint p c (r n) =ᵐ[volume.restrict K]
      g ∘ sourcePoint p c (r n) := hn.mono fun z hz => hz.1
  have hmeas : AEStronglyMeasurable (rescaledReactionSources W p c (r n)) (volume.restrict K) :=
    (((hg.comp hS).aemeasurable.congr hvae.symm).const_smul (r n)).aestronglyMeasurable
  have hbd : ∀ᵐ z ∂volume.restrict K, ‖rescaledReactionSources W p c (r n) z‖≤r n*C := by
    filter_upwards [hn] with z hz
    unfold rescaledReactionSources
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr n)]
    exact mul_le_mul_of_nonneg_left hz.2 (hr n).le
  have hcon : IntegrableOn (fun _ : Point => r n*C) K volume :=
    integrableOn_const.mpr (Or.inr hK.measure_lt_top)
  have hi : IntegrableOn (rescaledReactionSources W p c (r n)) K volume :=
    hcon.mono' hmeas hbd
  refine ⟨hi,?_⟩
  simpa only [setIntegral_const,smul_eq_mul,mul_comm (volume.real K)] using
    integral_mono_ae hi.norm hcon hbd

/-- Zero-source tangent limit for the actual closed-gate rate and u times
    that rate; no compactness of the rescaled velocities is assumed. -/
theorem selected_blowup_source_vanishes {d : Data} {T : ℝ} {W : Flow} (hW : IsSelected d T W)
    {p : Point} (hp : p∈cylinder T) (c : Vel) {r : ℕ → ℝ} (hr : ∀ n, 0<r n)
    (ht : Tendsto r atTop (𝓝 0)) :
    VelocityConvergesLocally (fun n => rescaledReactionSources W p c (r n)) (fun _ => 0) := by
  obtain ⟨C,_,h⟩ := selected_blowup_source_budget hW hp c hr ht
  intro K hK
  refine ⟨integrableOn_zero, (h K hK).mono fun n hn => hn.1,?_⟩
  simp only [sub_zero]
  have small := (ht.mul_const C).mul_const (volume.real K)
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun z => norm_nonneg _)
    ((h K hK).mono fun n hn => hn.2)
  simpa only [zero_mul] using small

end TriplePointC
