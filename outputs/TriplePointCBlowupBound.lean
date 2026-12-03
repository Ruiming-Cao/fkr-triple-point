import TriplePointCTangentFlux

noncomputable section
namespace TriplePointC
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

private def movingShear (c : Vel) (z : Point) : Point := (z.1+z.2 • c,z.2)

private theorem translate_space (v : Vel) :
    MeasurePreserving (fun z : Vel => v + z) volume volume :=
  (measurePreserving_add_left volume v.1).prod (measurePreserving_add_left volume v.2)

private theorem shear_preserves (c : Vel) : MeasurePreserving (movingShear c) volume volume := by
  have h : MeasurePreserving (fun q : ℝ × Vel => (q.1,q.2+q.1 • c)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun t z => z+t • c) (by fun_prop)
      (Eventually.of_forall (fun t => by simpa only [add_comm] using (translate_space (t • c)).map_eq))
  exact measurePreserving_swap.comp (h.comp measurePreserving_swap)

private theorem nonsingular_prod {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']
    {μ : Measure E} {ν : Measure E'} [SFinite μ] [SFinite ν] {f : E → E} {g : E' → E'}
    (hf : QuasiMeasurePreserving f μ μ) (hg : QuasiMeasurePreserving g ν ν) :
    QuasiMeasurePreserving (Prod.map f g) (μ.prod ν) (μ.prod ν) := by
  refine ⟨hf.measurable.prodMap hg.measurable,?_⟩
  rw [← map_prod_map μ ν hf.measurable hg.measurable]
  exact hf.absolutelyContinuous.prod hg.absolutelyContinuous

private theorem scale_nonsingular {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun z : Point => r • z) volume volume := by
  have h : QuasiMeasurePreserving (fun x : ℝ => r*x) volume volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Real.map_volume_mul_left hr]
    exact smul_absolutelyContinuous
  exact nonsingular_prod (nonsingular_prod h h) h

/-- Pull back any almost-everywhere statement on a physical neighborhood
    to every fixed compact set of moving blowup coordinates. -/
theorem eventually_on_blowup {P : Point → Prop} {p : Point} {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ᵐ q ∂volume.restrict (Metric.closedBall p ε), P q) (c : Vel)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {K : Set Point} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict K,
      P ((p.1.1+r n*(z.1.1+z.2*c.1),p.1.2+r n*(z.1.2+z.2*c.2)),p.2+r n*z.2) := by
  let D := Metric.closedBall p ε
  have hd := (ae_restrict_iff' (Metric.isClosed_closedBall.measurableSet :
    MeasurableSet D)).mp hP
  let L := movingShear c
  have hcont : Continuous L := continuous_fst.add (continuous_snd.smul continuous_const) |>.prodMk continuous_snd
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have small : ∀ᶠ n in atTop, r n*B < ε :=
    (show Tendsto (fun n => r n*B) atTop (𝓝 0) by simpa using hr0.mul_const B).eventually_lt_const hε
  filter_upwards [small] with n hn
  let f := fun z : Point => p + r n • L z
  have hL : QuasiMeasurePreserving L volume volume := (shear_preserves c).quasiMeasurePreserving
  have hscale : QuasiMeasurePreserving (fun z : Point => r n • z) volume volume :=
    scale_nonsingular (hr n).ne'
  have hf : QuasiMeasurePreserving f volume volume :=
    ((translate_space p.1).prod (measurePreserving_add_left volume p.2)).quasiMeasurePreserving.comp
      (hscale.comp hL)
  have hmap : MapsTo f K D := by
    intro z hz
    change dist (p+r n • L z) p ≤ ε
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hr n)]
    exact (mul_le_mul_of_nonneg_left (hB z hz) (hr n).le).trans hn.le
  apply (ae_restrict_iff' hK.measurableSet).mpr
  filter_upwards [hf.tendsto_ae hd] with z hz
  intro hzk
  exact hz (hmap hzk)

/-- The L∞ control required by nonlinear flux convergence follows from the
    selected flow on one compact neighborhood of the actual interior point. -/
theorem locallyBounded_blowup_bound {T : ℝ} {W : Flow} (hw : LocallyBoundedFlow T W)
    {p : Point} (hp : p ∈ cylinder T) (c : Vel) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∀ K : Set Point, IsCompact K → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict K, ‖blowup W p c (r n) z‖ ≤ M := by
  have hop : IsOpen (cylinder T) := by
    exact (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : Space → ℝ))).prod isOpen_Ioo
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hop.mem_nhds hp)
  obtain ⟨M,hM⟩ := hw.2.2.2.2 _ (isCompact_closedBall _ _) hsub
  intro K hK
  refine ⟨max M 0,le_max_right _ _,?_⟩
  filter_upwards [eventually_on_blowup hε hM c hr hr0 hK] with n hn
  filter_upwards [hn] with z hz
  let q : Point := ((p.1.1+r n*(z.1.1+z.2*c.1),p.1.2+r n*(z.1.2+z.2*c.2)),p.2+r n*z.2)
  change |W.u q|+|W.v q| ≤ M at hz
  change max |W.u q| |W.v q| ≤ max M 0
  exact (max_le (by linarith only [hz,abs_nonneg (W.v q)])
    (by linarith only [hz,abs_nonneg (W.u q)])).trans (le_max_left _ _)

/-- For a selected solution at an interior event, every strongly convergent
    blowup sequence also converges strongly in each moving physical flux. -/
theorem selected_blowup_flux_convergence {d : Data} {T : ℝ} {W : Flow} (hw : IsSelected d T W)
    {p : Point} (hp : p ∈ cylinder T) (c : Vel) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝 0)) {G : Point → Vel}
    (hg : VelocityConvergesLocally (fun n => blowup W p c (r n)) G) :
    ∀ F : Vel → Vel, F=Profile.momentumFlux c ∨ F=Profile.constraintFlux ∨ F=Profile.entropyFlux c →
      VelocityConvergesLocally (fun n z => F (blowup W p c (r n) z)) (fun z => F (G z)) :=
  physical_flux_convergence hg (locallyBounded_blowup_bound hw.1.2.1 hp c hr hr0) c

end TriplePointC
