import TriplePointCBlowupBound
import TriplePointCChemicalVariance

noncomputable section
namespace TriplePointC
open Set Filter MeasureTheory
open scoped Topology

/-- The longitudinal reaction observable on an active row with progress below one.
It equals minus the derivative of transformed progress divided by the rate constant. -/
def activeChemicalSlope (u l : ℝ) : ℝ :=
  Real.exp (-(activation * heatRelease * l)) * rate u l / (rateConstant * (1-l))

theorem activeChemicalSlope_eq {u l : ℝ} (hl : l < 1) (hR : 0 < rate u l) :
    activeChemicalSlope u l = Real.exp (activation * Real.sqrt heatRelease * u) := by
  have htemp : 1 ≤ temperature u l := by
    by_contra hn
    simp [rate, hn] at hR
  have hk : rateConstant ≠ 0 := by
    intro hk
    simp [rate, htemp, hk] at hR
  unfold activeChemicalSlope
  rw [rate, if_pos htemp, div_eq_iff (mul_ne_zero hk (sub_ne_zero.mpr hl.ne'))]
  calc
    _ = (rateConstant * (1-l)) *
        (Real.exp (-(activation * heatRelease * l)) *
          Real.exp (activation * temperature u l)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      have hx : -(activation * heatRelease * l) + activation * temperature u l =
          activation * Real.sqrt heatRelease * u := by unfold temperature; ring
      rw [hx, mul_comm]

/-- The model constants and the active temperature threshold bound the
exponent below independently of the solution, radius and velocity bound. -/
theorem active_exponent_floor {u l : ℝ} (hl : l ≤ 1) (hR : 0 < rate u l) :
    -(35/18 : ℝ) ≤ activation * Real.sqrt heatRelease * u := by
  have ht : 1 ≤ temperature u l := by
    by_contra hn
    simp [rate, hn] at hR
  unfold temperature at ht
  have hq : 0 ≤ heatRelease := by norm_num [heatRelease]
  have hb : 1-heatRelease ≤ Real.sqrt heatRelease*u := by
    linarith [mul_le_mul_of_nonneg_left hl hq]
  calc
    -(35/18 : ℝ) = activation*(1-heatRelease) := by norm_num [activation,heatRelease]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left hb (show 0 ≤ activation by norm_num [activation]))

/-- Uniform quadratic control of the longitudinal velocity by the active
chemical observable after subtracting its linearization at the comparison state. -/
theorem activeChemicalSlope_variance {u l U : ℝ} (hl : l < 1) (hR : 0 < rate u l)
    (hU : -(35/18 : ℝ) ≤ activation * Real.sqrt heatRelease * U) :
    let β := activation * Real.sqrt heatRelease
    (125/108 * Real.exp (-(35/18 : ℝ))) * (u-U)^2 ≤
      activeChemicalSlope u l - Real.exp (β*U) - β*Real.exp (β*U)*(u-U) := by
  dsimp only
  let β := activation * Real.sqrt heatRelease
  have hβ : β^2 = 125/27 := by
    dsimp [β]
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ heatRelease by norm_num [heatRelease])]
    norm_num [activation,heatRelease]
  have hv := ChemicalVariance.exp_variance_lower (-(35/18 : ℝ)) (β*U) (β*u)
    hU (active_exponent_floor hl.le hR)
  rw [activeChemicalSlope_eq hl hR]
  change _ ≤ Real.exp (β*u) - Real.exp (β*U) - β*Real.exp (β*U)*(u-U)
  calc
    _ = Real.exp (-(35/18 : ℝ)) / 4 * (β*u-β*U)^2 := by
      rw [← mul_sub, mul_pow, hβ]
      ring
    _ ≤ _ := hv
    _ = _ := by ring

/-- Vanishing of the integrated chemical remainder gives strong longitudinal
L² convergence on a window, with any positive observing measure. -/
theorem l2_window_of_active_chemical_remainder {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u l : ℕ → X → ℝ) (U : X → ℝ) :
    let β := activation * Real.sqrt heatRelease
    let E := fun n x => activeChemicalSlope (u n x) (l n x) - Real.exp (β*U x)
      - β*Real.exp (β*U x)*(u n x-U x)
    (∀ᵐ x ∂μ, -(35/18 : ℝ) ≤ β * U x) →
    (∀ᶠ n in atTop, ∀ᵐ x ∂μ, l n x < 1 ∧ 0 < rate (u n x) (l n x)) →
    (∀ᶠ n in atTop, Integrable (fun x => (u n x-U x)^2) μ ∧ Integrable (E n) μ) →
    Tendsto (fun n => ∫ x, E n x ∂μ) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x, (u n x-U x)^2 ∂μ) atTop (𝓝 0) := by
  intro β E hU ha hi hlim
  let c : ℝ := 125/108 * Real.exp (-(35/18 : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : Tendsto (fun n => (∫ x, E n x ∂μ)/c) atTop (𝓝 0) := by
    simpa using hlim.div_const c
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => sq_nonneg _) _ ht
  filter_upwards [ha,hi] with n hn hni
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm, ← integral_const_mul]
  apply integral_mono_ae (hni.1.const_mul c) hni.2
  filter_upwards [hn,hU] with x hx hu
  exact activeChemicalSlope_variance hx.1 hx.2 hu

/-- An encounter supplies a genuine active neighborhood. Every null sequence
of physical blowup scales eventually samples the exponential observable a.e.
on any prescribed compact set. No convergence of either velocity is needed. -/
theorem encounter_blowup_activeChemicalSlope {W : Flow} {T : ℝ} {p : Point} {c : Vel}
    (h : Geometry.Encounter rate W.u W.v W.progress T p c)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {K : Set Point} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict K,
      let q : Point := ((p.1.1+r n*(z.1.1+z.2*c.1),p.1.2+r n*(z.1.2+z.2*c.2)),p.2+r n*z.2)
      activeChemicalSlope (W.u q) (W.progress q) =
        Real.exp (activation * Real.sqrt heatRelease * (blowup W p c (r n) z).1) := by
  obtain ⟨N,δ,hN,hp,_,hδ,hactive⟩ := h.2.1
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds hp)
  have hsub : Metric.closedBall p (ε/2) ⊆ N :=
    (Metric.closedBall_subset_ball (by linarith : ε/2 < ε)).trans hball
  have hloc := ae_mono (Measure.restrict_mono hsub (le_refl volume)) hactive
  apply eventually_on_blowup (P := fun q =>
    activeChemicalSlope (W.u q) (W.progress q) =
      Real.exp (activation * Real.sqrt heatRelease * W.u q)) (ε := ε/2) (by linarith) _ c hr hr0 hK
  filter_upwards [hloc] with q hq
  exact activeChemicalSlope_eq (by linarith [hq.2.1]) hq.2.2

end TriplePointC
end
