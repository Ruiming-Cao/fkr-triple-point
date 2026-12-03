import TriplePointCBlowupBound
import TriplePointCProfileValue

noncomputable section
namespace TriplePointC
open Filter Set MeasureTheory
open scoped Topology

def ignitionFloor (δ : ℝ) : ℝ :=
  (1-heatRelease+heatRelease*δ)/Real.sqrt heatRelease

private theorem active_floor {u l δ : ℝ} (hl : l ≤ 1-δ) (hr : 0 < rate u l) :
    ignitionFloor δ ≤ u := by
  have hq : 0 < heatRelease := by norm_num [heatRelease]
  have ht : 1 ≤ temperature u l := by
    by_contra hn
    simp [rate,hn] at hr
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hq)).mpr
  unfold temperature at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_left hl hq.le]

private theorem compact_limit_floor {f : ℕ → Point → Vel} {g : Point → Vel}
    (h : VelocityConvergesLocally f g) {K : Set Point} (hK : IsCompact K) {b : ℝ}
    (hb : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict K, b ≤ (f n z).1) :
    ∀ᵐ z ∂volume.restrict K, b ≤ (g z).1 := by
  obtain ⟨hg,hi,hl⟩ := h K hK
  let d := fun z => max (b-(g z).1) 0
  have hc : IntegrableOn (fun _ : Point => |b|) K := integrableOn_const.mpr (Or.inr hK.measure_lt_top)
  have hfst (v : Vel) : |v.1| ≤ ‖v‖ := le_max_left _ _
  have hd : IntegrableOn d K := by
    apply (hc.add hg.norm).mono'
    · exact (show Continuous (fun q : Vel => max (b-q.1) 0) by fun_prop).comp_aestronglyMeasurable hg.1
    · apply Eventually.of_forall
      intro z
      change ‖max (b-(g z).1) 0‖ ≤ |b|+‖g z‖
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith only [le_abs_self b,neg_le_abs (g z).1,hfst (g z)])
        (add_nonneg (abs_nonneg _) (norm_nonneg _))
  have hle : ∀ᶠ n in atTop, (∫ z in K, d z) ≤ ∫ z in K, ‖f n z-g z‖ := by
    filter_upwards [hi,hb] with n hn hbn
    apply integral_mono_ae hd (hn.sub hg).norm
    filter_upwards [hbn] with z hz
    exact max_le ((sub_le_sub_right hz _).trans ((le_abs_self _).trans (hfst (f n z-g z)))) (norm_nonneg _)
  have heq := le_antisymm (ge_of_tendsto hl hle) (integral_nonneg (fun z => le_max_right _ _))
  have he := (integral_eq_zero_iff_of_nonneg (f:=d) (fun z => le_max_right _ _) hd).mp heq
  filter_upwards [he] with z hz
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hz)

/-- A single ignition margin at an encounter works for all convergent rescalings. -/
theorem encounter_tangent_floor {T : ℝ} {W : Flow} {p : Point} {c : Vel}
    (hj : Geometry.Encounter rate W.u W.v W.progress T p c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℕ → ℝ) (G : Point → Vel), (∀ n, 0 < r n) →
      Tendsto r atTop (𝓝 0) → VelocityConvergesLocally (fun n => blowup W p c (r n)) G →
      ∀ᵐ z ∂volume, ignitionFloor δ ≤ (G z).1 := by
  obtain ⟨N,δ,hN,hp,_,hδ,ha⟩ := hj.2.1
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hN.mem_nhds hp)
  have hfloor : ∀ᵐ z ∂volume.restrict (Metric.closedBall p ε), ignitionFloor δ ≤ W.u z :=
    ae_mono (Measure.restrict_mono_set _ hsub) (ha.mono (fun z hz => active_floor hz.2.1 hz.2.2))
  refine ⟨δ,hδ,?_⟩
  intro r G hr hr0 hG
  have ball (n : ℕ) : ∀ᵐ z ∂volume, z ∈ Metric.closedBall (0:Point) (n:ℝ) → ignitionFloor δ ≤ (G z).1 := by
    apply (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp
    exact compact_limit_floor hG (isCompact_closedBall _ _) (eventually_on_blowup hε hfloor c hr hr0 (isCompact_closedBall _ _))
  filter_upwards [ae_all_iff.mpr ball] with z hz
  obtain ⟨n,hn⟩ := exists_nat_ge (dist z 0)
  exact hz n hn

/-- The first constant state occupies an open sector containing (1,0), in
    space-time with arbitrary blowup time. Its value inherits an a.e. floor. -/
theorem first_state_floor {c : Vel} (a : Profile.Configuration c) {G : Point → Vel}
    (ha : ∀ᵐ z ∂volume, G z=a.value z.1) {b : ℝ} (hb : ∀ᵐ z ∂volume, b ≤ (G z).1) :
    b ≤ a.q1.1 := by
  classical
  let t := fun z : Point => -z.1.1-c.2/2*z.1.2
  let Y := fun z : Point => a.e*z.1.2
  let S := {z : Point | t z < 0 ∧ Y z < a.b12*t z}
  have ht : Continuous t := by unfold t; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  have hop : IsOpen S := (isOpen_lt ht continuous_const).inter (isOpen_lt hY (continuous_const.mul ht))
  have hpos : 0 < volume S := by
    refine IsOpen.measure_pos volume hop ?_
    refine ⟨((1,0),0),?_⟩
    simp [S,t,Y,a.lax12.1]
  by_contra! hbad
  have hempty : ∀ᵐ z ∂volume, z ∉ S := by
    filter_upwards [ha,hb] with z hzg hzb
    intro hz
    have hv : a.value z.1=a.q1 := by
      change t z < 0 ∧ Y z < a.b12*t z at hz
      dsimp [t,Y] at hz
      simp only [Profile.Configuration.value, if_pos hz.1, if_pos hz.2]
    rw [hzg,hv] at hzb
    exact (not_le_of_gt hbad) hzb
  exact hpos.ne' (by simpa [ae_iff] using hempty)

/-- The same encounter margin bounds the first root of a representative
    witnessing Allowed, for every strongly convergent positive scale sequence. -/
theorem encounter_allowed_first_root {T : ℝ} {W : Flow} {p : Point} {c : Vel}
    (hj : Geometry.Encounter rate W.u W.v W.progress T p c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℕ → ℝ) (G : Point → Vel), (∀ n, 0 < r n) →
      Tendsto r atTop (𝓝 0) → VelocityConvergesLocally (fun n => blowup W p c (r n)) G →
      Profile.Allowed c G → ∃ a : Profile.Configuration c,
        (∀ᵐ z ∂volume, G z=a.value z.1) ∧ ignitionFloor δ ≤ a.q1.1 ∧
        ignitionFloor δ + (Profile.root c a.q1)^2 ≤ Profile.sonicValue c := by
  obtain ⟨δ,hδ,hfloor⟩ := encounter_tangent_floor hj
  refine ⟨δ,hδ,?_⟩
  intro r G hr hr0 hG ha
  obtain ⟨a,g,_,_,_,hag,hagG,_⟩ := ha
  have hproj : ∀ᵐ z : Point ∂volume, g z.1=a.value z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := Profile.planeMeasure) (ν := (volume : Measure ℝ))).tendsto_ae hag
  have hreal := Filter.EventuallyEq.trans hagG hproj
  have hb := first_state_floor a hreal (hfloor r G hr hr0 hG)
  refine ⟨a,hreal,hb,?_⟩
  rw [Profile.root,Real.sq_sqrt (sub_nonneg.mpr a.hyperbolic1.le)]
  linarith

/-- In the Hunter–Brio normalization u₁ = sonicValue c - 17/16, the
    ignition law imposes a strictly positive lower bound on sonicValue c. -/
theorem normalized_first_state_speed {c : Vel} (a : Profile.Configuration c)
    {δ : ℝ} (hδ : 0 < δ) (hb : ignitionFloor δ ≤ a.q1.1)
    (hu : a.q1.1=Profile.sonicValue c-17/16) :
    17/16 - 7/Real.sqrt 60 < Profile.sonicValue c := by
  have hq : 0 < heatRelease := by norm_num [heatRelease]
  have hs := Real.sqrt_pos.mpr hq
  have heq : 5*Real.sqrt heatRelease=Real.sqrt 60 := by
    calc
      _ = Real.sqrt ((5*Real.sqrt heatRelease)^2) := (Real.sqrt_sq (by positivity)).symm
      _ = _ := congrArg Real.sqrt (by rw [mul_pow,Real.sq_sqrt hq.le]; norm_num [heatRelease])
  have he : (1-heatRelease)/Real.sqrt heatRelease = -(7/Real.sqrt 60) := by
    rw [← heq]
    field_simp [hs.ne']
    norm_num [heatRelease]
    ring
  have hbase : (1-heatRelease)/Real.sqrt heatRelease < ignitionFloor δ := by
    unfold ignitionFloor
    exact (div_lt_div_iff_of_pos_right hs).mpr (lt_add_of_pos_right _ (mul_pos hq hδ))
  linarith only [he,hbase,hb,hu]

/-- At zero edge velocity, the normalized first state -17/16 is excluded
    for every strong tangent represented by a configuration at an encounter. -/
theorem zero_speed_excludes_normalized_first {T : ℝ} {W : Flow} {p : Point}
    (hj : Geometry.Encounter rate W.u W.v W.progress T p (0,0))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {G : Point → Vel} (hg : VelocityConvergesLocally (fun n => blowup W p (0,0) (r n)) G)
    (a : Profile.Configuration (0,0)) (ha : ∀ᵐ z ∂volume, G z=a.value z.1) :
    a.q1.1 ≠ -17/16 := by
  intro hu
  obtain ⟨δ,hδ,hfloor⟩ := encounter_tangent_floor hj
  have hb := first_state_floor a ha (hfloor r G hr hr0 hg)
  have h := normalized_first_state_speed a hδ hb (by rw [hu]; norm_num [Profile.sonicValue])
  norm_num [Profile.sonicValue] at h
  have h7 : (7:ℝ) < Real.sqrt 60 :=
    calc (7:ℝ) = Real.sqrt 49 := by
           rw [show (49:ℝ) = 7^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤7)]
         _ < _ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hquot : 7/Real.sqrt 60 < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

end TriplePointC
