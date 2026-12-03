import TriplePointC


noncomputable section
namespace TriplePointC
open Set MeasureTheory Filter
open scoped Topology

/-- The square energy uses both components even though the product norm is a maximum. -/
def velocitySqEnergy (v : Vel) : ℝ := v.1^2 + v.2^2

def velocityPairProduct (v w : Vel) : ℝ := v.1*w.1+v.2*w.2

def VelocityMemL2 {α : Type*} [MeasurableSpace α] (f : α → Vel) (μ : Measure α) : Prop :=
  MemLp (fun z => (f z).1) 2 μ ∧ MemLp (fun z => (f z).2) 2 μ

private theorem square_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℝ} (ha : MemLp a 2 μ) : Integrable (fun z => (a z)^2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using (ha.integrable_norm_pow (p := 2) (by norm_num))

/-- Integrated polarization on an arbitrary measured domain, with integrability of all
    three moments obtained from componentwise L². -/
theorem velocity_second_moment_difference {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vel} (hf : VelocityMemL2 f μ) (hg : VelocityMemL2 g μ) :
    (∫ z, velocitySqEnergy (f z-g z) ∂μ) =
    (∫ z, velocitySqEnergy (f z) ∂μ) - 2*(∫ z, velocityPairProduct (f z) (g z) ∂μ) +
      ∫ z, velocitySqEnergy (g z) ∂μ := by
  have hE {v : α → Vel} (h : VelocityMemL2 v μ) : Integrable (fun z => velocitySqEnergy (v z)) μ :=
    (square_integrable h.1).add (square_integrable h.2)
  have hp : Integrable (fun z => velocityPairProduct (f z) (g z)) μ :=
    (hf.1.integrable_mul hg.1).add (hf.2.integrable_mul hg.2)
  calc
    _ = ∫ z, (velocitySqEnergy (f z) - 2*velocityPairProduct (f z) (g z)) + velocitySqEnergy (g z) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z => by simp [velocitySqEnergy, velocityPairProduct]; ring)
    _ = _ := by
      have htwice : Integrable (fun z => 2*velocityPairProduct (f z) (g z)) μ := hp.const_mul 2
      have hsub : Integrable (fun z => velocitySqEnergy (f z)-2*velocityPairProduct (f z) (g z)) μ :=
        (hE hf).sub htwice
      rw [integral_add hsub (hE hg), integral_sub (hE hf) htwice, integral_const_mul]

/-- Finite-measure Cauchy-Schwarz, with an ordinary real square root. -/
theorem l1_le_sqrt_second_moment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {a : α → ℝ} (ha : MemLp a 2 μ) :
    (∫ z, |a z| ∂μ) ≤ Real.sqrt (∫ z, (a z)^2 ∂μ) * Real.sqrt (μ.real univ) := by
  have hm : MemLp (fun z => |a z|) (ENNReal.ofReal (2:ℝ)) μ := by simpa using ha.norm
  have hc : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (2:ℝ)) μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun z => abs_nonneg (a z)) (Eventually.of_forall fun _ => zero_le_one) hm hc
  simpa [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs, integral_const, smul_eq_mul] using h

/-- For both components the vector L¹ deviation is bounded by their two-component
    squared deviation and the measure of the window. -/
theorem velocity_l1_second_moment_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {v : α → Vel} (hv : VelocityMemL2 v μ) :
    (∫ z, ‖v z‖ ∂μ) ≤ 2 * Real.sqrt (∫ z, velocitySqEnergy (v z) ∂μ) * Real.sqrt (μ.real univ) := by
  have hi₁ := hv.1.integrable (by norm_num)
  have hi₂ := hv.2.integrable (by norm_num)
  have hi : Integrable v μ := hi₁.prodMk hi₂
  have hboth : Integrable (fun z => velocitySqEnergy (v z)) μ := (square_integrable hv.1).add (square_integrable hv.2)
  have h₁ := integral_mono (square_integrable hv.1) hboth
    (fun z => show (v z).1^2 ≤ velocitySqEnergy (v z) from le_add_of_nonneg_right (sq_nonneg _))
  have h₂ := integral_mono (square_integrable hv.2) hboth
    (fun z => show (v z).2^2 ≤ velocitySqEnergy (v z) from le_add_of_nonneg_left (sq_nonneg _))
  have hl₁ := (l1_le_sqrt_second_moment hv.1).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _))
  have hl₂ := (l1_le_sqrt_second_moment hv.2).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _))
  have cmp : (∫ z, ‖v z‖ ∂μ) ≤ (∫ z, |(v z).1| ∂μ) + ∫ z, |(v z).2| ∂μ := by
    rw [← integral_add hi₁.abs hi₂.abs]
    apply integral_mono hi.norm (hi₁.abs.add hi₂.abs)
    intro z
    change max |(v z).1| |(v z).2| ≤ _
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  linarith

/-- Only the tested weak pairing against the candidate limit and one total quadratic
    energy are needed on each compact set. -/
theorem local_velocity_strong_of_second_moments {f : ℕ → Point → Vel} {g : Point → Vel}
    (mom : ∀ K : Set Point, IsCompact K →
      VelocityMemL2 g (volume.restrict K) ∧
      (∀ᶠ n in atTop, VelocityMemL2 (f n) (volume.restrict K)) ∧
      Tendsto (fun n => ∫ z in K, velocitySqEnergy (f n z)) atTop
        (𝓝 (∫ z in K, velocitySqEnergy (g z))) ∧
      Tendsto (fun n => ∫ z in K, velocityPairProduct (f n z) (g z)) atTop
        (𝓝 (∫ z in K, velocitySqEnergy (g z)))) :
    VelocityConvergesLocally f g := by
  intro K hK
  obtain ⟨hg,hf,he,hp⟩ := mom K hK
  let μ : Measure Point := volume.restrict K
  letI : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have integ {v : Point → Vel} (h : VelocityMemL2 v μ) : Integrable v μ :=
    (h.1.integrable (by norm_num)).prodMk (h.2.integrable (by norm_num))
  refine ⟨integ hg,hf.mono (fun _ hn => integ hn),?_⟩
  have ht : Tendsto (fun n => ∫ z, velocitySqEnergy (f n z - g z) ∂μ) atTop (𝓝 0) := by
    have base := (he.sub (hp.const_mul 2)).add_const (∫ z in K, velocitySqEnergy (g z))
    have zero : (∫ z in K, velocitySqEnergy (g z)) - 2*(∫ z in K, velocitySqEnergy (g z)) +
        (∫ z in K, velocitySqEnergy (g z)) = 0 := by ring
    rw [zero] at base
    exact base.congr' (hf.mono fun n hn => (velocity_second_moment_difference hn hg).symm)
  have upper := ((ht.sqrt.const_mul 2).mul_const (Real.sqrt (μ.real univ)))
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => norm_nonneg _) ?_ (by simpa using upper)
  filter_upwards [hf] with n hn
  exact velocity_l1_second_moment_bound (μ := μ) (v := fun z => f n z-g z) ⟨hn.1.sub hg.1,hn.2.sub hg.2⟩

end TriplePointC

