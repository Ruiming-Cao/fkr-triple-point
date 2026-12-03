import TriplePointC
import TriplePointCProfileValue

noncomputable section
namespace TriplePointC
open Set MeasureTheory Filter
open scoped Topology Pointwise ENNReal

/-- The compact envelope contains the dilation of K by every factor in [1,2]. -/
def dilationEnvelope (K : Set Point) : Set Point :=
  (fun p : ℝ × Point => p.1 • p.2) '' (Icc 1 2 ×ˢ K)

theorem isCompact_dilationEnvelope {K : Set Point} (hK : IsCompact K) :
    IsCompact (dilationEnvelope K) :=
  (isCompact_Icc.prod hK).image (continuous_fst.smul continuous_snd)

private theorem smul_subset_envelope (K : Set Point) {a : ℝ} (ha : a ∈ Icc 1 2) :
    a • K ⊆ dilationEnvelope K := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(a,z),⟨ha,hz⟩,rfl⟩

private theorem scaled_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (l r : ℝ≥0∞) (hr : r≠⊤) :
    (l • μ).prod (r • ν)=(l*r) • (μ.prod ν) := by
  ext s hs
  simp only [Measure.prod_apply hs,Measure.smul_apply,smul_eq_mul,lintegral_smul_measure]
  rw [lintegral_const_mul' r _ hr]
  ring

/-- The pushforward of spacetime Lebesgue measure is obtained by applying
    the one-dimensional change of variables to the three coordinates. -/
theorem volume_map_dilate {a : ℝ} (ha : 0<a) :
    Measure.map (fun z : Point => a • z) volume =
      (ENNReal.ofReal a⁻¹)^3 • (volume : Measure Point) := by
  let S := fun x : ℝ => a*x
  have hm : Measurable S := measurable_const.mul measurable_id
  have h := Real.map_volume_mul_left ha.ne'
  rw [abs_of_pos (inv_pos.mpr ha)] at h
  change Measure.map (Prod.map (Prod.map S S) S)
    (((volume : Measure ℝ).prod volume).prod volume) = _
  rw [← Measure.map_prod_map _ _ (hm.prodMap hm) hm,← Measure.map_prod_map _ _ hm hm]
  change ((Measure.map (a*·) volume).prod (Measure.map (a*·) volume)).prod
    (Measure.map (a*·) volume)=_
  rw [h,scaled_prod _ _ _ _ ENNReal.ofReal_ne_top,scaled_prod _ _ _ _ ENNReal.ofReal_ne_top]
  rw [pow_succ,pow_two]
  rfl

/-- The pullback is integrable on K even when the original field is
    integrable only on the compact dilation envelope. -/
theorem integrableOn_dilate_envelope {K : Set Point} (hK : IsCompact K)
    {f : Point → Vel} (hf : IntegrableOn f (dilationEnvelope K) volume)
    {a : ℝ} (ha : a ∈ Icc 1 2) : IntegrableOn (fun z => f (a • z)) K volume := by
  have hpos := zero_lt_one.trans_le ha.1
  let e : Point ≃ᵐ Point := (Homeomorph.smul (Units.mk0 a hpos.ne')).toMeasurableEquiv
  have hi' := (integrable_indicator_iff (isCompact_dilationEnvelope hK).measurableSet).mpr hf
  have hi : Integrable (fun z : Point => (dilationEnvelope K).indicator f (a • z)) volume := by
    change Integrable (((dilationEnvelope K).indicator f) ∘ e) volume
    apply (integrable_map_equiv (μ:=volume) e ((dilationEnvelope K).indicator f)).mp
    change Integrable _ (Measure.map (fun z : Point => a • z) volume)
    rw [volume_map_dilate hpos]
    exact hi'.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  apply hi.integrableOn.congr_fun _ hK.measurableSet
  intro z hz
  exact indicator_of_mem (smul_subset_envelope K ha ⟨z,hz,rfl⟩) f

/-- The exact three-dimensional Jacobian followed by the comparison with
    the common compact envelope. -/
theorem dilation_error_integral (K : Set Point) (f : Point → ℝ)
    (hf : IntegrableOn f (dilationEnvelope K) volume) (hpos : ∀ z, 0≤f z)
    {a : ℝ} (ha : a ∈ Icc 1 2) :
    (∫ z in K, f (a • z)) = (a^3)⁻¹*(∫ z in a • K, f z) ∧
    (∫ z in K, f (a • z)) ≤ ∫ z in dilationEnvelope K, f z := by
  have hp := zero_lt_one.trans_le ha.1
  let e : Point ≃ᵐ Point := (Homeomorph.smul (Units.mk0 a hp.ne')).toMeasurableEquiv
  have he : (∫ z in K, f (a • z)) = (a^3)⁻¹*(∫ z in a • K, f z) := by
    calc
      _ = ∫ z in e ⁻¹' (e.symm ⁻¹' K), f (e z) := by simp [← preimage_comp]; rfl
      _ = ∫ z in e.symm ⁻¹' K, f z ∂Measure.map (fun z : Point => a • z) volume :=
        (setIntegral_map_equiv _ _ _).symm
      _ = _ := by
        have hset : e.symm ⁻¹' K = a • K := by
          ext z
          rw [mem_smul_set_iff_inv_smul_mem₀ hp.ne']
          rfl
        rw [hset,volume_map_dilate hp]
        simp [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),inv_pow]
  refine ⟨he,?_⟩
  rw [he]
  have hle : (a^3)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha.1)
  exact (mul_le_of_le_one_left (integral_nonneg hpos) hle).trans
    (setIntegral_mono_set hf (ae_of_all _ hpos) (ae_of_all _ (smul_subset_envelope K ha)))

/-- Arbitrarily varying dilation factors in [1,2] preserve local strong
    convergence to the same positively zero-homogeneous field. -/
theorem velocity_converges_locally_dilate {F : ℕ → Point → Vel} {G : Point → Vel}
    (h : VelocityConvergesLocally F G) (hom : ∀ a : ℝ, 0<a → ∀ z : Point, G (a • z)=G z)
    (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Icc 1 2) :
    VelocityConvergesLocally (fun n z => F n (a n • z)) G := by
  intro K hK
  obtain ⟨hG,hF,hE⟩ := h (dilationEnvelope K) (isCompact_dilationEnvelope hK)
  refine ⟨(h K hK).1,hF.mono (fun n hn => integrableOn_dilate_envelope hK hn (ha n)),?_⟩
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun z => norm_nonneg _)
    _ hE
  filter_upwards [hF] with n hn
  have hh := (dilation_error_integral K (fun z => ‖F n z-G z‖)
    (hn.sub hG).norm (fun _ => norm_nonneg _) (ha n)).2
  simpa only [hom (a n) (zero_lt_one.trans_le (ha n).1)] using hh

theorem configuration_velocity_dilate {c : Vel} (A : Profile.Configuration c)
    {F : ℕ → Point → Vel} (h : VelocityConvergesLocally F (fun z => A.value z.1))
    (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Icc 1 2) :
    VelocityConvergesLocally (fun n z => F n (a n • z)) (fun z => A.value z.1) :=
  velocity_converges_locally_dilate h (fun _ hr z => A.value_scale hr z.1) a ha

end TriplePointC
