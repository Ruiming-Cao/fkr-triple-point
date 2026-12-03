import TriplePointC

noncomputable section
namespace TriplePointC
open Set MeasureTheory Filter
open scoped Topology

/-- Cost of comparing a scalar trace and a constant on one measured subregion. -/
theorem trace_region_cost {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Set α} (hfin : μ A < ⊤)
    {u : α → ℝ} (hu : IntegrableOn u A μ) (l s : ℝ) :
    μ.real A * |l-s| ≤ (∫ z in A, |u z-l| ∂μ) + ∫ z in A, |u z-s| ∂μ := by
  have hc (v : ℝ) : IntegrableOn (fun _ : α => v) A μ :=
    integrableOn_const.mpr (Or.inr hfin)
  have cmp := integral_mono (hc |l-s|) (((hu.sub (hc l)).abs).add ((hu.sub (hc s)).abs))
    (fun z => show |l-s| ≤ |u z-l| + |u z-s| by
      simpa only [abs_sub_comm l (u z)] using abs_sub_le l (u z) s)
  rw [setIntegral_const, smul_eq_mul] at cmp
  simpa only [Pi.add_apply, integral_add (hu.sub (hc l)).abs (hu.sub (hc s)).abs] using cmp

private theorem glue_trace_costs {a b c d e ea eb da db dk : ℝ}
    (ht : a ≤ b+c) (hl : b ≤ d) (hr : c ≤ e)
    (ha : d ≤ ea+da) (hb : e ≤ eb+db) (hk : da+db ≤ dk) :
    a ≤ dk+ea+eb := by linarith

/-- Two disjoint regions can move between scales. Errors on each region are L¹ errors,
    and the guaranteed mass is the smaller of the two regional masses. -/
theorem two_region_contrast {α : Type*} [MeasurableSpace α] {μ : Measure α} {K A B : Set α} (hK : μ K < ⊤)
    (hA : A ⊆ K) (hB : B ⊆ K) (hmB : MeasurableSet B) (hdis : Disjoint A B)
    {u : α → ℝ} (hu : IntegrableOn u K μ) {m : ℝ} (hm : 0 ≤ m)
    (hmA : m ≤ μ.real A) (hmB' : m ≤ μ.real B) (l h s : ℝ) :
    m * |l-h| ≤ (∫ z in K, |u z-s| ∂μ) + (∫ z in A, |u z-l| ∂μ) + ∫ z in B, |u z-h| ∂μ := by
  have h₁ := trace_region_cost ((measure_mono hA).trans_lt hK) (hu.mono_set hA) l s
  have h₂ := trace_region_cost ((measure_mono hB).trans_lt hK) (hu.mono_set hB) h s
  have hD : IntegrableOn (fun z => |u z-s|) K μ :=
    (hu.sub (integrableOn_const.mpr (Or.inr hK) : IntegrableOn (fun _ : α => s) K μ)).abs
  have subAB : (A ∪ B : Set α) ≤ᵐ[μ] K :=
    Eventually.of_forall fun _ => fun hz => (union_subset hA hB) hz
  have huAB : (∫ z in A, |u z-s| ∂μ) + (∫ z in B, |u z-s| ∂μ) ≤ ∫ z in K, |u z-s| ∂μ :=
    (setIntegral_union hdis hmB (hD.mono_set hA) (hD.mono_set hB)).symm.le.trans
      (setIntegral_mono_set hD (Eventually.of_forall (fun z => abs_nonneg (u z-s))) subAB)
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le l s h) hm
  rw [abs_sub_comm s h, mul_add] at ht
  exact glue_trace_costs ht (mul_le_mul_of_nonneg_right hmA (abs_nonneg (l-s)))
    (mul_le_mul_of_nonneg_right hmB' (abs_nonneg (h-s))) h₁ h₂ huAB

/-- The contrast budget persists in a strong local L¹ tangent. Both the regions and
    their shapes may depend on the index. The observable includes either velocity component. -/
theorem tangent_observable_contrast {f : ℕ → Point → Vel} {g : Point → Vel}
    (conv : VelocityConvergesLocally f g) {K : Set Point} (hK : IsCompact K)
    {o : Vel → ℝ} (ho : LipschitzWith 1 o) (ho0 : o 0 = 0)
    {A B : ℕ → Set Point} {m l h ε : ℝ} (hm : 0 ≤ m)
    (regions : ∀ᶠ n in atTop, A n ⊆ K ∧ B n ⊆ K ∧ MeasurableSet (B n) ∧
      Disjoint (A n) (B n) ∧ m ≤ volume.real (A n) ∧ m ≤ volume.real (B n))
    (errors : ∀ᶠ n in atTop, (∫ z in A n, |o (f n z)-l|) +
      (∫ z in B n, |o (f n z)-h|) ≤ ε) (s : ℝ) :
    m*|l-h| ≤ (∫ z in K, |o (g z)-s|) + ε := by
  obtain ⟨hg, hf, ht⟩ := conv K hK
  have projection {v : Point → Vel} (hv : IntegrableOn v K) :
      IntegrableOn (fun z => o (v z)) K := by
    apply hv.norm.mono' (ho.continuous.comp_aestronglyMeasurable hv.1)
    exact Eventually.of_forall fun z => by
      simpa [ho0, dist_zero_right] using ho.dist_le_mul (v z) 0
  have hc : IntegrableOn (fun _ : Point => s) K := integrableOn_const.mpr (Or.inr hK.measure_lt_top)
  have hg' : IntegrableOn (fun z => |o (g z)-s|) K := ((projection hg).sub hc).abs
  have lower : ∀ᶠ n in atTop, m*|l-h| - ((∫ z in K, |o (g z)-s|) + ε) ≤
      ∫ z in K, ‖f n z-g z‖ := by
    filter_upwards [hf, regions, errors] with n hn hr he
    obtain ⟨ha,hb,hmb,hd,ham,hbm⟩ := hr
    have c := two_region_contrast hK.measure_lt_top ha hb hmb hd (projection hn) hm ham hbm l h s
    have d : IntegrableOn (fun z => ‖f n z-g z‖) K := (hn.sub hg).norm
    have tt : (∫ z in K, |o (f n z)-s|) ≤
        (∫ z in K, ‖f n z-g z‖) + ∫ z in K, |o (g z)-s| := by
      rw [← integral_add d hg']
      apply integral_mono (((projection hn).sub hc).abs) (d.add hg')
      intro z
      apply (abs_sub_le (o (f n z)) (o (g z)) s).trans
      apply add_le_add_right
      simpa [Real.dist_eq, dist_eq_norm] using ho.dist_le_mul (f n z) (g z)
    linarith
  linarith [ge_of_tendsto ht lower]

/-- Fixed base point and frame. The conclusion excludes almost-everywhere constant
    observations even when the two witness sets vary through the blowup sequence. -/
theorem fixed_center_observable_nonconstant (W : Flow) (p : Point) (c : Vel)
    (r : ℕ → ℝ) {g : Point → Vel} (conv : VelocityConvergesLocally (fun n => blowup W p c (r n)) g)
    {K : Set Point} (hK : IsCompact K) {o : Vel → ℝ} (ho : LipschitzWith 1 o) (ho0 : o 0 = 0)
    {A B : ℕ → Set Point} {m l h ε : ℝ} (hm : 0 ≤ m) (gap : ε < m*|l-h|)
    (regions : ∀ᶠ n in atTop, A n ⊆ K ∧ B n ⊆ K ∧ MeasurableSet (B n) ∧
      Disjoint (A n) (B n) ∧ m ≤ volume.real (A n) ∧ m ≤ volume.real (B n))
    (errors : ∀ᶠ n in atTop, (∫ z in A n, |o (blowup W p c (r n) z)-l|) +
      (∫ z in B n, |o (blowup W p c (r n) z)-h|) ≤ ε) :
    ¬ ∃ s : ℝ, ∀ᵐ z ∂volume.restrict K, o (g z) = s := by
  rintro ⟨s,hs⟩
  have hbudget := tangent_observable_contrast conv hK ho ho0 hm regions errors s
  have heq : (∫ z in K, |o (g z)-s|) = 0 := by
    calc
      _ = ∫ _ : Point in K, (0 : ℝ) := integral_congr_ae (hs.mono fun z hz => by simp [hz])
      _ = 0 := by simp
  linarith

end TriplePointC

