import TriplePoint

namespace TriplePoint
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

/-- For a fixed branch, disjoint partner pieces in a single h-strip share
    its length budget even when the number of partners is large. -/
theorem branch_partner_length {ι : Type*} (s : Finset ι) (piece : ι → Set ℝ)
    {b h : ℝ} (hh : 0 ≤ h) (hd : PairwiseDisjoint (s : Set ι) piece)
    (hm : ∀ i ∈ s, MeasurableSet (piece i))
    (hin : ∀ i ∈ s, piece i ⊆ Icc b (b+h)) :
    ∑ i ∈ s, volume.real (piece i) ≤ h := by
  have hfin : volume (Icc b (b+h)) < ⊤ := isCompact_Icc.measure_lt_top
  have hsub : (⋃ i ∈ s, piece i) ⊆ Icc b (b+h) :=
    iUnion_subset fun i => iUnion_subset fun hi => hin i hi
  rw [← measureReal_biUnion_finset hd hm (fun i hi => ((measure_mono (hin i hi)).trans_lt hfin).ne)]
  have hbound := measureReal_mono (μ := volume) hsub hfin.ne
  rw [Real.volume_real_Icc_of_le (by linarith : b ≤ b+h)] at hbound
  linarith

/-- The branch weights may vary independently. Bounding each row of
    disjoint partners gives h times the sum of weights, free of pair count. -/
theorem weighted_branch_rows {ι κ : Type*} (rows : Finset ι) (partners : ι → Finset κ)
    (piece : ι → κ → Set ℝ) (weight anchor : ι → ℝ) (cost : ι → κ → ℝ)
    {h : ℝ} (hh : 0 ≤ h) (hw : ∀ i ∈ rows, 0 ≤ weight i)
    (hd : ∀ i ∈ rows, PairwiseDisjoint (partners i : Set κ) (piece i))
    (hm : ∀ i ∈ rows, ∀ j ∈ partners i, MeasurableSet (piece i j))
    (hin : ∀ i ∈ rows, ∀ j ∈ partners i, piece i j ⊆ Icc (anchor i) (anchor i+h))
    (hc : ∀ i ∈ rows, ∀ j ∈ partners i, cost i j ≤ weight i*volume.real (piece i j)) :
    (∑ i ∈ rows, ∑ j ∈ partners i, cost i j) ≤ h*(∑ i ∈ rows, weight i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ j ∈ partners i, weight i*volume.real (piece i j) := Finset.sum_le_sum (hc i hi)
    _ = weight i*(∑ j ∈ partners i, volume.real (piece i j)) := (Finset.mul_sum ..).symm
    _ ≤ weight i*h := mul_le_mul_of_nonneg_left
      (branch_partner_length _ _ hh (hd i hi) (hm i hi) (hin i hi)) (hw i hi)
    _ = _ := mul_comm _ _

/-- A viscosity-uniform finite-head/tail criterion. Each fixed branch is
    bounded by a common modulus tending to zero. The remaining contact
    mass can be made uniformly small, with the finite head chosen first. -/
theorem contact_translation_of_uniform_tails {ι κ : Type*}
    (A M : ι → ℝ → ℝ) (branch : κ → ℝ → ℝ) {C D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, A i h ≤ C*h+D*M i h)
    (hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ A i h)
    (hhead : ∀ j, Tendsto (branch j) (𝓝[>] (0:ℝ)) (𝓝 0))
    (htail : ∀ η : ℝ, 0 < η → ∃ s : Finset κ,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, M i h ≤ (∑ j ∈ s, branch j h)+η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, |A i h| < ε := by
  intro ε hε
  let η := ε/(2*(D+1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨s,hs⟩ := htail η hη
  have hsum : Tendsto (fun h => ∑ j ∈ s, branch j h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tendsto_finset_sum s (fun j _ => hhead j)
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : Tendsto (fun h => C*h+D*(∑ j ∈ s, branch j h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (hid.const_mul C).add (hsum.const_mul D)
  have hcancel : η*(2*(D+1)) = ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [hA,hpos,hs,hsmall.eventually_lt_const (half_pos hε)] with h ha hp htail' hscale
  intro i
  rw [abs_of_nonneg (hp i)]
  nlinarith only [ha i,mul_le_mul_of_nonneg_left (htail' i) hD,hscale,hcancel,hη]

end
end TriplePoint
