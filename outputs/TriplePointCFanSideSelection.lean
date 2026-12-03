import TriplePointC
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TriplePointC.FanSideSelection
open Set Filter

/-- No continuity is needed to separate all small diagnostics from zero. -/
theorem uniform_gap (d : ℝ → ℝ)
    (cluster : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
      ∃ (j : ℕ → ℕ) (v : ℝ), StrictMono j ∧ v ≠ 0 ∧
        Tendsto (fun n => d (r (j n))) atTop (nhds v)) :
    ∃ b : ℝ, 0 < b ∧ ∀ r ∈ Ioo 0 b, b ≤ |d r| := by
  by_contra bad
  push_neg at bad
  let h (n : ℕ) := 1/((n : ℝ)+1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  choose r hr hv using (fun n : ℕ => bad (h n) (hp n))
  have ht : Tendsto h atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have rt : Tendsto r atTop (nhds 0) :=
    squeeze_zero (fun n => (hr n).1.le) (fun n => (hr n).2.le) ht
  have dt : Tendsto (fun n => d (r n)) atTop (nhds 0) :=
    squeeze_zero_norm (fun n => (hv n).le) ht
  obtain ⟨j,v,hj,hv',jt⟩ := cluster r (fun n => (hr n).1) rt
  exact hv' (tendsto_nhds_unique jt (dt.comp hj.tendsto_atTop))

/-- Continuity is required only on a punctured right neighborhood. The
    sign is chosen before the remaining positive scale is quantified. -/
theorem fixed_side (d : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (hc : ContinuousOn d (Ioo 0 R))
    (cluster : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
      ∃ (j : ℕ → ℕ) (v : ℝ), StrictMono j ∧ v ≠ 0 ∧
        Tendsto (fun n => d (r (j n))) atTop (nhds v)) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ((∀ r ∈ Ioo 0 δ, ε ≤ d r) ∨ (∀ r ∈ Ioo 0 δ, d r ≤ -ε)) := by
  obtain ⟨b,hb,gap⟩ := uniform_gap d cluster
  let δ := min R b
  have small {x : ℝ} (hx : x ∈ Ioo 0 δ) : x ∈ Ioo 0 b :=
    ⟨hx.1,lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
  have cont : ContinuousOn d (Ioo 0 δ) :=
    hc.mono (fun _ hx => ⟨hx.1,lt_of_lt_of_le hx.2 (min_le_left _ _)⟩)
  refine ⟨δ,b,lt_min hR hb,hb,?_⟩
  by_cases hpos : ∀ r ∈ Ioo 0 δ, 0 ≤ d r
  · exact Or.inl (fun r hr => by simpa only [abs_of_nonneg (hpos r hr)] using gap r (small hr))
  · push_neg at hpos
    obtain ⟨s,hs,hsd⟩ := hpos
    right
    intro r hr
    have hneg : d r ≤ 0 := by
      by_contra! hp
      obtain ⟨z,hz,hzero⟩ := isPreconnected_Ioo.intermediate_value hs hr cont
        (show (0:ℝ) ∈ Icc (d s) (d r) from ⟨hsd.le, hp.le⟩)
      have hg := gap z (small hz)
      rw [hzero,abs_zero] at hg
      exact (not_le_of_gt hb) hg
    have hg := gap r (small hr)
    rw [abs_of_nonpos hneg] at hg
    linarith

/-- The scale-selection conclusion of the actual conjecture is enough when
    the scalar observable passes to each allowed strong local limit. -/
theorem fixed_side_of_allowed_tangents (W : Flow) (p : Point) (c : Vel) (d : ℝ → ℝ)
    (obs : (Point → Vel) → ℝ) {R : ℝ} (hR : 0 < R) (hc : ContinuousOn d (Ioo 0 R))
    (selection : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
      ∃ (j : ℕ → ℕ) (G : Point → Vel), StrictMono j ∧ Profile.Allowed c G ∧
        VelocityConvergesLocally (fun n => blowup W p c (r (j n))) G)
    (observable : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
      ∀ G, Profile.Allowed c G → VelocityConvergesLocally (fun n => blowup W p c (r n)) G →
        obs G ≠ 0 ∧ Tendsto (fun n => d (r n)) atTop (nhds (obs G))) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ((∀ r ∈ Ioo 0 δ, ε ≤ d r) ∨ (∀ r ∈ Ioo 0 δ, d r ≤ -ε)) := by
  apply fixed_side d hR hc
  intro r hr rt
  obtain ⟨j,G,hj,hG,hconv⟩ := selection r hr rt
  obtain ⟨hn,ht⟩ := observable (r ∘ j) (fun n => hr _) (rt.comp hj.tendsto_atTop) G hG hconv
  exact ⟨j,obs G,hj,hn,ht⟩

end TriplePointC.FanSideSelection
