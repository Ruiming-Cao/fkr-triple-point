import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
namespace TriplePointC.ScaleCrossing

/-- Points approached by sets from arbitrarily fine scales. -/
def clusterSet {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) : Set X :=
  ⋂ N : ℕ, closure (⋃ n ≥ N, S n)

theorem clusterSet_closed {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) :
    IsClosed (clusterSet S) := isClosed_iInter fun _ => isClosed_closure

/-- Every compact probe that hits each scale also hits the closed limiting set. -/
theorem compact_hits_cluster {X : Type*} [MetricSpace X] {D : Set X} (hD : IsCompact D)
    {S : ℕ → Set X} (hits : ∀ n, ∃ z ∈ D, z ∈ S n) :
    ∃ z ∈ D, z ∈ clusterSet S := by
  choose z hz hS using hits
  obtain ⟨p, hp, k, hk, ht⟩ := hD.tendsto_subseq hz
  refine ⟨p, hp, mem_iInter.mpr (fun N => ?_)⟩
  apply mem_closure_of_tendsto ht
  filter_upwards [hk.tendsto_atTop.eventually_ge_atTop N] with n hn
  exact mem_iUnion.mpr ⟨k n, mem_iUnion.mpr ⟨hn, hS (k n)⟩⟩

/-- In a rectangle apply this to the image of any continuous path from
    the outer side to the central side. The threshold may depend on scale. -/
theorem crossing_probe_hits_limit {X : Type*} [MetricSpace X] {R D : Set X}
    (hD : IsCompact D) (hc : IsPreconnected D) (hsub : D ⊆ R)
    (f : ℕ → X → ℝ) (level : ℕ → ℝ)
    (hf : ∀ n, ContinuousOn (f n) D) {a b : X} (ha : a ∈ D) (hb : b ∈ D)
    (hs : ∀ n, f n a ≤ level n ∧ level n ≤ f n b) :
    ∃ p ∈ D, p ∈ clusterSet (fun n => {z | z ∈ R ∧ f n z = level n}) := by
  apply compact_hits_cluster hD
  intro n
  obtain ⟨p, hp, he⟩ := hc.intermediate_value ha hb (hf n) (hs n)
  exact ⟨p, hp, hsub hp, he⟩

/-- Every neighbourhood of a limit point contains witnesses at unbounded scales. -/
theorem nearby_level_witness {X : Type*} [TopologicalSpace X] {S : ℕ → Set X}
    {p : X} (hp : p ∈ clusterSet S) {U : Set X} (hu : IsOpen U) (hpu : p ∈ U)
    (N : ℕ) : ∃ n ≥ N, ∃ q ∈ U, q ∈ S n := by
  have ht := mem_iInter.mp hp N
  obtain ⟨q, hqU, hq⟩ := mem_closure_iff.mp ht U hu hpu
  obtain ⟨n, hn⟩ := mem_iUnion.mp hq
  obtain ⟨hN, hqn⟩ := mem_iUnion.mp hn
  exact ⟨n,hN,q,hqU,hqn⟩

open MeasureTheory

/-- A contrast of two normalized half-box averages forces mean deviation
    on their equal-weight union, with no bound on the observed field. -/
theorem contrast_forces_deviation {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {u : X → ℝ}
    (hu : Integrable u μ) (hv : Integrable u ν) (m j : ℝ)
    (hj : j ≤ (∫ z, u z ∂μ) - ∫ z, u z ∂ν) :
    j/2 ≤ ((∫ z, |u z-m| ∂μ) + ∫ z, |u z-m| ∂ν)/2 := by
  have bound (ρ : Measure X) [IsProbabilityMeasure ρ] (hr : Integrable u ρ) :
      |(∫ z, u z ∂ρ) - m| ≤ ∫ z, |u z-m| ∂ρ := by
    have h := abs_integral_le_integral_abs (μ := ρ) (f := fun z => u z-m)
    simpa [integral_sub hr (integrable_const m)] using h
  have hleft := (le_abs_self ((∫ z, u z ∂μ)-m)).trans (bound μ hu)
  have hright := (neg_le_abs ((∫ z, u z ∂ν)-m)).trans (bound ν hv)
  linarith

end TriplePointC.ScaleCrossing
