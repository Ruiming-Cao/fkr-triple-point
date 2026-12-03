import TriplePointCWindowVariance

noncomputable section
namespace TriplePointC
open MeasureTheory Filter

private theorem anchor_sq_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : α → ℝ) (k : ℝ)
    (hu : Integrable u μ) (hs : Integrable (fun x => (u x)^2) μ) :
    Integrable (fun x => (u x-k)^2) μ := by
  have h (x : α) : (u x-k)^2=(u x)^2+(-2*k)*u x+k^2 := by ring
  simp_rw [h]
  exact (hs.add (hu.const_mul _)).add (integrable_const _)

private theorem anchor_sq_expand {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : α → ℝ) (k : ℝ)
    (hu : Integrable u μ) (hs : Integrable (fun x => (u x)^2) μ) :
    (∫ x, (u x-k)^2 ∂μ)=(∫ x, (u x)^2 ∂μ)-2*k*(∫ x, u x ∂μ)+k^2 := by
  have h (x : α) : (u x-k)^2=(u x)^2+(-2*k)*u x+k^2 := by ring
  simp_rw [h]
  have add1 := integral_add (hs.add (hu.const_mul (-2*k))) (integrable_const (k^2))
  simp only [Pi.add_apply] at add1
  rw [add1,integral_add hs (hu.const_mul _), integral_const_mul]
  simp
  ring

/-- The squared error to any anchor equals the intrinsic variance plus the
    squared offset of the window mean. -/
theorem window_anchor_decomposition {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : α → ℝ) (k : ℝ)
    (hu : Integrable u μ) (hs : Integrable (fun x => (u x)^2) μ) :
    (∫ x, (u x-k)^2 ∂μ) =
      (∫ x, (u x-(∫ y, u y ∂μ))^2 ∂μ)+((∫ y, u y ∂μ)-k)^2 := by
  rw [anchor_sq_expand μ u k hu hs, anchor_sq_expand μ u _ hu hs]
  ring

/-- An independent draw in the anchor window adds exactly its own variance
    to the squared error of the first window against the anchor mean. -/
theorem independent_window_anchor {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : α → ℝ) (v : β → ℝ)
    (hu : Integrable u μ) (hu2 : Integrable (fun x => (u x)^2) μ)
    (hv : Integrable v ν) (hv2 : Integrable (fun y => (v y)^2) ν) :
    (∫ x, ∫ y, (u x-v y)^2 ∂ν ∂μ) =
      (∫ x, (u x-(∫ y, v y ∂ν))^2 ∂μ)+(∫ y, (v y-(∫ t, v t ∂ν))^2 ∂ν) := by
  let V := ∫ y, v y ∂ν
  let B := ∫ y, (v y-V)^2 ∂ν
  have row (x : α) : (∫ y, (u x-v y)^2 ∂ν)=(u x-V)^2+B := by
    have hf (y : β) : (u x-v y)^2=(v y-u x)^2 := by ring
    simp_rw [hf]
    rw [window_anchor_decomposition ν v (u x) hv hv2]
    dsimp [V,B]
    ring
  simp_rw [row]
  rw [integral_add (anchor_sq_integrable μ u V hu hu2) (integrable_const B)]
  simp [B,V]

/-- Vanishing within-window oscillation and convergence of its mean are
    sufficient for convergence in squared norm. -/
theorem window_strong_of_mean_variance {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : ℕ → α → ℝ) (k : ℝ)
    (hu : ∀ n, Integrable (u n) μ) (hs : ∀ n, Integrable (fun x => (u n x)^2) μ)
    (hm : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (nhds k))
    (hv : Tendsto (fun n => ∫ x, (u n x-(∫ y, u n y ∂μ))^2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, (u n x-k)^2 ∂μ) atTop (nhds 0) := by
  simp_rw [fun n => window_anchor_decomposition μ (u n) k (hu n) (hs n)]
  have hc : Tendsto (fun _ : ℕ => k) atTop (nhds k) := tendsto_const_nhds
  simpa using hv.add ((hm.sub hc).pow 2)

/-- Unnormalized Lebesgue interval, with the actual mean divided by its length. -/
theorem longitudinal_interval_anchor (a b k : ℝ) (hab : a < b) (u : ℝ → ℝ)
    (hu : IntervalIntegrable u volume a b)
    (hs : IntervalIntegrable (fun x => (u x)^2) volume a b) :
    let m := (∫ x in a..b, u x)/(b-a)
    (∫ x in a..b, (u x-k)^2)=(∫ x in a..b, (u x-m)^2)+(b-a)*(m-k)^2 := by
  dsimp only
  have expand (c : ℝ) : (∫ x in a..b, (u x-c)^2) =
      (∫ x in a..b, (u x)^2) - 2*c*(∫ x in a..b, u x) + (b-a)*c^2 := by
    have eq (x : ℝ) : (u x-c)^2=(u x)^2+(-2*c)*u x+c^2 := by ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add (hs.add (hu.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add hs (hu.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [expand,expand]
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring

/-- Independent two-point oscillation measures exactly twice the cost of
    removing the best constant on a normalized window. -/
theorem window_pair_oscillation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : α → ℝ)
    (hu : Integrable u μ) (hs : Integrable (fun x => (u x)^2) μ) :
    (∫ x, ∫ y, (u x-u y)^2 ∂μ ∂μ)=2*(∫ x, (u x-(∫ y, u y ∂μ))^2 ∂μ) := by
  rw [independent_window_anchor μ μ u u hu hs hu hs, two_mul]

end TriplePointC
