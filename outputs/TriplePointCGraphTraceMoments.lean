import TriplePointCModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC
open MeasureTheory Filter Set

/-- For the conormal (1,-k,-h) in (x,y,t), k=S_y and h=S_t. -/
def graphCurl (k u v : ℝ) := v+k*u
def graphMom (h k u v : ℝ) := u^2/2-k*v-h*u
def graphEnt (h k u v : ℝ) := u^3/3-v^2/2-k*u*v-h*u^2/2

/-- Progress is retained in the original reactive momentum. -/
theorem graph_normal_flux_square (h k u v lam : ℝ) :
    (u-(h-k^2))^2+lam = 2*((graphMom h k u v+lam/2)+k*graphCurl k u v)+(h-k^2)^2 := by
  dsimp [graphMom,graphCurl]
  ring

private theorem graph_integrated_square {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (h k : ℝ) (u v lam : α → ℝ)
    (hm : Integrable (fun x => graphMom h k (u x) (v x)+lam x/2) μ)
    (hc : Integrable (fun x => graphCurl k (u x) (v x)) μ) :
    (∫ x, (u x-(h-k^2))^2+lam x ∂μ) =
      2*((∫ x, graphMom h k (u x) (v x)+lam x/2 ∂μ)+k*(∫ x, graphCurl k (u x) (v x) ∂μ))+
      (h-k^2)^2 := by
  have hkc : Integrable (fun x => k*graphCurl k (u x) (v x)) μ := hc.const_mul k
  have hs : Integrable (fun x => 2*((graphMom h k (u x) (v x)+lam x/2)+k*graphCurl k (u x) (v x))) μ :=
    (hm.add hkc).const_mul 2
  have eqf : (fun x => (u x-(h-k^2))^2+lam x) =
      (fun x => 2*((graphMom h k (u x) (v x)+lam x/2)+k*graphCurl k (u x) (v x))+(h-k^2)^2) :=
    funext fun x => graph_normal_flux_square h k (u x) (v x) (lam x)
  rw [eqf]
  rw [integral_add hs (integrable_const _),integral_const_mul,integral_add hm hkc,integral_const_mul]
  simp

/-- The two sides may live on different probability spaces. The reactive version
    matches the sum of the centered second moment and the progress mean. -/
theorem graph_two_sided_square {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h k : ℝ) (u v lam : α → ℝ) (U V Λ : β → ℝ)
    (hm : Integrable (fun x => graphMom h k (u x) (v x)+lam x/2) μ)
    (hc : Integrable (fun x => graphCurl k (u x) (v x)) μ)
    (hM : Integrable (fun x => graphMom h k (U x) (V x)+Λ x/2) ν)
    (hC : Integrable (fun x => graphCurl k (U x) (V x)) ν)
    (mom : (∫ x, graphMom h k (u x) (v x)+lam x/2 ∂μ) =
      ∫ x, graphMom h k (U x) (V x)+Λ x/2 ∂ν)
    (curl : (∫ x, graphCurl k (u x) (v x) ∂μ) = ∫ x, graphCurl k (U x) (V x) ∂ν) :
    (∫ x, (u x-(h-k^2))^2+lam x ∂μ) = ∫ x, (U x-(h-k^2))^2+Λ x ∂ν := by
  rw [graph_integrated_square h k u v lam hm hc, graph_integrated_square h k U V Λ hM hC, mom, curl]

/-- The interval between conjugate roots is essential to the support conclusion.
    Its endpoints include the double root when the radius is zero. -/
theorem graph_trace_endpoint_support {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (u : α → ℝ) (m r : ℝ)
    (hi : Integrable (fun x => (u x-m)^2) μ) (band : ∀ᵐ x ∂μ, |u x-m|≤r)
    (moment : (∫ x, (u x-m)^2 ∂μ)=r^2) :
    ∀ᵐ x ∂μ, u x=m-r ∨ u x=m+r := by
  have hdiff : Integrable (fun x => r^2-(u x-m)^2) μ := (integrable_const _).sub hi
  have hn : 0 ≤ᵐ[μ] (fun x => r^2-(u x-m)^2) := by
    filter_upwards [band] with x hx
    exact sub_nonneg.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hz : (∫ x, r^2-(u x-m)^2 ∂μ)=0 := by rw [integral_sub (integrable_const _) hi,moment]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hdiff).mp hz] with x hx
  change r^2-(u x-m)^2=0 at hx
  have hp : (u x-(m-r))*(u x-(m+r))=0 := by nlinarith only [hx]
  rcases mul_eq_zero.mp hp with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- The mean identifies the upper endpoint mass once support on two roots is known. -/
theorem graph_upper_atom_from_mean {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {u : α → ℝ} (hu : Measurable u) {l b : ℝ} (hlb : l<b)
    (hs : ∀ᵐ x ∂μ, u x=l ∨ u x=b) :
    μ.real {x | u x=b} = ((∫ x, u x ∂μ)-l)/(b-l) := by
  classical
  let A := {x | u x=b}
  have hA : MeasurableSet A := hu (measurableSet_singleton b)
  have hi : Integrable (A.indicator (fun _ : α => b-l)) μ := (integrable_const _).indicator hA
  have hrep : u =ᵐ[μ] (fun x => l+A.indicator (fun _ : α => b-l) x) := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ A
    · have hb : u x=b := h
      simp [h,hb]
    · have hb : u x≠b := h
      simp [h,hx.resolve_right hb]
  have hm : (∫ x, u x ∂μ)=l+μ.real A*(b-l) := by
    rw [integral_congr_ae hrep,integral_add (integrable_const _) hi,integral_indicator hA,setIntegral_const]
    simp [smul_eq_mul]
  rw [eq_div_iff (sub_ne_zero.mpr hlb.ne')]
  linarith only [hm]

/-- A single deterministic longitudinal trace can be recovered from its centered
    square by choosing the side of the characteristic speed. -/
theorem graph_trace_signed_root (u m : ℝ) :
    (m≤u → u=m+Real.sqrt ((u-m)^2)) ∧ (u≤m → u=m-Real.sqrt ((u-m)^2)) := by
  rw [Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · intro h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring

def graphNormalRelativeEntropy (h k u v U V : ℝ) : ℝ :=
    graphEnt h k u v-graphEnt h k U V-U*(graphMom h k u v-graphMom h k U V)
      +V*(graphCurl k u v-graphCurl k U V)

/-- Normal relative entropy after eliminating both conservation fluxes. -/
theorem graph_entropy_square (h k u v U V : ℝ) :
    graphNormalRelativeEntropy h k u v U V =
      -(3*(h-k^2)-2*u-U)*(u-U)^2/6-((v-V)+k*(u-U))^2/2 := by
  dsimp [graphNormalRelativeEntropy,graphEnt,graphMom,graphCurl]
  ring

theorem graph_fast_speed_margin {h k u U : ℝ} (hh : 53/4≤h) (hk : |k|≤3)
    (hu : u≤5) (hU : U≤21/10) : 13/20≤3*(h-k^2)-2*u-U := by
  have hk2 := pow_le_pow_left₀ (abs_nonneg k) hk 2
  rw [sq_abs] at hk2
  linarith

/-- On a fast graph a nonnegative incoming relative-entropy mean fixes both
    velocity components without assuming any one-sided longitudinal trace. -/
theorem graph_fast_trace_rigidity {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h k U V : ℝ) (u v : α → ℝ)
    (hfast : ∀ᵐ x ∂μ, 0 < 3*(h-k^2)-2*u x-U)
    (hi : Integrable (fun x => graphNormalRelativeEntropy h k (u x) (v x) U V) μ)
    (hs : 0 ≤ ∫ x, graphNormalRelativeEntropy h k (u x) (v x) U V ∂μ) :
    ∀ᵐ x ∂μ, u x=U ∧ v x=V := by
  have hsign : 0 ≤ᵐ[μ] (fun x => -graphNormalRelativeEntropy h k (u x) (v x) U V) := by
    filter_upwards [hfast] with x hx
    change 0 ≤ -graphNormalRelativeEntropy h k (u x) (v x) U V
    rw [graph_entropy_square]
    nlinarith only [mul_nonneg hx.le (sq_nonneg (u x-U)),sq_nonneg ((v x-V)+k*(u x-U))]
  have hzero : (∫ x, -graphNormalRelativeEntropy h k (u x) (v x) U V ∂μ)=0 :=
    le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg_of_ae hsign)
  have he := (integral_eq_zero_iff_of_nonneg_ae hsign hi.neg).mp hzero
  filter_upwards [he,hfast] with x hx hf
  change -graphNormalRelativeEntropy h k (u x) (v x) U V=0 at hx
  rw [graph_entropy_square] at hx
  have hu : u x=U := by
    by_contra hn
    nlinarith only [hx,mul_pos hf (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),sq_nonneg ((v x-V)+k*(u x-U))]
  refine ⟨hu,?_⟩
  rw [hu] at hx
  simp at hx
  linarith

/-- Square completion includes the transverse speed and the slope of the test graph. -/
theorem graph_window_flux_square (C b k w v : ℝ) :
    (C-b)*w^2/2-v^2/2-k*w*v=(C+k^2-b)*w^2/2-(v+k*w)^2/2 := by ring

/-- Rational margins for the truncated and original graph families. The certified
    bounds remain valid for all earlier times since the gap decreases with time. -/
theorem graph_two_barrier_margins {t T γ d : ℝ} (ht : t≤T) (hT : T≤1/14)
    (hγ : -1.50343+1.25*t≤γ) :
    (0.194≤d → (-1.497+(3+(7/5:ℝ)^2)*t-(7/5)*d)+0.00017≤γ) ∧
    (0.243≤d → (-1.497+(121/30+(17/10:ℝ)^2)*t-(17/10)*d)+0.00143≤γ) := by
  constructor <;> intro hd <;> linarith

end TriplePointC

