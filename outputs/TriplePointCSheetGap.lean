import TriplePointCShockDirections
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace TriplePointC
open Set MeasureTheory Geometry

def graphSlope (f : ChartPoint → ℝ) (p : ChartPoint) := fderiv ℝ f p (1,0)
def graphMean (f : ChartPoint → ℝ) (p : ChartPoint) := fderiv ℝ f p (0,1)-(graphSlope f p)^2

/-- At an actual regular sheet the graph mean is the average of its two traces. -/
theorem regular_sheet_mean {u v l : Geometry.Point → ℝ} {F : ChartPoint → Geometry.Space}
    {t a : ℝ} {q : ChartPoint} (hs : ShockSheet u v l F t a) (hq : q ∈ openFace t a)
    {f : ChartPoint → ℝ} (hf : GraphGerm (sheetImage F t a) (lifted F q) f) :
    ∃ ul vl ur vr l₀ : ℝ,
      SideTrace u v l (lifted F q) {z | z.1.1 < f (yt z)} ul vl l₀ ∧
      SideTrace u v l (lifted F q) {z | f (yt z) < z.1.1} ur vr l₀ ∧
      ur < ul ∧ graphMean f (yt (lifted F q))=(ul+ur)/2 := by
  obtain ⟨ul,vl,ur,vr,l₀,hl,hr,hd,_,h⟩ := regular_sheet_graph_speed hs hq hf
  exact ⟨ul,vl,ur,vr,l₀,hl,hr,hd,by unfold graphMean graphSlope; linarith only [h]⟩

private theorem trace_along_path {f : ChartPoint → ℝ} {y : ℝ → ℝ} {t w : ℝ}
    (hf : DifferentiableAt ℝ f (y t,t)) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => f (y s,s)) (w*graphSlope f (y t,t)+fderiv ℝ f (y t,t) (0,1)) t := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt_of_eq t (hy.prodMk (hasDerivAt_id t)) rfl
  change HasDerivAt (fun s => f (y s,s)) (fderiv ℝ f (y t,t) (w,1)) t at hh
  have he : ((w,1) : ChartPoint) = w • ((1,0):ChartPoint) + (0,1) := by ext <;> simp
  unfold graphSlope
  simpa only [he,map_add,map_smul,smul_eq_mul] using hh

/-- Following transverse speed minus the sum of the graph slopes exactly
    cancels both slope-square contributions to the derivative of the width. -/
theorem graph_gap_derivative {L R : ChartPoint → ℝ} {y : ℝ → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ L (y t,t)) (hR : DifferentiableAt ℝ R (y t,t))
    (hy : HasDerivAt y (-(graphSlope L (y t,t)+graphSlope R (y t,t))) t) :
    HasDerivAt (fun s => R (y s,s)-L (y s,s))
      (graphMean R (y t,t)-graphMean L (y t,t)) t := by
  convert (trace_along_path hR hy).sub (trace_along_path hL hy) using 1
  unfold graphMean
  ring

/-- A closed-interval, precontact criterion. The path and graph regularity
    are required only on the open time interval; the width extends continuously
    to its endpoints. j is a lower bound on the mean of the two jump sizes. -/
theorem graph_contact_of_integrated_jumps
    (L R : ChartPoint → ℝ) (y j : ℝ → ℝ) (K t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (hj : Continuous j)
    (hcont : ContinuousOn (fun s => R (y s,s)-L (y s,s)) (Icc t₀ t₁))
    (hstart : 0 ≤ R (y t₀,t₀)-L (y t₀,t₀))
    (hreg : ∀ s ∈ Ioo t₀ t₁,
      DifferentiableAt ℝ L (y s,s) ∧ DifferentiableAt ℝ R (y s,s) ∧
      HasDerivAt y (-(graphSlope L (y s,s)+graphSlope R (y s,s))) s)
    (htr : ∀ s ∈ Ioo t₀ t₁, ∃ uL mL mR uR : ℝ,
      graphMean L (y s,s)=(uL+mL)/2 ∧ graphMean R (y s,s)=(mR+uR)/2 ∧
      mR-mL ≤ K*(R (y s,s)-L (y s,s)) ∧ 2*j s ≤ (uL-mL)+(mR-uR))
    (hbudget : R (y t₀,t₀)-L (y t₀,t₀) ≤
      ∫ s in t₀..t₁, Real.exp (-K*(s-t₀))*j s) :
    ∃ t ∈ Icc t₀ t₁, R (y t,t)=L (y t,t) := by
  let D := fun s => R (y s,s)-L (y s,s)
  let w := fun s : ℝ => Real.exp (-K*(s-t₀))
  let V := fun s : ℝ => w s*D s+∫ τ in t₀..s, w τ*j τ
  have hw (s : ℝ) : HasDerivAt w (-K*w s) s := by
    convert ((((hasDerivAt_id s).sub_const t₀).const_mul (-K)).exp) using 1
    dsimp [w]
    ring
  have hwc : Continuous w := continuous_iff_continuousAt.mpr (fun s => (hw s).continuousAt)
  have ha := hwc.mul hj
  have hi (s : ℝ) : HasDerivAt (fun z => ∫ τ in t₀..z, w τ*j τ) (w s*j s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hvc : ContinuousOn V (Icc t₀ t₁) :=
    (hwc.continuousOn.mul hcont).add ((continuous_iff_continuousAt.mpr
      (fun s => (hi s).continuousAt)).continuousOn)
  let dV := fun s => (-K*w s)*D s+w s*(graphMean R (y s,s)-graphMean L (y s,s))+w s*j s
  have hanti : AntitoneOn V (Icc t₀ t₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := dV) (convex_Icc _ _) hvc
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨hL,hR,hy⟩ := hreg s hs
      exact (((hw s).mul (graph_gap_derivative hL hR hy)).add (hi s)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨uL,mL,mR,uR,hmL,hmR,hmid,hjump⟩ := htr s hs
      have hres : graphMean R (y s,s)-graphMean L (y s,s)+j s-K*D s ≤ 0 := by
        dsimp only [D]; linarith only [hmL,hmR,hmid,hjump]
      have hp := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-K*(s-t₀))).le hres
      change w s * _ ≤ 0 at hp
      dsimp only [dV]
      linarith only [hp]
  have hv := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  change w t₁*D t₁+(∫ s in t₀..t₁, w s*j s) ≤ w t₀*D t₀+(∫ s in t₀..t₀, w s*j s) at hv
  have hone : w t₀=1 := by simp [w]
  rw [hone,one_mul,intervalIntegral.integral_same,add_zero] at hv
  change D t₀ ≤ ∫ s in t₀..t₁, w s*j s at hbudget
  have hend : D t₁ ≤ 0 := by
    by_contra! h
    linarith only [hv,hbudget,mul_pos (show 0<w t₁ from Real.exp_pos _) h]
  obtain ⟨t,ht',htD⟩ := intermediate_value_Icc' ht hcont
    (show (0:ℝ) ∈ Icc (D t₁) (D t₀) from ⟨hend,hstart⟩)
  exact ⟨t,ht',sub_eq_zero.mp htD⟩

/-- An actual regular graph point above the prescribed transverse coordinate and time. -/
def OnRegularSheet (u v l : Geometry.Point → ℝ) (S : Set Geometry.Point)
    (f : ChartPoint → ℝ) (p : ChartPoint) : Prop :=
  ∃ (F : ChartPoint → Geometry.Space) (t a : ℝ) (q : ChartPoint),
    S=sheetImage F t a ∧ ShockSheet u v l F t a ∧ q ∈ openFace t a ∧ yt (lifted F q)=p ∧
    GraphGerm (sheetImage F t a) (lifted F q) f

/-- The longitudinal components of the two strong one-sided traces. -/
def GraphTraceVelocities (u v l : Geometry.Point → ℝ) (f : ChartPoint → ℝ) (p : ChartPoint)
    (left right : ℝ) : Prop :=
  ∃ vl vr l₀ : ℝ,
    SideTrace u v l ((f p,p.1),p.2) {z | z.1.1 < f (yt z)} left vl l₀ ∧
    SideTrace u v l ((f p,p.1),p.2) {z | f (yt z) < z.1.1} right vr l₀

private theorem regular_graph_data {u v l : Geometry.Point → ℝ} {S : Set Geometry.Point}
    {f : ChartPoint → ℝ} {p : ChartPoint} (hr : OnRegularSheet u v l S f p) :
    DifferentiableAt ℝ f p ∧ ∃ ul ur : ℝ, GraphTraceVelocities u v l f p ul ur ∧
      ur<ul ∧ graphMean f p=(ul+ur)/2 := by
  obtain ⟨F,t,a,q,_,hs,hq,rfl,hg⟩ := hr
  obtain ⟨ul,vl,ur,vr,l₀,hl,hr,hd,hm⟩ := regular_sheet_mean hs hq hg
  obtain ⟨_,hvalue,O,D,_,_,hD,hp,_,hdf,_⟩ := hg
  refine ⟨(hdf.differentiableOn le_rfl _ hp).differentiableAt (hD.mem_nhds hp),
    ul,ur,⟨vl,vr,l₀,?_,?_⟩,hd,hm⟩
  · simpa only [← hvalue] using hl
  · simpa only [← hvalue] using hr

/-- A collision criterion stated for the two strong trace pairs of genuine
    regular shock sheets. The width may extend to a nonregular endpoint. -/
theorem regular_sheets_contact {u v l : Geometry.Point → ℝ} {SL SR : Set Geometry.Point}
    (L R : ChartPoint → ℝ) (y j : ℝ → ℝ) (K t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (hj : Continuous j) (hcont : ContinuousOn (fun s => R (y s,s)-L (y s,s)) (Icc t₀ t₁))
    (hstart : 0 ≤ R (y t₀,t₀)-L (y t₀,t₀))
    (htrack : ∀ s ∈ Icc t₀ t₁, ((L (y s,s),y s),s) ∈ SL ∧ ((R (y s,s),y s),s) ∈ SR)
    (hfaces : ∀ s ∈ Ioo t₀ t₁,
      OnRegularSheet u v l SL L (y s,s) ∧ OnRegularSheet u v l SR R (y s,s))
    (hy : ∀ s ∈ Ioo t₀ t₁, HasDerivAt y (-(graphSlope L (y s,s)+graphSlope R (y s,s))) s)
    (htr : ∀ s ∈ Ioo t₀ t₁, ∀ uL mL mR uR : ℝ,
      GraphTraceVelocities u v l L (y s,s) uL mL →
      GraphTraceVelocities u v l R (y s,s) mR uR →
      mR-mL ≤ K*(R (y s,s)-L (y s,s)) ∧ 2*j s ≤ (uL-mL)+(mR-uR))
    (hbudget : R (y t₀,t₀)-L (y t₀,t₀) ≤ ∫ s in t₀..t₁, Real.exp (-K*(s-t₀))*j s) :
    ∃ t ∈ Icc t₀ t₁, R (y t,t)=L (y t,t) ∧ ((L (y t,t),y t),t) ∈ SL ∩ SR := by
  suffices h : ∃ t ∈ Icc t₀ t₁, R (y t,t)=L (y t,t) by
    obtain ⟨t,ht',he⟩ := h
    exact ⟨t,ht',he,(htrack t ht').1,he ▸ (htrack t ht').2⟩
  apply graph_contact_of_integrated_jumps L R y j K t₀ t₁ ht hj hcont hstart _ _ hbudget
  · intro t h
    exact ⟨(regular_graph_data (hfaces t h).1).1,(regular_graph_data (hfaces t h).2).1,hy t h⟩
  · intro t h
    obtain ⟨uL,mL,hl,_,hml⟩ := (regular_graph_data (hfaces t h).1).2
    obtain ⟨mR,uR,hr,_,hmr⟩ := (regular_graph_data (hfaces t h).2).2
    exact ⟨uL,mL,mR,uR,hml,hmr,htr t h _ _ _ _ hl hr⟩

/-- Two differentiable graphs meeting in transverse interior while still
    ordered on both sides must have identical spatial slopes there. -/
theorem ordered_contact_tangent {L R : ChartPoint → ℝ} {y t : ℝ}
    (hL : DifferentiableAt ℝ L (y,t)) (hR : DifferentiableAt ℝ R (y,t))
    (hcontact : R (y,t)=L (y,t))
    (horder : ∀ᶠ z in nhds y, L (z,t) ≤ R (z,t)) :
    graphSlope R (y,t)=graphSlope L (y,t) := by
  have hy : HasDerivAt (fun z : ℝ => (z,t)) (1,0) y := (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
  have hmin : IsLocalMin (fun z => R (z,t)-L (z,t)) y := by
    filter_upwards [horder] with z hz
    change R (y,t)-L (y,t) ≤ R (z,t)-L (z,t)
    linarith
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero
    ((hR.hasFDerivAt.comp_hasDerivAt_of_eq y hy rfl).sub
      (hL.hasFDerivAt.comp_hasDerivAt_of_eq y hy rfl)))

end TriplePointC
