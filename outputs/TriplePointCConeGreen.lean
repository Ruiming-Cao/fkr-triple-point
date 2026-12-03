import TriplePointCEntropyFlux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.Profile

open Set MeasureTheory

/-- A rectangular divergence identity from two applications of the
    fundamental theorem and Fubini, with only slice derivatives required. -/
theorem rectangle_slice_green (P Q X Y : Plane → ℝ) {r R a b : ℝ}
    (hr : r ≤ R) (hab : a ≤ b)
    (hX : ContinuousOn X (Icc r R ×ˢ Icc a b))
    (hY : ContinuousOn Y (Icc r R ×ˢ Icc a b))
    (hP : ∀ ρ ∈ Icc r R, ∀ s ∈ Icc a b,
      HasDerivAt (fun x => P (x,s)) (X (ρ,s)) ρ)
    (hQ : ∀ ρ ∈ Icc r R, ∀ s ∈ Icc a b,
      HasDerivAt (fun y => Q (ρ,y)) (Y (ρ,s)) s) :
    (∫ z in Ioc r R ×ˢ Ioc a b, X z+Y z ∂planeMeasure) =
      (∫ s in a..b, P (R,s)-P (r,s))+(∫ ρ in r..R, Q (ρ,b)-Q (ρ,a)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc r R)
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hi (f : Plane → ℝ) (hf : ContinuousOn f (Icc r R ×ˢ Icc a b)) :
      Integrable f (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict]
    apply (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have sliceX (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ ρ, X (ρ,s) ∂μ) = P (R,s)-P (r,s) := by
    rw [show (∫ ρ, X (ρ,s) ∂μ) = ∫ ρ in r..R, X (ρ,s) from
      (intervalIntegral.integral_of_le hr).symm]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro ρ hρ
      exact hP ρ (by simpa [uIcc_of_le hr] using hρ) s hs
    · apply ContinuousOn.intervalIntegrable_of_Icc hr
      exact hX.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hs⟩)
  have sliceY (ρ : ℝ) (hρ : ρ ∈ Icc r R) :
      (∫ s, Y (ρ,s) ∂ν) = Q (ρ,b)-Q (ρ,a) := by
    rw [show (∫ s, Y (ρ,s) ∂ν) = ∫ s in a..b, Y (ρ,s) from
      (intervalIntegral.integral_of_le hab).symm]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      exact hQ ρ hρ s (by simpa [uIcc_of_le hab] using hs)
    · apply ContinuousOn.intervalIntegrable_of_Icc hab
      exact hY.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hρ,hs⟩)
  unfold planeMeasure
  rw [← Measure.prod_restrict]
  change (∫ z, X z+Y z ∂μ.prod ν) = _
  rw [integral_add (hi X hX) (hi Y hY),integral_prod_symm X (hi X hX),
    integral_prod Y (hi Y hY),intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hr]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => sliceX s (Ioc_subset_Icc_self hs))
  · exact setIntegral_congr_fun measurableSet_Ioc (fun ρ hρ => sliceY ρ (Ioc_subset_Icc_self hρ))

/-- Pullback of a smooth angular flux to a finite cone sector. The factor
    ρ at the vertex kills that face identically. Only the two ray terms
    survive for a test vanishing at the outer radius. -/
theorem cone_sector_green (A B : ℝ → ℝ) (φ φr φs : Plane → ℝ) {R a b : ℝ}
    (hR : 0 ≤ R) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hφ : ContinuousOn φ (Icc 0 R ×ˢ Icc a b))
    (hφr : ContinuousOn φr (Icc 0 R ×ˢ Icc a b))
    (hφs : ContinuousOn φs (Icc 0 R ×ˢ Icc a b))
    (hBr : ∀ s ∈ Icc a b, HasDerivAt B (-A s) s)
    (hdr : ∀ ρ ∈ Icc 0 R, ∀ s ∈ Icc a b,
      HasDerivAt (fun x => φ (x,s)) (φr (ρ,s)) ρ)
    (hds : ∀ ρ ∈ Icc 0 R, ∀ s ∈ Icc a b,
      HasDerivAt (fun y => φ (ρ,y)) (φs (ρ,s)) s)
    (houter : ∀ s ∈ Icc a b, φ (R,s)=0) :
    (∫ z in Ioc 0 R ×ˢ Ioc a b, z.1*A z.2*φr z+B z.2*φs z ∂planeMeasure) =
      ∫ ρ in (0:ℝ)..R, B b*φ (ρ,b)-B a*φ (ρ,a) := by
  let X := fun z : Plane => A z.2*φ z+z.1*A z.2*φr z
  let Y := fun z : Plane => -A z.2*φ z+B z.2*φs z
  have hAc := hA.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (Icc (0:ℝ) R ×ˢ Icc a b) (Icc a b) from fun _ hx => hx.2)
  have hBc := hB.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (Icc (0:ℝ) R ×ˢ Icc a b) (Icc a b) from fun _ hx => hx.2)
  have hx : ContinuousOn X (Icc 0 R ×ˢ Icc a b) :=
    (hAc.mul hφ).add ((continuous_fst.continuousOn.mul hAc).mul hφr)
  have hy : ContinuousOn Y (Icc 0 R ×ˢ Icc a b) :=
    (hAc.neg.mul hφ).add (hBc.mul hφs)
  have hg := rectangle_slice_green (fun z => z.1*A z.2*φ z)
    (fun z => B z.2*φ z) X Y hR hab hx hy (fun ρ hρ s hs => by
      convert (((hasDerivAt_id ρ).mul_const (A s)).mul (hdr ρ hρ s hs)) using 1 <;>
        dsimp [X] <;> ring) (fun ρ hρ s hs => by
      exact (hBr s hs).mul (hds ρ hρ s hs))
  have hsum : (fun z : Plane => X z+Y z) =
      (fun z => z.1*A z.2*φr z+B z.2*φs z) := by funext z; dsimp [X,Y]; ring
  rw [hsum] at hg
  have hz : (∫ s in a..b, R*A s*φ (R,s)-0*A s*φ (0,s))=0 := by
    calc
      _ = ∫ _s in a..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        change R*A s*φ (R,s)-0*A s*φ (0,s)=0
        rw [houter s (by simpa [uIcc_of_le hab] using hs)]
        ring
      _ = 0 := by simp
  simpa only [hz,zero_add] using hg

end TriplePointC.Profile
