import TriplePointCConnector
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace TriplePointC

open Set MeasureTheory
open scoped ContDiff

/-- The reduced plane is ordered (x,t). -/
def windowTest (ψ : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (p : Point) : ℝ :=
  ψ (p.1.1,p.2)*w p.1.2

def windowMoment (w : ℝ → ℝ) (f : Point → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in Ioo (0:ℝ) 20, f ((x,y),t)*w y

def windowPair (T : ℝ) (w : ℝ → ℝ) (f : Point → ℝ) (ψ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ t in Ioo 0 T, ∫ x, windowMoment w f x t*ψ (x,t)

theorem windowTest_admissible {T : ℝ} {ψ : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hψ : TestOn {z : ℝ × ℝ | z.2 ∈ Ioo 0 T} ψ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    TestOn {p : Point | p.2 ∈ Ioo 0 T} (windowTest ψ w) := by
  let g := fun z : (ℝ × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)
  have hg : Continuous g := by dsimp [g]; fun_prop
  let K := g '' (tsupport ψ ×ˢ tsupport w)
  have hK : IsCompact K := (hψ.2.1.prod hc).image hg
  have hsub : tsupport (windowTest ψ w) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    change ψ (p.1.1,p.2)*w p.1.2 ≠ 0 at hp
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
    exact ⟨((p.1.1,p.2),p.1.2),⟨subset_closure h₁,subset_closure h₂⟩,rfl⟩
  refine ⟨?_,hK.of_isClosed_subset (isClosed_tsupport _) hsub,?_⟩
  · exact (hψ.1.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).mul
      (hw.comp (contDiff_snd.comp contDiff_fst))
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := hsub hp
    exact hψ.2.2 hz.1

private theorem cylinder_fubini (T : ℝ) (f : Point → ℝ) (hf : IntegrableOn f (cylinder T)) :
    (∫ p in cylinder T, f p) = ∫ t in Ioo 0 T, ∫ x, ∫ y in Ioo (0:ℝ) 20, f ((x,y),t) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 20)
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hchannel : channel=univ ×ˢ Ioo (0:ℝ) 20 := by ext z; simp [channel]
  have hμ : (volume : Measure Point).restrict (cylinder T) =
      ((volume : Measure ℝ).prod ν).prod τ := by
    unfold cylinder
    rw [hchannel]
    change (((volume : Measure ℝ).prod volume).prod volume).restrict _ = _
    rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ]
  change Integrable f ((volume : Measure Point).restrict (cylinder T)) at hf
  change (∫ p, f p ∂(volume : Measure Point).restrict (cylinder T))=_
  rw [hμ] at hf ⊢
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with t ht
  exact integral_prod (fun xy => f (xy,t)) ht

/-- Fubini and pulling the longitudinal test outside the transverse integral. -/
theorem windowPair_eq_cylinder (T : ℝ) (w : ℝ → ℝ) (f : Point → ℝ) (ψ : ℝ × ℝ → ℝ)
    (hi : IntegrableOn (fun p : Point => f p*(ψ (p.1.1,p.2)*w p.1.2)) (cylinder T)) :
    windowPair T w f ψ = ∫ p in cylinder T, f p*(ψ (p.1.1,p.2)*w p.1.2) := by
  rw [cylinder_fubini _ _ hi]
  unfold windowPair windowMoment
  congr 1
  funext t
  congr 1
  funext x
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by dsimp; ring)

set_option maxHeartbeats 900000 in
/-- Exact reduced momentum identity of the selected flow with an arbitrary
    smooth longitudinal spacetime test; all product integrability follows
    from the actual momentum predicate. -/
theorem selected_window_momentum {W : Flow} {data : Data} {T : ℝ} (hW : IsSelected data T W)
    (ψ : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hw : Differentiable ℝ w)
    (htest : TestOn {p : Point | p.2 ∈ Ioo 0 T} (windowTest ψ w)) :
    windowPair T w W.u (fun z => deriv (fun t => ψ (z.1,t)) z.2)+
      windowPair T w (fun p => ((W.u p)^2+W.progress p)/2)
        (fun z => deriv (fun x => ψ (x,z.2)) z.1) =
      -windowPair T (deriv w) W.v ψ := by
  have hm : Momentum T 0 W := hW.1.2.2.2.1
  obtain ⟨hi₁,hi₂,hi₃,_,h⟩ := hm _ htest
  have hx (p : Point) : dx (windowTest ψ w) p =
      deriv (fun x => ψ (x,p.2)) p.1.1*w p.1.2 := by
    have H : Differentiable ℝ (fun x => ψ (x,p.2)) :=
      (hψ.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const p.2))
    exact ((H p.1.1).hasDerivAt.mul_const (w p.1.2)).deriv
  have ht (p : Point) : dt (windowTest ψ w) p =
      deriv (fun t => ψ (p.1.1,t)) p.2*w p.1.2 := by
    have H : Differentiable ℝ (fun t => ψ (p.1.1,t)) :=
      (hψ.differentiable (by simp)).comp ((differentiable_const p.1.1).prodMk differentiable_id)
    exact ((H p.2).hasDerivAt.mul_const (w p.1.2)).deriv
  have hy (p : Point) : dy (windowTest ψ w) p =
      ψ (p.1.1,p.2)*deriv w p.1.2 := ((hw p.1.2).hasDerivAt.const_mul (ψ (p.1.1,p.2))).deriv
  simp_rw [ht] at hi₁
  simp_rw [hx] at hi₂
  simp_rw [hy] at hi₃
  simp only [zero_mul,mul_zero,add_zero,ht,hx,hy] at h
  rw [windowPair_eq_cylinder T w W.u (fun z => deriv (fun t => ψ (z.1,t)) z.2) hi₁,
    windowPair_eq_cylinder T w (fun p => ((W.u p)^2+W.progress p)/2)
      (fun z => deriv (fun x => ψ (x,z.2)) z.1) hi₂,
    windowPair_eq_cylinder T (deriv w) W.v ψ hi₃]
  have hi₁₂ : IntegrableOn (fun p : Point => W.u p*(deriv (fun t => ψ (p.1.1,t)) p.2*w p.1.2)+
      ((W.u p)^2+W.progress p)/2*(deriv (fun x => ψ (x,p.2)) p.1.1*w p.1.2)) (cylinder T) :=
    hi₁.add hi₂
  rw [integral_add hi₁₂ hi₃,integral_add hi₁ hi₂] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Exact vanishing only needs the lateral velocity to vanish on the
    active support of the cutoff derivative and the longitudinal test. -/
theorem selected_window_planar {W : Flow} {data : Data} {T : ℝ} (hW : IsSelected data T W)
    (ψ : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hw : Differentiable ℝ w)
    (htest : TestOn {p : Point | p.2 ∈ Ioo 0 T} (windowTest ψ w))
    (hflat : ∀ᵐ p ∂volume.restrict (cylinder T), ψ (p.1.1,p.2)*deriv w p.1.2 ≠ 0 → W.v p=0) :
    windowPair T w W.u (fun z => deriv (fun t => ψ (z.1,t)) z.2)+
      windowPair T w (fun p => ((W.u p)^2+W.progress p)/2)
        (fun z => deriv (fun x => ψ (x,z.2)) z.1) = 0 := by
  rw [selected_window_momentum hW ψ w hψ hw htest]
  have hzero : (fun p : Point => W.v p*(ψ (p.1.1,p.2)*deriv w p.1.2)) =ᵐ[
      volume.restrict (cylinder T)] 0 := by
    filter_upwards [hflat] with p hp
    by_cases h : ψ (p.1.1,p.2)*deriv w p.1.2=0
    · simp [h]
    · simp [hp h]
  have hi : IntegrableOn (fun p : Point => W.v p*(ψ (p.1.1,p.2)*deriv w p.1.2)) (cylinder T) :=
    (integrable_zero _ _ _).congr hzero.symm
  rw [windowPair_eq_cylinder T (deriv w) W.v ψ hi,integral_congr_ae hzero]
  simp

/-- Quantifies failure of exact cancellation from the L¹ mass of v only in
    the active part S of the cutoff layers. -/
theorem selected_window_leakage {W : Flow} {data : Data} {T C : ℝ} (hW : IsSelected data T W)
    (ψ : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hw : Differentiable ℝ w)
    (htest : TestOn {p : Point | p.2 ∈ Ioo 0 T} (windowTest ψ w))
    {S : Set Point} (hS : MeasurableSet S) (hsub : S ⊆ cylinder T)
    (hi : IntegrableOn W.v S)
    (hmask : ∀ᵐ p ∂volume.restrict (cylinder T),
      |ψ (p.1.1,p.2)*deriv w p.1.2| ≤ C ∧ (p ∉ S → ψ (p.1.1,p.2)*deriv w p.1.2=0)) :
    |windowPair T w W.u (fun z => deriv (fun t => ψ (z.1,t)) z.2)+
      windowPair T w (fun p => ((W.u p)^2+W.progress p)/2)
      (fun z => deriv (fun x => ψ (x,z.2)) z.1)| ≤ C*∫ p in S, |W.v p| := by
  let k := fun p : Point => ψ (p.1.1,p.2)*deriv w p.1.2
  have hm : Momentum T 0 W := hW.1.2.2.2.1
  have hdy (p : Point) : dy (windowTest ψ w) p=k p :=
    ((hw p.1.2).hasDerivAt.const_mul (ψ (p.1.1,p.2))).deriv
  have hiv := (hm _ htest).2.2.1
  simp_rw [hdy] at hiv
  rw [selected_window_momentum hW ψ w hψ hw htest,abs_neg,windowPair_eq_cylinder T (deriv w) W.v ψ hiv]
  change |∫ p in cylinder T, W.v p*k p| ≤ _
  have hglobal : Integrable (S.indicator (fun p => C*|W.v p|)) :=
    (integrable_indicator_iff hS).mpr (hi.abs.const_mul C)
  calc
    _ ≤ ∫ p in cylinder T, |W.v p*k p| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (cylinder T)) (fun p => W.v p*k p)
    _ ≤ ∫ p in cylinder T, S.indicator (fun z => C*|W.v z|) p := by
      apply integral_mono_ae hiv.abs hglobal.integrableOn
      filter_upwards [hmask] with p hp
      by_cases hm : p ∈ S
      · rw [indicator_of_mem hm,abs_mul,mul_comm C]
        exact mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _)
      · change |W.v p*(ψ (p.1.1,p.2)*deriv w p.1.2)| ≤ _
        rw [hp.2 hm,mul_zero,abs_zero,indicator_of_not_mem hm]
    _ = _ := by rw [setIntegral_indicator hS,inter_eq_right.mpr hsub,integral_const_mul]

end TriplePointC
