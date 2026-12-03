import TriplePointC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC
open Set MeasureTheory
open scoped ContDiff Topology

/-- Integrated transverse weight for a lower window and its translate by d. -/
def stripConnector (ρ : ℝ → ℝ) (d y : ℝ) : ℝ := ∫ s in (y-d)..y, ρ s

theorem stripConnector_derivative {ρ : ℝ → ℝ} (hρ : Continuous ρ) (d y : ℝ) :
    HasDerivAt (stripConnector ρ d) (ρ y-ρ (y-d)) y := by
  let P := fun x : ℝ => ∫ s in (0:ℝ)..x, ρ s
  have hp (x : ℝ) : HasDerivAt P (ρ x) x := intervalIntegral.integral_hasDerivAt_right
    (hρ.intervalIntegrable _ _) hρ.stronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt
  have he : stripConnector ρ d = fun x => P x-P (x-d) := by
    funext x
    exact (intervalIntegral.integral_interval_sub_left
      (hρ.intervalIntegrable _ _) (hρ.intervalIntegrable _ _)).symm
  rw [he]
  simpa [Function.comp_def] using (hp y).sub ((hp (y-d)).comp y ((hasDerivAt_id y).sub_const d))

theorem stripConnector_smooth {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (d : ℝ) :
    ContDiff ℝ ∞ (stripConnector ρ d) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun y => (stripConnector_derivative hρ.continuous d y).differentiableAt,?_⟩
  have h : deriv (stripConnector ρ d) = fun y => ρ y-ρ (y-d) :=
    funext (fun y => (stripConnector_derivative hρ.continuous d y).deriv)
  rw [h]
  exact hρ.sub (hρ.comp (contDiff_id.sub contDiff_const))

theorem stripConnector_zero_outside {ρ : ℝ → ℝ} {l h d y : ℝ} (hd : 0 ≤ d)
    (hs : Function.support ρ ⊆ Icc l h) (hy : y < l ∨ h+d < y) :
    stripConnector ρ d y=0 := by
  unfold stripConnector
  calc
    _ = ∫ _s in (y-d)..y, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hmem
      rw [uIcc_of_le (by linarith : y-d ≤ y)] at hmem
      change ρ s=0
      by_contra hn
      have hsh := hs hn
      rcases hy with H | H <;> linarith [hmem.1,hmem.2,hsh.1,hsh.2]
    _ = _ := by simp

def stripTest (α w χ : ℝ → ℝ) (p : Point) : ℝ := α p.1.1*w p.1.2*χ p.2

theorem stripConnector_normalized {ρ : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hρ : Integrable ρ) (hpos : ∀ y, 0 ≤ ρ y) (hn : ∫ y, ρ y = 1) :
    (∀ y, stripConnector ρ d y ∈ Icc 0 1) ∧
    ∀ l h y, Function.support ρ ⊆ Icc l h → h ≤ y → y < l+d → stripConnector ρ d y=1 := by
  have he (y : ℝ) : stripConnector ρ d y=∫ z in Ioc (y-d) y, ρ z :=
    intervalIntegral.integral_of_le (by linarith)
  constructor
  · intro y
    rw [he]
    exact ⟨integral_nonneg hpos,(setIntegral_le_integral hρ (Filter.Eventually.of_forall hpos)).trans hn.le⟩
  · intro l h y hsup hhy hyl
    rw [he,← hn]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hne
    have hm := hsup hne
    apply hx
    exact ⟨by linarith [hm.1],hm.2.trans hhy⟩

/-- Smooth longitudinal, transverse, and temporal windows produce an actual
    admissible interior spacetime test of the selected solution. -/
theorem stripTest_admissible {T d l h : ℝ} {α ρ χ : ℝ → ℝ} (hd : 0 ≤ d)
    (hα : ContDiff ℝ ∞ α) (hcα : HasCompactSupport α)
    (hρ : ContDiff ℝ ∞ ρ) (hs : Function.support ρ ⊆ Icc l h)
    (hwall : Icc l (h+d) ⊆ Ioo 0 20) (hχ : TestOn (Ioo 0 T) χ) :
    TestOn (cylinder T) (stripTest α (stripConnector ρ d) χ) := by
  let K := (tsupport α ×ˢ Icc l (h+d)) ×ˢ tsupport χ
  have hK : IsCompact K := (hcα.prod isCompact_Icc).prod hχ.2.1
  have hsup : tsupport (stripTest α (stripConnector ρ d) χ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    change α p.1.1*stripConnector ρ d p.1.2*χ p.2 ≠ 0 at hp
    obtain ⟨hp,hc⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨ha,hw⟩ := mul_ne_zero_iff.mp hp
    refine ⟨⟨subset_closure ha,?_⟩,subset_closure hc⟩
    by_contra! hn
    exact hw (stripConnector_zero_outside hd hs (by
      by_cases hleft : p.1.2<l
      · exact Or.inl hleft
      · exact Or.inr (lt_of_not_ge (fun hright => hn ⟨le_of_not_gt hleft,hright⟩))))
  refine ⟨?_,hK.of_isClosed_subset (isClosed_tsupport _) hsup,?_⟩
  · exact ((hα.comp (contDiff_fst.comp contDiff_fst)).mul
      ((stripConnector_smooth hρ d).comp (contDiff_snd.comp contDiff_fst))).mul
        (hχ.1.comp contDiff_snd)
  · exact fun p hp => ⟨hwall (hsup hp).1.2,hχ.2.2 (hsup hp).2⟩

/-- The actual spacetime constraint gives the distributional longitudinal
    derivative of the weighted transverse velocity. No time trace is assumed. -/
theorem spatial_strip_pairing (W : Flow) {T d : ℝ} (hW : SpatialConstraints T W)
    {α ρ χ : ℝ → ℝ} (hα : Differentiable ℝ α) (hρ : Continuous ρ)
    (ht : TestOn (cylinder T) (stripTest α (stripConnector ρ d) χ))
    (hv : IntegrableOn (fun p : Point => W.v p*(deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)) (cylinder T))
    (hu : IntegrableOn (fun p : Point => W.u p*(α p.1.1*(ρ (p.1.2-d)-ρ p.1.2)*χ p.2)) (cylinder T)) :
    (∫ p in cylinder T, W.u p*(α p.1.1*(ρ (p.1.2-d)-ρ p.1.2)*χ p.2)) =
      -(∫ p in cylinder T, W.v p*(deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)) := by
  have H := (hW _ ht).1
  have hx (p : Point) : dx (stripTest α (stripConnector ρ d) χ) p =
      deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2 :=
    (((hα p.1.1).hasDerivAt.mul_const (stripConnector ρ d p.1.2)).mul_const (χ p.2)).deriv
  have hy (p : Point) : dy (stripTest α (stripConnector ρ d) χ) p =
      α p.1.1*(ρ p.1.2-ρ (p.1.2-d))*χ p.2 :=
    (((stripConnector_derivative hρ d p.1.2).const_mul (α p.1.1)).mul_const (χ p.2)).deriv
  simp_rw [hx,hy] at H
  have he (p : Point) : W.v p*(deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)-
      W.u p*(α p.1.1*(ρ p.1.2-ρ (p.1.2-d))*χ p.2) =
      W.v p*(deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)+
      W.u p*(α p.1.1*(ρ (p.1.2-d)-ρ p.1.2)*χ p.2) := by ring
  simp_rw [he] at H
  rw [integral_add hv hu] at H
  linarith

/-- Local Cauchy--Schwarz proved by integrating a square, with an explicit
    nonzero normalization of the longitudinal test derivative. -/
theorem transverse_energy_lower {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (v k : Z → ℝ) (hvv : Integrable (fun z => (v z)^2) μ)
    (hkk : Integrable (fun z => (k z)^2) μ) (hvk : Integrable (fun z => v z*k z) μ)
    (hn : 0 < ∫ z, (k z)^2 ∂μ) :
    (∫ z, v z*k z ∂μ)^2/(∫ z, (k z)^2 ∂μ) ≤ ∫ z, (v z)^2 ∂μ := by
  let M := ∫ z, v z*k z ∂μ
  let N := ∫ z, (k z)^2 ∂μ
  let t := M/N
  have hp := integral_nonneg (μ := μ) (fun z => sq_nonneg (v z-t*k z))
  have he : (fun z => (v z-t*k z)^2) =
      fun z => ((v z)^2+(-2*t)*(v z*k z))+t^2*(k z)^2 := by funext z; ring
  rw [he] at hp
  have hadd : Integrable (fun z => (v z)^2+(-2*t)*(v z*k z)) μ :=
    hvv.add (hvk.const_mul (-2*t))
  rw [integral_add hadd (hkk.const_mul (t^2)),
    integral_add hvv (hvk.const_mul (-2*t)),integral_const_mul,integral_const_mul] at hp
  change 0 ≤ (∫ z, (v z)^2 ∂μ)+(-2*t)*M+t^2*N at hp
  have hn' : N ≠ 0 := hn.ne'
  have hid : (-2*t)*M+t^2*N = -M^2/N := by dsimp [t]; field_simp; ring
  change M^2/N ≤ _
  rw [add_assoc,hid,neg_div] at hp
  exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using hp)

/-- A contrast between two strip averages of u forces transverse energy
    on any connector region S covering the support of the transverse test.
    Both integrals in the quotient are over S; the contrast uses the original
    cylinder. This also permits localization away from an infinite channel tail. -/
theorem selected_strip_energy_lower {W : Flow} {data : Data} {T d : ℝ}
    (hW : IsSelected data T W) {α ρ χ : ℝ → ℝ} (hα : Differentiable ℝ α)
    (hρ : Continuous ρ) (ht : TestOn (cylinder T) (stripTest α (stripConnector ρ d) χ))
    (S : Set Point) (hS : S ⊆ cylinder T)
    (hsupp : Function.support (fun p : Point => deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2) ⊆ S)
    (hv : IntegrableOn (fun p : Point => W.v p*(deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)) (cylinder T))
    (hu : IntegrableOn (fun p : Point => W.u p*(α p.1.1*(ρ (p.1.2-d)-ρ p.1.2)*χ p.2)) (cylinder T))
    (hvv : IntegrableOn (fun p => (W.v p)^2) S)
    (hkk : IntegrableOn (fun p : Point => (deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)^2) S)
    (hn : 0 < ∫ p in S, (deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)^2) :
    (∫ p in cylinder T, W.u p*(α p.1.1*(ρ (p.1.2-d)-ρ p.1.2)*χ p.2))^2/
      (∫ p in S, (deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2)^2) ≤ ∫ p in S, (W.v p)^2 := by
  let k := fun p : Point => deriv α p.1.1*stripConnector ρ d p.1.2*χ p.2
  have hsp : SpatialConstraints T W := hW.1.2.2.2.2.1
  have hp := spatial_strip_pairing W hsp hα hρ ht hv hu
  have hmeas : MeasurableSet (cylinder T) :=
    ((measurable_snd measurableSet_Ioo) : MeasurableSet (channel)).prod measurableSet_Ioo
  have hrestrict : (∫ p in cylinder T, W.v p*k p) = ∫ p in S, W.v p*k p := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero hmeas hS
    intro p hp
    have hzero : k p=0 := by by_contra hn; exact hp.2 (hsupp hn)
    rw [hzero,mul_zero]
  rw [hp,neg_sq,hrestrict]
  exact transverse_energy_lower (volume.restrict S) W.v k hvv hkk (hv.mono_set hS) hn

end TriplePointC
