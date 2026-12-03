import TriplePointCConnector

noncomputable section
namespace TriplePointC.CurlAnchor
open Set MeasureTheory Filter
open scoped ContDiff Topology

/-- A product with independent compact windows in space and time. -/
theorem test_admissible {T : ℝ} {A β χ : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hcA : HasCompactSupport A) (hβ : TestOn (Ioo (0:ℝ) 20) β)
    (hχ : TestOn (Ioo 0 T) χ) : TestOn (cylinder T) (stripTest A β χ) := by
  let K := (tsupport A ×ˢ tsupport β) ×ˢ tsupport χ
  have hk : IsCompact K := (hcA.prod hβ.2.1).prod hχ.2.1
  have hsub : tsupport (stripTest A β χ) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro p hp
    change A p.1.1*β p.1.2*χ p.2 ≠ 0 at hp
    obtain ⟨hab,ht⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
    exact ⟨⟨subset_closure ha,subset_closure hb⟩,subset_closure ht⟩
  exact ⟨((hA.comp (contDiff_fst.comp contDiff_fst)).mul
    (hβ.1.comp (contDiff_snd.comp contDiff_fst))).mul (hχ.1.comp contDiff_snd),
    hk.of_isClosed_subset (isClosed_tsupport _) hsub,
    fun _ hp => ⟨hβ.2.2 (hsub hp).1.2, hχ.2.2 (hsub hp).2⟩⟩

/-- Target-minus-anchor is the longitudinal derivative of a compact connector;
    moving the anchor by d lengthens the connector's support by exactly d at
    the level of this enclosing interval. -/
theorem connector_admissible {T d l h : ℝ} {ρ β χ : ℝ → ℝ} (hd : 0 ≤ d)
    (hρ : ContDiff ℝ ∞ ρ) (hs : Function.support ρ ⊆ Icc l h)
    (hβ : TestOn (Ioo (0:ℝ) 20) β) (hχ : TestOn (Ioo 0 T) χ) :
    TestOn (cylinder T) (stripTest (stripConnector ρ d) β χ) := by
  apply test_admissible (stripConnector_smooth hρ d) _ hβ hχ
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s:=Icc l (h+d))
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra! hh
  have hr : x < l ∨ h+d < x := by
    by_cases hl : x < l
    · exact Or.inl hl
    · exact Or.inr (lt_of_not_ge (fun hright => hh ⟨le_of_not_gt hl,hright⟩))
  exact hx (stripConnector_zero_outside hd hs hr)

def pairing (T : ℝ) (f : Point → ℝ) (ρ β χ : ℝ → ℝ) : ℝ :=
  ∫ p in cylinder T, f p*stripTest ρ β χ p

/-- The translated longitudinal window is upstream when d is positive.
    This equality holds for distributional curl without any time regularity. -/
theorem weak_anchor (W : Flow) {T d : ℝ} (hW : SpatialConstraints T W)
    (ρ β χ : ℝ → ℝ) (hρ : Continuous ρ) (hβ : Differentiable ℝ β)
    (htest : TestOn (cylinder T) (stripTest (stripConnector ρ d) β χ))
    (hlocal : IntegrableOn (fun p => W.v p*stripTest ρ β χ p) (cylinder T))
    (hup : IntegrableOn (fun p => W.v p*stripTest (fun x => ρ (x-d)) β χ p) (cylinder T))
    (hbridge : IntegrableOn (fun p => W.u p*stripTest (stripConnector ρ d) (deriv β) χ p)
      (cylinder T)) :
    pairing T W.v ρ β χ = pairing T W.v (fun x => ρ (x-d)) β χ +
      pairing T W.u (stripConnector ρ d) (deriv β) χ := by
  have hv := (hW _ htest).1
  have eq (p : Point) : W.v p*dx (stripTest (stripConnector ρ d) β χ) p -
      W.u p*dy (stripTest (stripConnector ρ d) β χ) p =
      (W.v p*stripTest ρ β χ p-W.v p*stripTest (fun x => ρ (x-d)) β χ p) -
      W.u p*stripTest (stripConnector ρ d) (deriv β) χ p := by
    have hx := (((stripConnector_derivative hρ d p.1.1).mul_const (β p.1.2)).mul_const (χ p.2)).deriv
    have hy := ((((hβ p.1.2).hasDerivAt.const_mul (stripConnector ρ d p.1.1)).mul_const (χ p.2))).deriv
    dsimp [dx,dy,stripTest]
    rw [hx,hy]
    ring
  simp_rw [eq] at hv
  have linear := integral_sub (hlocal.sub hup) hbridge
  simp only [Pi.sub_apply] at linear
  rw [linear,integral_sub hlocal hup] at hv
  unfold pairing
  linarith only [hv]

/-- Stability for the measured transverse component. The residual uses
    the difference of longitudinal velocities rather than their sizes. -/
theorem two_flow_anchor_error {T d : ℝ} (ρ β χ : ℝ → ℝ) (W Z : Flow)
    (hW : pairing T W.v ρ β χ = pairing T W.v (fun x => ρ (x-d)) β χ +
      pairing T W.u (stripConnector ρ d) (deriv β) χ)
    (hZ : pairing T Z.v ρ β χ = pairing T Z.v (fun x => ρ (x-d)) β χ +
      pairing T Z.u (stripConnector ρ d) (deriv β) χ)
    (hWU : IntegrableOn (fun p => W.u p*stripTest (stripConnector ρ d) (deriv β) χ p) (cylinder T))
    (hZU : IntegrableOn (fun p => Z.u p*stripTest (stripConnector ρ d) (deriv β) χ p) (cylinder T)) :
    |pairing T W.v ρ β χ - pairing T Z.v ρ β χ| ≤
      |pairing T W.v (fun x => ρ (x-d)) β χ-pairing T Z.v (fun x => ρ (x-d)) β χ|+
      ∫ p in cylinder T, |W.u p-Z.u p| * |stripTest (stripConnector ρ d) (deriv β) χ p| := by
  let g := stripTest (stripConnector ρ d) (deriv β) χ
  have herr : |pairing T W.u (stripConnector ρ d) (deriv β) χ-
      pairing T Z.u (stripConnector ρ d) (deriv β) χ| ≤
      ∫ p in cylinder T, |W.u p-Z.u p| * |g p| := by
    unfold pairing
    rw [← integral_sub hWU hZU]
    have h := abs_integral_le_integral_abs (μ:=volume.restrict (cylinder T))
      (f:=fun p => W.u p*g p-Z.u p*g p)
    simpa only [← sub_mul,abs_mul] using h
  rw [hW,hZ,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add_left herr _)

/-- A single upstream observation and a longitudinal error on the strip
    between the two windows suffice for convergence of the local observation. -/
theorem target_tendsto_of_anchor {T d : ℝ} (ρ β χ : ℝ → ℝ) (W : ℕ → Flow) (Z : Flow)
    (anchors : Tendsto (fun n => pairing T (W n).v (fun x => ρ (x-d)) β χ) atTop
      (nhds (pairing T Z.v (fun x => ρ (x-d)) β χ)))
    (errors : Tendsto (fun n => ∫ p in cylinder T,
      |(W n).u p-Z.u p| * |stripTest (stripConnector ρ d) (deriv β) χ p|) atTop (nhds 0))
    (transfer : ∀ n, |pairing T (W n).v ρ β χ-pairing T Z.v ρ β χ| ≤
      |pairing T (W n).v (fun x => ρ (x-d)) β χ-pairing T Z.v (fun x => ρ (x-d)) β χ|+
      ∫ p in cylinder T, |(W n).u p-Z.u p| * |stripTest (stripConnector ρ d) (deriv β) χ p|) :
    Tendsto (fun n => pairing T (W n).v ρ β χ) atTop (nhds (pairing T Z.v ρ β χ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ha := tendsto_iff_dist_tendsto_zero.mp anchors
  apply squeeze_zero (fun _ => dist_nonneg)
  · exact fun n => transfer n
  · simpa only [Real.dist_eq,zero_add] using ha.add errors

end TriplePointC.CurlAnchor
