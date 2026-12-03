import TriplePointCFanGreen
import TriplePointCProfileLayers
import TriplePointCFanFluxPrimitive
import TriplePointCFanWedgeAlgebra
import TriplePointCHalfWedgeGreen
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace TriplePointC.Profile
open Set MeasureTheory Filter
open scoped ContDiff Topology

private def closedLayer (e k : ℝ) : Set Plane := {z | 0<e*z.2 ∧ z.1≤k*z.2}

private theorem measurable_layer (e k : ℝ) : MeasurableSet (closedLayer e k) :=
  (measurableSet_lt measurable_const (measurable_const.mul measurable_snd)).inter
    (measurableSet_le measurable_fst (measurable_const.mul measurable_snd))

/-- Fubini for the continuum of tilted half-wedges. No integrability of the
    layer expansion or of its double integral is assumed. -/
theorem integrable_layer_pairing (e : ℝ) (k d : ℝ → ℝ) (D : Plane → ℝ)
    {a b : ℝ} (hab : a≤b) (hk : Continuous k) (hd : Continuous d)
    (hD : Integrable D planeMeasure) :
    let U := fun z : Plane => ∫ s in a..b, if 0<e*z.2 ∧ z.1≤k s*z.2 then d s else 0
    Integrable (fun z => U z*D z) planeMeasure ∧
    (∫ z, U z*D z ∂planeMeasure) =
      (∫ s in a..b, ∫ z in {z : Plane | 0<e*z.2 ∧ z.1≤k s*z.2}, d s*D z ∂planeMeasure) ∧
    IntervalIntegrable (fun s => ∫ z in {z : Plane | 0<e*z.2 ∧ z.1≤k s*z.2},
      d s*D z ∂planeMeasure) volume a b := by
  dsimp only
  letI : SFinite planeMeasure := by unfold planeMeasure; infer_instance
  let m := (volume : Measure ℝ).restrict (Ioc a b)
  let P := {p : ℝ × Plane | 0<e*p.2.2 ∧ p.2.1≤k p.1*p.2.2}
  have hP : MeasurableSet P :=
    (measurableSet_lt measurable_const (measurable_const.mul (measurable_snd.comp measurable_snd))).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        ((hk.measurable.comp measurable_fst).mul (measurable_snd.comp measurable_snd)))
  let W := P.indicator (fun p : ℝ × Plane => d p.1*D p.2)
  have hi : Integrable W (m.prod planeMeasure) :=
    ((hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_prod hD).indicator hP
  have hrow (z : Plane) : (∫ s in a..b, if 0<e*z.2 ∧ z.1≤k s*z.2 then d s else 0)*D z =
      ∫ s, W (s,z) ∂m := by
    rw [intervalIntegral.integral_of_le hab,← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      by_cases h : 0<e*z.2 ∧ z.1≤k s*z.2 <;> simp [W,P,indicator,h]
  have hcol (s : ℝ) : (∫ z, W (s,z) ∂planeMeasure) =
      ∫ z in closedLayer e (k s), d s*D z ∂planeMeasure := by
    rw [← integral_indicator (measurable_layer e (k s))]
    rfl
  refine ⟨?_,?_,?_⟩
  · simpa only [hrow] using hi.integral_prod_right
  · simp_rw [hrow]
    rw [intervalIntegral.integral_of_le hab]
    exact (integral_integral_swap (f:=fun s z => W (s,z)) hi).symm.trans
      (integral_congr_ae (ae_of_all _ hcol))
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hi.integral_prod_left.congr (ae_of_all _ hcol)

private def weightedCut (σ k v : ℝ) (D : Plane → ℝ) (z : Plane) :=
  (closedLayer σ k).indicator (fun p => v*D p) z

private theorem cut_integrable (σ k v : ℝ) {D : Plane → ℝ} (h : Integrable D planeMeasure) :
    Integrable (weightedCut σ k v D) planeMeasure :=
  (h.const_mul v).indicator (measurable_layer σ k)

/-- Global superposition of a constant background, three jumps and a
    continuous fan density, tested against one integrable gradient component. -/
theorem global_layer_component (e k₁ k₂ k₃ C J₁ J₂ J₃ : ℝ) (k d : ℝ → ℝ)
    (D f : Plane → ℝ) {a b : ℝ} (hab : a≤b) (hk : Continuous k) (hd : Continuous d)
    (hD : Integrable D planeMeasure)
    (hstate : ∀ᵐ z ∂planeMeasure, f z=C+
      (if 0<e*z.2 ∧ z.1≤k₁*z.2 then J₁ else 0)+
      (if 0<e*z.2 ∧ z.1≤k₂*z.2 then J₂ else 0)+
      (if 0<(-e)*z.2 ∧ z.1≤k₃*z.2 then J₃ else 0)+
      ∫ s in a..b, if 0<e*z.2 ∧ z.1≤k s*z.2 then d s else 0) :
    Integrable (fun z => f z*D z) planeMeasure ∧
    (∫ z, f z*D z ∂planeMeasure) =
      (∫ z, C*D z ∂planeMeasure)+
      (∫ z in {z : Plane | 0<e*z.2 ∧ z.1≤k₁*z.2}, J₁*D z ∂planeMeasure)+
      (∫ z in {z : Plane | 0<e*z.2 ∧ z.1≤k₂*z.2}, J₂*D z ∂planeMeasure)+
      (∫ z in {z : Plane | 0<(-e)*z.2 ∧ z.1≤k₃*z.2}, J₃*D z ∂planeMeasure)+
      ∫ s in a..b, ∫ z in {z : Plane | 0<e*z.2 ∧ z.1≤k s*z.2}, d s*D z ∂planeMeasure := by
  let U := fun z : Plane => ∫ s in a..b, if 0<e*z.2 ∧ z.1≤k s*z.2 then d s else 0
  obtain ⟨hu,hui,_⟩ := integrable_layer_pairing e k d D hab hk hd hD
  change Integrable (fun z => U z*D z) planeMeasure at hu
  have h1 := cut_integrable e k₁ J₁ hD
  have h2 := cut_integrable e k₂ J₂ hD
  have h3 := cut_integrable (-e) k₃ J₃ hD
  have h0 := hD.const_mul C
  have heq : (fun z => f z*D z) =ᵐ[planeMeasure] fun z => C*D z+
      weightedCut e k₁ J₁ D z+weightedCut e k₂ J₂ D z+weightedCut (-e) k₃ J₃ D z+U z*D z := by
    filter_upwards [hstate] with z hz
    rw [hz]
    simp only [add_mul,weightedCut,indicator,closedLayer,mem_setOf_eq,ite_mul,zero_mul,U]
  constructor
  · exact ((((h0.add h1).add h2).add h3).add hu).congr heq.symm
  have e0 := integral_add h0 h1
  have e1 := integral_add (h0.add h1) h2
  have e2 := integral_add ((h0.add h1).add h2) h3
  have e3 := integral_add (((h0.add h1).add h2).add h3) hu
  simp only [Pi.add_apply] at e0 e1 e2 e3
  rw [integral_congr_ae heq,e3,e2,e1,e0]
  unfold weightedCut
  rw [integral_indicator (measurable_layer _ _),integral_indicator (measurable_layer _ _),
    integral_indicator (measurable_layer _ _)]
  rw [← hui]
  rfl

private theorem graph_ne_ae (k : ℝ) : ∀ᵐ z ∂planeMeasure, z.1≠k*z.2 := by
  have hm : MeasurableSet {z : Plane | z.1≠k*z.2} :=
    (measurableSet_eq_fun measurable_fst (measurable_const.mul measurable_snd)).compl
  change ∀ᵐ z ∂(volume : Measure ℝ).prod volume, z.1≠k*z.2
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm (p:=fun x y : ℝ => x≠k*y) hm).mpr
  exact ae_of_all _ fun y => by simp [ae_iff]

theorem half_layer_closed_ae_open (σ k : ℝ) :
    {z : Plane | 0<σ*z.2 ∧ z.1≤k*z.2} =ᵐ[planeMeasure]
    {z : Plane | 0<σ*z.2 ∧ z.1<k*z.2} := by
  filter_upwards [graph_ne_ae k] with z hz
  exact propext (and_congr_right fun _ => le_iff_lt_or_eq.trans (or_iff_left hz))

private theorem transverse_ne_ae : ∀ᵐ z ∂planeMeasure, z.2≠0 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).mpr
  exact ae_of_all _ fun _ => by simp [ae_iff]

private def cutIntegral (σ k J : ℝ) (D : Plane → ℝ) :=
  ∫ z in closedLayer σ k, J*D z ∂planeMeasure

private def slopes (c : Plane) (e b : ℝ) := -c.2/2-e/b
private def fanSlope (c : Plane) (e s : ℝ) := -c.2/2-e*s

private theorem configuration_component {c : Plane} (A : Configuration c)
    (f : State → ℝ) (d : ℝ → ℝ) (D : Plane → ℝ) (hd : Continuous d)
    (hD : Integrable D planeMeasure)
    (hprim : ∀ t ∈ Icc A.a3 A.a4, (∫ s in A.a3..t, d s)=f (fanState c A.e A.offset t)-f A.q3) :
    Integrable (fun z => f (A.value z)*D z) planeMeasure ∧
    (∫ z, f (A.value z)*D z ∂planeMeasure) =
      (∫ z, f A.q1*D z ∂planeMeasure)+
      cutIntegral A.e (slopes c A.e A.b12) (f A.q2-f A.q1) D+
      cutIntegral A.e (slopes c A.e A.b23) (f A.q3-f A.q2) D+
      cutIntegral (-A.e) (slopes c A.e A.b14) (f A.q4-f A.q1) D+
      ∫ s in A.a3..A.a4, cutIntegral A.e (fanSlope c A.e s) (d s) D := by
  apply global_layer_component _ _ _ _ _ _ _ _ _ _ _ _ A.fanOpening.le
    (by unfold fanSlope; fun_prop) hd hD
  have he : A.e≠0 := by rcases A.orientation with h|h <;> rw [h] <;> norm_num
  filter_upwards [transverse_ne_ae] with z hz
  rcases lt_or_gt_of_ne (mul_ne_zero he hz) with h|h
  · have hn : 0< -A.e*z.2 := by linarith only [h]
    simpa [slopes,fanSlope,h,not_lt.mpr h.le,hn] using A.layer_neg f z h
  · have hn : ¬0< -A.e*z.2 := by linarith only [h]
    simpa [slopes,fanSlope,h,not_lt.mpr h.le,hn] using A.layer_pos f d hprim z h

def rayTest (φ : Plane → ℝ) (σ k : ℝ) :=
  ∫ y in {y : ℝ | 0<σ*y}, φ (k*y,y)

private theorem global_pairing_aux {c : Plane} (A : Configuration c)
    (F : State → Plane) (hF : F=momentumFlux c ∨ F=constraintFlux ∨ F=entropyFlux c)
    (φ : Plane → ℝ) (Dx Dy : Plane → ℝ) (hDx : Integrable Dx planeMeasure)
    (hDy : Integrable Dy planeMeasure) (T : ℝ)
    (hbase : ∀ X V : ℝ, (∫ z, X*Dx z ∂planeMeasure)+(∫ z, V*Dy z ∂planeMeasure)=0)
    (hwed : ∀ σ k X V : ℝ, σ=1 ∨ σ= -1 →
      cutIntegral σ k X Dx+cutIntegral σ k V Dy=
        halfWedgeTerm σ k X V (rayTest φ σ k) T) :
    (∫ z, (F (A.value z)).1*Dx z+(F (A.value z)).2*Dy z ∂planeMeasure) =
      -((-rayTest φ A.e (slopes c A.e A.b12)/A.b12)*normalJump c A.e A.b12 F A.q1 A.q2+
        (-rayTest φ A.e (slopes c A.e A.b23)/A.b23)*normalJump c A.e A.b23 F A.q2 A.q3+
        (-rayTest φ (-A.e) (slopes c A.e A.b14)/A.b14)*normalJump c A.e A.b14 F A.q1 A.q4) := by
  let fx := fun q : State => (F q).1
  let fy := fun q : State => (F q).2
  let dx := fanFluxDx F c A.e A.offset
  let dy := fanFluxDy F c A.e A.offset
  have hp := fanFluxPrimitive (off:=A.offset) A.orientation hF
  have prim (s : ℝ) := fanFluxFTC (e:=A.e) (off:=A.offset) hF A.a3 s
  have hx := configuration_component A fx dx Dx hp.1 hDx (fun s _ => by
    simpa only [fx,dx,A.edge3] using (prim s).1)
  have hy := configuration_component A fy dy Dy hp.2.1 hDy (fun s _ => by
    simpa only [fy,dy,A.edge3] using (prim s).2)
  have hk : Continuous (fanSlope c A.e) := by unfold fanSlope; fun_prop
  have Ix := (integrable_layer_pairing A.e _ dx Dx A.fanOpening.le hk hp.1 hDx).2.2
  have Iy := (integrable_layer_pairing A.e _ dy Dy A.fanOpening.le hk hp.2.1 hDy).2.2
  change IntervalIntegrable (fun s => cutIntegral A.e (fanSlope c A.e s) (dx s) Dx) volume _ _ at Ix
  change IntervalIntegrable (fun s => cutIntegral A.e (fanSlope c A.e s) (dy s) Dy) volume _ _ at Iy
  have hfan : (∫ s in A.a3..A.a4, cutIntegral A.e (fanSlope c A.e s) (dx s) Dx)+
      (∫ s in A.a3..A.a4, cutIntegral A.e (fanSlope c A.e s) (dy s) Dy) =
      -A.e*T*(fy A.q4-fy A.q3) := by
    rw [← intervalIntegral.integral_add Ix Iy]
    calc
      _ = ∫ s in A.a3..A.a4, (-A.e*T)*dy s := by
        apply intervalIntegral.integral_congr
        intro s _
        change cutIntegral A.e (fanSlope c A.e s) (dx s) Dx+
          cutIntegral A.e (fanSlope c A.e s) (dy s) Dy = _
        rw [hwed A.e (fanSlope c A.e s) (dx s) (dy s) A.orientation]
        unfold halfWedgeTerm
        have ht := fanFluxDx_eq (off:=A.offset) A.orientation hF s
        change dx s=fanSlope c A.e s*dy s at ht
        rw [ht]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        have he := (prim A.a4).2
        simpa only [dy,fy,A.edge4,A.edge3] using congrArg (fun r => (-A.e*T)*r) he
  have he : -A.e=1 ∨ -A.e= -1 := by rcases A.orientation with h|h <;> rw [h] <;> norm_num
  let J := fun (σ k : ℝ) (L R : State) =>
    halfWedgeTerm σ k (fx R-fx L) (fy R-fy L) (rayTest φ σ k) T
  have hw (σ k : ℝ) (L R : State) (h : σ=1 ∨ σ= -1) :
      cutIntegral σ k (fx R-fx L) Dx+cutIntegral σ k (fy R-fy L) Dy=J σ k L R :=
    hwed _ _ _ _ h
  change (∫ z, fx (A.value z)*Dx z+fy (A.value z)*Dy z ∂planeMeasure)=_
  rw [integral_add hx.1 hy.1,hx.2,hy.2]
  calc
    _ = J A.e (slopes c A.e A.b12) A.q1 A.q2+
        J A.e (slopes c A.e A.b23) A.q2 A.q3+
        J (-A.e) (slopes c A.e A.b14) A.q1 A.q4-
        A.e*T*(fy A.q4-fy A.q3) := by
      linear_combination hbase (fx A.q1) (fy A.q1)+
        hw A.e (slopes c A.e A.b12) A.q1 A.q2 A.orientation+
        hw A.e (slopes c A.e A.b23) A.q2 A.q3 A.orientation+
        hw (-A.e) (slopes c A.e A.b14) A.q1 A.q4 he+hfan
    _ = _ := fanWedgeAlgebra A F _ _ _ _

/-- Global physical Green formula. The three ray weights use the actual
    physical transverse coordinate on their respective half-lines. -/
theorem Configuration.global_fluxPairing {c : Plane} (A : Configuration c) (F : State → Plane)
    (hF : F=momentumFlux c ∨ F=constraintFlux ∨ F=entropyFlux c) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    let k := fun b : ℝ => -c.2/2-A.e/b
    fluxPairing F A.value φ =
      -((-rayTest φ A.e (k A.b12)/A.b12)*normalJump c A.e A.b12 F A.q1 A.q2+
        (-rayTest φ A.e (k A.b23)/A.b23)*normalJump c A.e A.b23 F A.q2 A.q3+
        (-rayTest φ (-A.e) (k A.b14)/A.b14)*normalJump c A.e A.b14 F A.q1 A.q4) := by
  let Dx := fun z => fderiv ℝ φ z (1,0)
  let Dy := fun z => fderiv ℝ φ z (0,1)
  have hx := plane_test_component_integrable φ hφ hc ((1,0) : Plane)
  have hy := plane_test_component_integrable φ hφ hc ((0,1) : Plane)
  change Integrable Dx planeMeasure at hx
  change Integrable Dy planeMeasure at hy
  apply global_pairing_aux A F hF φ Dx Dy hx hy (∫ t in Iio (0:ℝ), φ (t,0))
  · intro X V
    rw [← integral_add (hx.const_mul X) (hy.const_mul V)]
    exact constant_fullPlane_green X V φ hφ hc
  · intro σ k X V hσ
    unfold cutIntegral
    rw [← integral_add (hx.integrableOn.const_mul X) (hy.integrableOn.const_mul V)]
    unfold closedLayer
    rw [setIntegral_congr_set (half_layer_closed_ae_open σ k)]
    exact halfWedge_green σ k X V hσ φ hφ hc

/-- Every configuration satisfies the two weak physical conservation laws
    and the physical quadratic entropy inequality, including at the vertex. -/
theorem Configuration.weakEntropy_value {c : Plane} (A : Configuration c) :
    WeakEntropy c A.value := by
  apply weakEntropy_of_ray_pairings A
  intro φ hφ hc
  let k := fun b : ℝ => -c.2/2-A.e/b
  refine ⟨-rayTest φ A.e (k A.b12)/A.b12,-rayTest φ A.e (k A.b23)/A.b23,
    -rayTest φ (-A.e) (k A.b14)/A.b14,?_,?_⟩
  · intro hp
    have h (σ t : ℝ) : 0≤rayTest φ σ t := integral_nonneg fun y => hp (t*y,y)
    exact ⟨div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr (h _ _),A.lax12.1.le⟩),
      div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr (h _ _),A.lax23.1.le⟩),
      div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr (h _ _),(outgoing_slope_negative A).le⟩)⟩
  · intro F hf
    exact A.global_fluxPairing F hf φ (hφ.of_le (by simp)) hc

theorem Configuration.allowed_stationary {c : Plane} (A : Configuration c) :
    Allowed c (fun p : SpaceTime => A.value p.1) :=
  A.allowed_of_weakEntropy (ae_of_all _ fun _ => rfl) A.weakEntropy_value

end TriplePointC.Profile
