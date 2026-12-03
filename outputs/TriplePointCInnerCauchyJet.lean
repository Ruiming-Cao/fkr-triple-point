import TriplePointCModel
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace TriplePointC.InnerCauchyJet
open Set MeasureTheory

/-- Moving-frame momentum residual in the viscosity-scale inner coordinates
    (unit coefficient on U_XX). The progress derivative retains its physical sign. -/
def residual (C : ℝ) (U : Flow) (p : Point) :=
  dt U.u p+(U.u p-C)*dx U.u p+dy U.v p+dx U.progress p/2-dx (dx U.u) p

theorem normal_system (C ν : ℝ) (U : Flow) (P : Point → ℝ) (hP : P=dx U.u) (p : Point) :
    (residual C U p=0 ∧ dx U.v p=dy U.u p ∧
      dx U.progress p= -ν*rate (U.u p) (U.progress p)) ↔
    (dx U.u p=P p ∧ dx U.v p=dy U.u p ∧
      dx U.progress p= -ν*rate (U.u p) (U.progress p) ∧
      dx P p=dt U.u p+(U.u p-C)*P p+dy U.v p-ν*rate (U.u p) (U.progress p)/2) := by
  subst P
  unfold residual
  constructor
  · rintro ⟨he,hv,hl⟩
    exact ⟨rfl,hv,hl,by linarith only [he,hl]⟩
  · rintro ⟨_,hv,hl,he⟩
    exact ⟨by linarith only [hl,he],hv,hl⟩

/-- Matching the complete tangential traces yields the two tangential
    derivatives. Matching progress values and its row equation yields its normal
    derivative. Thus the true-minus-template second normal jet is the residual. -/
theorem first_correction (C ν X Y T : ℝ) (W U : Flow)
    (hu : ∀ t, W.u ((X,Y),t)=U.u ((X,Y),t))
    (hv : ∀ y, W.v ((X,y),T)=U.v ((X,y),T))
    (hl : W.progress ((X,Y),T)=U.progress ((X,Y),T))
    (hs : dx W.u ((X,Y),T)=dx U.u ((X,Y),T))
    (hw : residual C W ((X,Y),T)=0)
    (hwl : dx W.progress ((X,Y),T)= -ν*rate (W.u ((X,Y),T)) (W.progress ((X,Y),T)))
    (hul : dx U.progress ((X,Y),T)= -ν*rate (U.u ((X,Y),T)) (U.progress ((X,Y),T))) :
    dx (dx W.u) ((X,Y),T)-dx (dx U.u) ((X,Y),T)=residual C U ((X,Y),T) := by
  have ht : dt W.u ((X,Y),T)=dt U.u ((X,Y),T) := congrArg
    (fun f : ℝ → ℝ => deriv f T) (funext hu)
  have hy : dy W.v ((X,Y),T)=dy U.v ((X,Y),T) := congrArg
    (fun f : ℝ → ℝ => deriv f Y) (funext hv)
  unfold residual at hw ⊢
  rw [ht,hu T,hs,hy,hwl,hu T,hl,←hul] at hw
  linarith only [hw]

/-- The exact Taylor remainder with the triangular kernel. The product
    rule and the one-dimensional fundamental theorem suffice. -/
theorem triangular_remainder (f d q : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ uIcc a b, HasDerivAt d (q x) x)
    (hq : Continuous q) :
    (∫ x in a..b, (b-x)*q x)=f b-f a-(b-a)*d a := by
  have hj (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t => f t+(b-t)*d t) ((b-x)*q x) x := by
    convert (hf x hx).add (((hasDerivAt_id x).const_sub b).mul (hd x hx)) using 1
    dsimp; ring
  have cc : Continuous (fun x => (b-x)*q x) := (continuous_const.sub continuous_id).mul hq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hj (cc.intervalIntegrable a b)]
  ring

/-- A strictly positive second jet and two matched initial traces force
    quadratic separation on a (possibly profile-dependent) right neighborhood. -/
theorem local_quadratic_separation (f d q : ℝ → ℝ) (a : ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (q x) x)
    (hq : Continuous q) (initial : f a=0) (tangent : d a=0) (positive : 0<q a) :
    ∃ δ>0, ∀ h ∈ Ico 0 δ, (q a)*h^2/4 ≤ f (a+h) := by
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x:=a)) (q a/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro h hh
  have hab : a≤a+h := by linarith only [hh.1]
  have lower (x : ℝ) (hx : x ∈ Icc a (a+h)) : q a/2 ≤ q x := by
    have hz : dist x a<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith only [hx.2,hh.2]
    have hb := hnear hz
    rw [Real.dist_eq,abs_lt] at hb
    linarith only [hb.1]
  have hc₁ : Continuous (fun x : ℝ => ((a+h)-x)*(q a/2)) := by fun_prop
  have hc₂ : Continuous (fun x : ℝ => ((a+h)-x)*q x) := by fun_prop
  have ineq := intervalIntegral.integral_mono_on (μ := volume) hab (hc₁.intervalIntegrable a (a+h))
    (hc₂.intervalIntegrable a (a+h)) (fun x hx => mul_le_mul_of_nonneg_left
      (lower x hx) (sub_nonneg.mpr hx.2))
  have primitive (x : ℝ) : HasDerivAt (fun t => (a+h)*t*(q a/2)-t^2*(q a/4))
      (((a+h)-x)*(q a/2)) x := by
    convert (((hasDerivAt_id x).const_mul (a+h)).mul_const (q a/2)).sub
      (((hasDerivAt_id x).pow 2).mul_const (q a/4)) using 1
    dsimp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive x) (hc₁.intervalIntegrable _ _),
    triangular_remainder f d q a (a+h) (fun x _ => hf x) (fun x _ => hd x) hq,
    initial,tangent] at ineq
  linarith only [ineq]

end TriplePointC.InnerCauchyJet
