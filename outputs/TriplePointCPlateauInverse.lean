import TriplePointCModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace TriplePointC.PlateauInverse
open Set MeasureTheory

def secant (f : ℝ → ℝ) (a b : ℝ) := (f b-f a)/(b-a)

/-- A lower bound on the second derivative separates adjacent secants by the
    distance between the midpoints, even for unequal lengths. -/
theorem secant_gap (f f' f'' : ℝ → ℝ) (a b c K : ℝ) (hab : a<b) (hbc : b<c)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt f' (f'' x) x)
    (hl : ∀ x ∈ Icc a c, K ≤ f'' x) :
    K*(c-a)/2 ≤ secant f b c-secant f a b := by
  let g := fun x => f x-K*x^2/2
  let p := fun x => f' x-K*x
  have dg (x : ℝ) : HasDerivAt g (p x) x := by
    convert (hf x).sub ((((hasDerivAt_id x).pow 2).const_mul K).div_const 2) using 1
    dsimp [p]; ring
  have dp (x : ℝ) : HasDerivAt p (f'' x-K) x := by
    convert (hg x).sub ((hasDerivAt_id x).const_mul K) using 1
    ring
  have cg : Continuous g := continuous_iff_continuousAt.2 (fun x => (dg x).continuousAt)
  have cp : Continuous p := continuous_iff_continuousAt.2 (fun x => (dp x).continuousAt)
  have hmono : MonotoneOn p (Icc a c) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a c) cp.continuousOn
      (fun x _ => (dp x).hasDerivWithinAt) (fun x hx => sub_nonneg.mpr (hl x (interior_subset hx)))
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope g p hab cg.continuousOn (fun x _ => dg x)
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope g p hbc cg.continuousOn (fun y _ => dg y)
  have h := hmono ⟨hx.1.le,(hx.2.trans hbc).le⟩ ⟨(hab.trans hy.1).le,hy.2.le⟩
    (hx.2.trans hy.1).le
  have split (z t : ℝ) (hz : z<t) :
      (g t-g z)/(t-z) = secant f z t-K*(t+z)/2 := by
    dsimp [g,secant]
    field_simp [(sub_pos.mpr hz).ne']; ring
  rw [ex,ey,split a b hab,split b c hbc] at h
  linarith only [h]

def exposure (β x : ℝ) := Real.exp (β*x)
def gapFloor (β a c : ℝ) := β^2*Real.exp (β*a)*(c-a)/2

theorem exposure_gap (β a b c : ℝ) (hb : 0 ≤ β) (hab : a<b) (hbc : b<c) :
    gapFloor β a c ≤ secant (exposure β) b c-secant (exposure β) a b := by
  have h₁ (x : ℝ) : HasDerivAt (exposure β) (β*Real.exp (β*x)) x := by
    convert ((hasDerivAt_id x).const_mul β).exp using 1
    dsimp; ring
  have h₂ (x : ℝ) : HasDerivAt (fun z => β*Real.exp (β*z)) (β^2*Real.exp (β*x)) x := by
    convert (h₁ x).const_mul β using 1
    ring
  apply secant_gap _ _ _ a b c _ hab hbc h₁ h₂
  exact fun x hx => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hb))
    (sq_nonneg β)

/-- The row integral of g on the three constant intervals [l,x], [x,y], [y,r]
    with the high state c to the left and the low state a to the right. -/
def moment (g : ℝ → ℝ) (a b c l r x y : ℝ) :=
  (x-l)*g c+(y-x)*g b+(r-y)*g a

/-- The observable of an ordered three-plateau row, extended by zero
    outside the measurement window. The interfaces themselves have zero measure. -/
def rowObservable (g : ℝ → ℝ) (a b c l r x y z : ℝ) :=
  (Ioc l x).indicator (fun _ => g c) z+(Ioc x y).indicator (fun _ => g b) z+
    (Ioc y r).indicator (fun _ => g a) z

theorem row_integral (g : ℝ → ℝ) (a b c l r x y : ℝ) (hx : l≤x) (hy : x≤y) (hr : y≤r) :
    (∫ z, rowObservable g a b c l r x y z)=moment g a b c l r x y := by
  have hi (p q v : ℝ) : Integrable ((Ioc p q).indicator (fun _ => v)) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const.mpr (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  have h (p q v : ℝ) (hp : p≤q) :
      (∫ z, (Ioc p q).indicator (fun _ => v) z)=(q-p)*v := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,Measure.real,
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hp)]
  unfold rowObservable moment
  have hsum : Integrable (fun z => (Ioc l x).indicator (fun _ => g c) z+
      (Ioc x y).indicator (fun _ => g b) z) := (hi l x (g c)).add (hi x y (g b))
  rw [integral_add hsum (hi y r (g a)),
    integral_add (hi l x (g c)) (hi x y (g b)),h l x _ hx,h x y _ hy,h y r _ hr]

private theorem moment_diff (g : ℝ → ℝ) (a b c l r x y X Y : ℝ) :
    moment g a b c l r X Y-moment g a b c l r x y =
      (g c-g b)*(X-x)+(g b-g a)*(Y-y) := by unfold moment; ring

/-- Stability of both interfaces using the errors of the velocity and exposure
    integrals. The two configurations share their three velocities and outer endpoints. -/
theorem interface_error (β a b c l r x y X Y eM eQ : ℝ) (hb : 0<β) (hab : a<b) (hbc : b<c)
    (hm : |moment id a b c l r X Y-moment id a b c l r x y| ≤ eM)
    (hq : |moment (exposure β) a b c l r X Y-moment (exposure β) a b c l r x y| ≤ eQ) :
    |X-x| ≤ (eQ+|secant (exposure β) a b| *eM)/((c-b)*gapFloor β a c) ∧
    |Y-y| ≤ (eQ+|secant (exposure β) b c| *eM)/((b-a)*gapFloor β a c) := by
  let f := exposure β
  let s := secant f a b
  let t := secant f b c
  let M := (c-b)*(X-x)+(b-a)*(Y-y)
  let Q := (f c-f b)*(X-x)+(f b-f a)*(Y-y)
  rw [moment_diff] at hm hq
  change |M| ≤ eM at hm
  change |Q| ≤ eQ at hq
  have e₁ : s*(b-a)=f b-f a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have e₂ : t*(c-b)=f c-f b := div_mul_cancel₀ _ (sub_pos.mpr hbc).ne'
  have eqX : (t-s)*(c-b)*(X-x)=Q-s*M := by
    dsimp [Q,M]; linear_combination (X-x)*e₂ + (Y-y)*e₁
  have eqY : (t-s)*(b-a)*(Y-y)=t*M-Q := by
    dsimp [Q,M]; linear_combination -(X-x)*e₂ - (Y-y)*e₁
  have Kpos : 0 < gapFloor β a c := by
    unfold gapFloor
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hb) (Real.exp_pos _)) (sub_pos.mpr (hab.trans hbc))) (by norm_num)
  have gap : gapFloor β a c ≤ t-s := exposure_gap β a b c hb.le hab hbc
  have practical (slope d z E : ℝ) (hd : 0<d) (he : (t-s)*d*z=E) (hh : |E| ≤ eQ+|slope| *eM) :
      |z| ≤ (eQ+|slope| *eM)/(d*gapFloor β a c) := by
    apply (le_div_iff₀ (mul_pos hd Kpos)).2
    calc |z| *(d*gapFloor β a c) ≤ |z| *(d*(t-s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gap hd.le) (abs_nonneg z)
         _ = |E| := by rw [←he,abs_mul,abs_of_pos (mul_pos (Kpos.trans_le gap) hd)]; ring
         _ ≤ _ := hh
  constructor
  · apply practical s _ _ _ (sub_pos.mpr hbc) eqX
    calc |Q-s*M| ≤ |Q|+|s*M| := abs_sub _ _
         _ ≤ _ := by rw [abs_mul]; exact add_le_add hq (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
  · apply practical t _ _ _ (sub_pos.mpr hab) eqY
    calc |t*M-Q| = |Q-t*M| := abs_sub_comm _ _
         _ ≤ |Q|+|t*M| := abs_sub _ _
         _ ≤ _ := by rw [abs_mul]; exact add_le_add hq (mul_le_mul_of_nonneg_left hm (abs_nonneg _))

end TriplePointC.PlateauInverse

