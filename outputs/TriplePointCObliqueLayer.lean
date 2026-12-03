import TriplePointCModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.ObliqueLayer
open Set MeasureTheory Filter

/-- Smooth oblique-wave jets. Their physical derivatives are u_t=−σu',
    v_y=−kv' and u_y=−ku'. The conservative progress sign is retained. -/
theorem profile_ode (u σ k ν ux uxx vx lx R : ℝ) :
    (-σ*ux+u*ux-k*vx+lx/2=ν*uxx ∧ vx= -k*ux ∧ lx= -R) ↔
    (ν*uxx=(u-(σ-k^2))*ux+lx/2 ∧ vx= -k*ux ∧ lx= -R) := by
  constructor <;> rintro ⟨hm,hv,hl⟩ <;> subst vx <;> refine ⟨?_,rfl,hl⟩ <;> linear_combination -hm

/-- The integrated momentum value agrees at any pair of endpoints. -/
theorem first_integral (u l : ℝ → ℝ) (m ν a b : ℝ)
    (hu : ∀ z ∈ uIcc a b, HasDerivAt u (deriv u z) z)
    (hl : ∀ z ∈ uIcc a b, HasDerivAt l (deriv l z) z)
    (huu : ∀ z ∈ uIcc a b, HasDerivAt (deriv u) (deriv (deriv u) z) z)
    (hm : ∀ z ∈ uIcc a b, ν*deriv (deriv u) z=(u z-m)*deriv u z+deriv l z/2) :
    (u b-m)^2/2+l b/2-ν*deriv u b=(u a-m)^2/2+l a/2-ν*deriv u a := by
  have hd (z : ℝ) (hz : z ∈ uIcc a b) :
      HasDerivAt (fun x => (u x-m)^2/2+l x/2-ν*deriv u x) 0 z := by
    convert (((((hu z hz).sub_const m).pow 2).div_const 2).add ((hl z hz).div_const 2)).sub
      ((huu z hz).const_mul ν) using 1
    linear_combination hm z hz
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume a b)
  simpa using sub_eq_zero.mp (by simpa using ht.symm)

theorem fast_equations (u l : ℝ → ℝ) (m A l₀ ν s : ℝ)
    (hu : HasDerivAt u (deriv u (ν*s)) (ν*s))
    (hl : HasDerivAt l (-rate (u (ν*s)) (l (ν*s))) (ν*s))
    (hm : (u (ν*s)-m)^2/2+l (ν*s)/2-ν*deriv u (ν*s)=(A^2+l₀)/2) :
    HasDerivAt (fun s => u (ν*s)-m)
      (((u (ν*s)-m)^2-A^2+(l (ν*s)-l₀))/2) s ∧
    HasDerivAt (fun s => l (ν*s)-l₀) (-ν*rate (u (ν*s)) (l (ν*s))) s := by
  have hs := (hasDerivAt_id s).const_mul ν
  constructor
  · convert (hu.comp s hs).sub_const m using 1
    linear_combination hm
  · convert (hl.comp s hs).sub_const l₀ using 1
    ring

/-- Derivative of the actual moving square root on its positive branch. -/
theorem root_jet (L : ℝ → ℝ) (A ν R s : ℝ) (hL : HasDerivAt L (-ν*R) s)
    (hpos : 0 < A^2-L s) :
    HasDerivAt (fun t => Real.sqrt (A^2-L t)) (ν*R/(2*Real.sqrt (A^2-L s))) s := by
  have h := (hasDerivAt_const s (A^2)).sub hL
  have hh := (((h.log hpos.ne').div_const 2).exp)
  have root (z : ℝ) (hz : 0 < z) : Real.exp (Real.log z/2)=Real.sqrt z := by
    rw [← Real.log_sqrt hz.le,Real.exp_log (Real.sqrt_pos.2 hz)]
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun t => Real.exp (Real.log (A^2-L t)/2))
  · convert hh using 1
    rw [root _ hpos]
    have hs := Real.sq_sqrt hpos.le
    have hsr := (Real.sqrt_pos.2 hpos).ne'
    field_simp [hsr,hpos.ne']
    nlinarith only [show Real.sqrt (A^2-L s)*Real.sqrt (A^2-L s)*(ν*R)=
      (A^2-L s)*(ν*R) by rw [← sq,hs]]
  · filter_upwards [h.continuousAt (lt_mem_nhds hpos)] with x hx
    exact (root _ hx).symm

theorem tracking_jet (U L : ℝ → ℝ) (A ν R s : ℝ) (hL : HasDerivAt L (-ν*R) s)
    (hpos : 0 < A^2-L s) (hU : HasDerivAt U (((U s)^2-A^2+L s)/2) s) :
    let r := Real.sqrt (A^2-L s)
    HasDerivAt (fun t => U t+Real.sqrt (A^2-L t))
      (-(r-U s)/2*(U s+r)+ν*R/(2*r)) s := by
  dsimp only
  convert hU.add (root_jet L A ν R s hL hpos) using 1
  have hs := Real.sq_sqrt hpos.le
  linear_combination -hs/2

/-- Positivity is derived from the variable-damping equation, independently
    of the constant-rate comparison used for the upper estimate. -/
theorem tracking_nonnegative (E D q : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hD : Continuous D)
    (hE : ∀ s ∈ Icc 0 T, HasDerivAt E (-D s*E s+q s) s)
    (hq : ∀ s ∈ Icc 0 T, 0 ≤ q s) (h0 : 0 ≤ E 0) : 0 ≤ E T := by
  let I := fun s : ℝ => ∫ t in (0:ℝ)..s, D t
  have hi (s : ℝ) : HasDerivAt I (D s) s :=
    intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 s)
      hD.stronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  let F := fun s => E s*Real.exp (I s)
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt F (Real.exp (I s)*q s) s := by
    convert (hE s hs).mul (hi s).exp using 1
    ring
  have hmono : MonotoneOn F (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hf s (interior_subset hs)).deriv]
    exact mul_nonneg (Real.exp_pos _).le (hq s (interior_subset hs))
  have ht := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hft : 0 ≤ E T*Real.exp (I T) := (mul_nonneg h0 (Real.exp_pos _).le).trans ht
  exact nonneg_of_mul_nonneg_left hft (Real.exp_pos _)

/-- Constant-rate comparison on an interval where the error is nonnegative,
    damping is at least d>0 and the source is at most d*K. -/
theorem tracking_exponential (E D q : ℝ → ℝ) (d K T : ℝ) (hT : 0 ≤ T)
    (hE : ∀ s ∈ Icc 0 T, HasDerivAt E (-D s*E s+q s) s)
    (hpos : ∀ s ∈ Icc 0 T, 0 ≤ E s) (hdamp : ∀ s ∈ Icc 0 T, d ≤ D s)
    (hsrc : ∀ s ∈ Icc 0 T, q s ≤ d*K) :
    E T ≤ K+(E 0-K)*Real.exp (-d*T) := by
  let F := fun s => (E s-K)*Real.exp (d*s)
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt F
      (Real.exp (d*s)*((-D s*E s+q s)+d*(E s-K))) s := by
    convert ((hE s hs).sub_const K).mul (((hasDerivAt_id s).const_mul d).exp) using 1
    dsimp
    ring
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have h := interior_subset hs
    rw [(hf s h).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hdamp s h)) (hpos s h),hsrc s h]
  have ht := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change (E T-K)*Real.exp (d*T) ≤ (E 0-K)*Real.exp (d*0) at ht
  simp only [mul_zero,Real.exp_zero,mul_one] at ht
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  linarith only [(le_div_iff₀ (Real.exp_pos (d*T))).2 ht]

/-- For a centered profile the signs of both fast variables follow from the
    equations. The stable-branch error consequently decays to a viscosity-scale bound. -/
theorem centered_tracking (U L R : ℝ → ℝ) (A ν M T : ℝ)
    (ha : 0 < A) (hν : 0 ≤ ν) (ht : 0 ≤ T) (hcU : Continuous U) (hcL : Continuous L)
    (hu0 : U 0 = 0) (hl0 : L 0 = 0)
    (hu : ∀ s ∈ Icc 0 T, HasDerivAt U (((U s)^2-A^2+L s)/2) s)
    (hl : ∀ s ∈ Icc 0 T, HasDerivAt L (-ν*R s) s)
    (hr : ∀ s ∈ Icc 0 T, 0 ≤ R s ∧ R s ≤ M) :
    let err := U T + Real.sqrt (A^2-L T)
    0 ≤ err ∧ err ≤ ν*M/A^2+(A-ν*M/A^2)*Real.exp (-(A/2)*T) := by
  have keep (E D S : ℝ → ℝ) (hc : Continuous D)
      (he : ∀ s ∈ Icc 0 T, HasDerivAt E (-D s*E s+S s) s)
      (hs : ∀ s ∈ Icc 0 T, 0 ≤ S s) (hini : 0 ≤ E 0)
      (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ E x := by
    exact tracking_nonnegative E D S x hx.1 hc
      (fun s h => he s ⟨h.1,h.2.trans hx.2⟩)
      (fun s h => hs s ⟨h.1,h.2.trans hx.2⟩) hini
  have hL (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ -L s := by
    apply keep (fun x => -L x) (fun _ => 0) (fun x => ν*R x) continuous_const _ _ _ s hs
    · intro x hx
      convert (hl x hx).neg using 1; ring
    · exact fun x hx => mul_nonneg hν (hr x hx).1
    · simp [hl0]
  have hU (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ -U s := by
    apply keep (fun x => -U x) (fun x => -U x/2) (fun x => (A^2-L x)/2) (by fun_prop) _ _ _ s hs
    · intro x hx
      convert (hu x hx).neg using 1; ring
    · intro x hx
      nlinarith only [sq_nonneg A, hL x hx]
    · simp [hu0]
  let r := fun s => Real.sqrt (A^2-L s)
  let E := fun s => U s+r s
  let D := fun s => (r s-U s)/2
  let S := fun s => ν*R s/(2*r s)
  have hp (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < A^2-L s := by
    nlinarith only [sq_pos_of_pos ha,hL s hs]
  have hgap (s : ℝ) (hs : s ∈ Icc 0 T) : A ≤ r s := by
    calc A = Real.sqrt (A^2) := (Real.sqrt_sq ha.le).symm
         _ ≤ r s := Real.sqrt_le_sqrt (by linarith only [hL s hs])
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt E (-D s*E s+S s) s := by
    dsimp [E,D,S,r]
    simpa only [neg_div] using tracking_jet U L A ν (R s) s (hl s hs) (hp s hs) (hu s hs)
  have hini : E 0 = A := by simp [E,r,hl0,hu0,Real.sqrt_sq ha.le]
  have hepos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ E s := by
    apply keep E D S (by dsimp [D,r]; fun_prop) he _ (ha.le.trans hini.ge) s hs
    intro x hx
    exact div_nonneg (mul_nonneg hν (hr x hx).1) (mul_nonneg (by norm_num) (ha.le.trans (hgap x hx)))
  have hbound := tracking_exponential E D S (A/2) (ν*M/A^2) T ht he hepos (by
    intro s hs
    dsimp [D]
    linarith only [hgap s hs,hU s hs]) (by
    intro s hs
    have hM := (hr s hs).1.trans (hr s hs).2
    have hspos := ha.trans_le (hgap s hs)
    calc S s ≤ ν*M/(2*r s) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hr s hs).2 hν) (by positivity)
         _ ≤ ν*M/(2*A) := div_le_div_of_nonneg_left (mul_nonneg hν hM) (by positivity) (by linarith only [hgap s hs])
         _ = A/2*(ν*M/A^2) := by field_simp [ha.ne']; ring)
  rw [hini] at hbound
  exact ⟨hepos T (right_mem_Icc.2 ht),hbound⟩

end TriplePointC.ObliqueLayer


