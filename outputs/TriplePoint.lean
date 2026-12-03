import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Local shock compatibility and the Hunter–Brio matching problem.
    Theorems concern traces at a vertex and a homogeneous local model. -/
namespace TriplePoint
noncomputable section

structure State where
  u : ℝ
  v : ℝ

/-- Jump conditions in a frame moving at (cx,cy), for a front x = a*y. -/
structure Jump (cx cy a : ℝ) (l r : State) : Prop where
  transverse : r.v - l.v = -a * (r.u - l.u)
  balance : (cx - cy * a) * (r.u - l.u) =
    (r.u^2 - l.u^2) / 2 - a * (r.v - l.v)

private theorem speed {cx cy a : ℝ} {l r : State}
    (h : Jump cx cy a l r) (hn : r.u ≠ l.u) :
    l.u + r.u = 2 * (cx - cy * a - a^2) := by
  have eqn := h.balance
  rw [h.transverse] at eqn
  have hprod : (l.u + r.u - 2 * (cx - cy*a - a^2)) * (r.u-l.u) = 0 := by
    linear_combination -2 * eqn
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hn))

theorem no_classical_triple {cx cy a b c : ℝ} {p q r : State}
    (ha : Jump cx cy a q r) (hb : Jump cx cy b r p) (hc : Jump cx cy c p q) :
    r.u = q.u ∨ p.u = r.u ∨ q.u = p.u := by
  by_contra! h
  obtain ⟨hra, hrb, hrc⟩ := h
  have A := speed ha hra
  have B := speed hb hrb
  have C := speed hc hrc
  have d1 : r.u - q.u = 2*(cx-cy*b-b^2) - 2*(cx-cy*c-c^2) := by linarith
  have d2 : p.u - r.u = 2*(cx-cy*c-c^2) - 2*(cx-cy*a-a^2) := by linarith
  have d3 : q.u - p.u = 2*(cx-cy*a-a^2) - 2*(cx-cy*b-b^2) := by linarith
  have hsum : a*(r.u-q.u)+b*(p.u-r.u)+c*(q.u-p.u)=0 := by
    linarith only [ha.transverse, hb.transverse, hc.transverse]
  rw [d1,d2,d3] at hsum
  have prod : (a-b)*(b-c)*(c-a)=0 := by linear_combination -(1/2:ℝ) * hsum
  rcases mul_eq_zero.mp prod with habc | hca
  · rcases mul_eq_zero.mp habc with hab | hbc
    · have := sub_eq_zero.mp hab
      subst b
      exact hrc (by linarith)
    · have := sub_eq_zero.mp hbc
      subst c
      exact hra (by linarith)
  · have := sub_eq_zero.mp hca
    subst a
    exact hrb (by linarith)

theorem moving_entropy_jump {cx cy a : ℝ} {l r : State} (h : Jump cx cy a l r) :
    (r.u^3/3 - r.v^2/2) - (l.u^3/3 - l.v^2/2) -
      a*(r.u*r.v - l.u*l.v) - (cx - a*cy)*((r.u^2-l.u^2)/2) =
        (r.u-l.u)^3/12 := by
  have hv : r.v = l.v - a*(r.u-l.u) := by linarith only [h.transverse]
  have H := h.balance
  rw [hv] at H ⊢
  linear_combination -(l.u+r.u)/2 * H

theorem stationary_entropy_jump {a : ℝ} {l r : State} (h : Jump 0 0 a l r) :
    (r.u^3/3 - r.v^2/2) - (l.u^3/3 - l.v^2/2) -
      a*(r.u*r.v - l.u*l.v) = (r.u-l.u)^3/12 := by
  simpa using moving_entropy_jump h

/-- In original moving coordinates (X,Y), the normalized coordinates are
    (X + p*Y, Y), with transverse frame velocity 2*p. -/
def frameState (cx p k : ℝ) (w : State) : State :=
  ⟨w.u + cx + p^2, w.v + p*w.u + k⟩

theorem jump_in_moving_frame {a : ℝ} {l r : State} (h : Jump 0 0 a l r)
    (cx p k : ℝ) :
    Jump cx (2*p) (a-p) (frameState cx p k l) (frameState cx p k r) := by
  constructor
  · dsimp [frameState]
    linear_combination h.transverse
  · dsimp [frameState]
    linear_combination h.balance - p*h.transverse

private theorem make_jump (a : ℝ) (l r : State)
    (hs : a^2 = -(l.u+r.u)/2) (hv : r.v-l.v = -a*(r.u-l.u)) :
    Jump 0 0 a l r := by
  refine ⟨hv, ?_⟩
  rw [hv]
  linear_combination -(r.u-l.u)*hs

/-- The positive inverse slope of a compressive shock in the steady hyperbolic chart. -/
def m (l r : ℝ) : ℝ := Real.sqrt (-(l+r)/2)

private theorem m_sq {l r : ℝ} (h : l+r ≤ 0) : (m l r)^2 = -(l+r)/2 :=
  Real.sq_sqrt (by linarith)

private theorem strict_rms {d e a b k : ℝ} (hd : 0 < d) (he : 0 < e)
    (hk : 0 ≤ k) (hab : a ≠ b)
    (hw : (d+e)*k^2 = d*a^2 + e*b^2) : d*a+e*b < (d+e)*k := by
  have identity : ((d+e)*k)^2 - (d*a+e*b)^2 = d*e*(a-b)^2 := by
    linear_combination (d+e)*hw
  have positive := mul_pos (mul_pos hd he) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))
  by_contra! hn
  have h0 : 0 ≤ (d+e)*k := mul_nonneg (by linarith) hk
  nlinarith only [identity, positive, mul_self_le_mul_self h0 hn]

def shockCurve (l x : ℝ) : ℝ := -(x-l)*m l x
def thirdV (l b c : ℝ) : ℝ := shockCurve l b - (c-b)*m b c
def fanCurve (l b c x : ℝ) : ℝ := thirdV l b c -
  (2/3)*((-x)*Real.sqrt (-x) - (-c)*Real.sqrt (-c))

private theorem general_shock_decreases {l x y : ℝ} (hl : l < 0) (hy : y < 0)
    (hxy : x < y) : shockCurve l y < shockCurve l x := by
  have hx := hxy.trans hy
  have sx := m_sq (l := l) (r := x) (by linarith)
  have sy := m_sq (l := l) (r := y) (by linarith)
  have hsl : m l y < m l x := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have factor : 0 < 2*((m l x)^2 + m l x*m l y + (m l y)^2 + l) := by
    have hm : 0 ≤ m l x * m l y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [sx, sy, hx, hy, hm]
  have rep (z : ℝ) (sz : (m l z)^2 = -(l+z)/2) :
      shockCurve l z = 2*(m l z)^3+2*l*m l z := by
    unfold shockCurve
    linear_combination -2*m l z*sz
  rw [rep x sx, rep y sy]
  nlinarith only [mul_pos (sub_pos.mpr hsl) factor]

private theorem general_fan_increases {l b c x y : ℝ} (hxy : x < y) (hy : y < 0) :
    fanCurve l b c x < fanCurve l b c y := by
  have hv : (-y)*Real.sqrt (-y) < (-x)*Real.sqrt (-x) := by
    exact (mul_lt_mul_of_pos_right (neg_lt_neg hxy) (Real.sqrt_pos.2 (by linarith))).trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (neg_le_neg hxy.le)) (by linarith))
  unfold fanCurve
  linarith

/-- Local four-state matching for arbitrary ordered, strictly hyperbolic incoming
    plus shocks, with the first transverse velocity normalized to zero. -/
theorem local_matching_general (l b c : ℝ) (hlb : l < b) (hbc : b < c) (hc : c < 0) :
    ∃! x : ℝ, b < x ∧ x < c ∧ shockCurve l x = fanCurve l b c x := by
  let F (x : ℝ) := shockCurve l x - fanCurve l b c x
  have hl := (hlb.trans hbc).trans hc
  have s13 := m_sq (l := l) (r := c) (by linarith)
  have s12 := m_sq (l := l) (r := b) (by linarith)
  have s23 := m_sq (l := b) (r := c) (by linarith)
  have diff : m b c < m l b := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hmean : ((b-l)+(c-b))*(m l c)^2 = (b-l)*(m l b)^2+(c-b)*(m b c)^2 := by
    rw [s13,s12,s23]
    ring
  have rms := strict_rms (sub_pos.mpr hlb) (sub_pos.mpr hbc)
    (show 0 ≤ m l c from Real.sqrt_nonneg _) (ne_of_gt diff) hmean
  have rhs : fanCurve l b c c = thirdV l b c := by simp [fanCurve]
  have lo : 0 < F b := by
    have h := general_fan_increases (l := l) (b := b) (c := c) hbc hc
    rw [rhs] at h
    change 0 < shockCurve l b - fanCurve l b c b
    unfold thirdV at h
    have hp : 0 < m b c := Real.sqrt_pos.2 (by linarith)
    linarith only [h, mul_pos (sub_pos.mpr hbc) hp]
  have hi : F c < 0 := by
    dsimp only [F]
    rw [rhs]
    unfold thirdV shockCurve
    linarith only [rms]
  have cf : Continuous F := by unfold F shockCurve m fanCurve; fun_prop
  obtain ⟨x,hx,hF⟩ := intermediate_value_Icc' hbc.le cf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F c) (F b) from ⟨hi.le,lo.le⟩)
  have hbx : b < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hxc : x < c := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  have eqsf : shockCurve l x = fanCurve l b c x := sub_eq_zero.mp hF
  refine ⟨x, ⟨hbx,hxc,eqsf⟩, ?_⟩
  rintro z ⟨_, hz, he⟩
  rcases lt_trichotomy z x with hh|hh|hh
  · linarith only [general_shock_decreases hl (hxc.trans hc) hh,
      general_fan_increases (l:=l) (b:=b) (c:=c) hh (hxc.trans hc), he, eqsf]
  · exact hh
  · linarith only [general_shock_decreases hl (hz.trans hc) hh,
      general_fan_increases (l:=l) (b:=b) (c:=c) hh (hz.trans hc), he, eqsf]

theorem general_ray_order {l b c x : ℝ} (hlb : l < b) (hbx : b < x)
    (hxc : x < c) (hc : c < 0) :
    -Real.sqrt (-x) < -Real.sqrt (-c) ∧ -Real.sqrt (-c) < 0 ∧
      0 < m b c ∧ m b c < m l x ∧ m l x < m l b := by
  refine ⟨neg_lt_neg (Real.sqrt_lt_sqrt (by linarith) (neg_lt_neg hxc)),
    neg_neg_of_pos (Real.sqrt_pos.2 (by linarith)), Real.sqrt_pos.2 (by linarith),
    Real.sqrt_lt_sqrt (by linarith) (by linarith),
    Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩

theorem general_three_jumps {l b c x : ℝ} (hlb : l < b) (hbx : b < x)
    (hxc : x < c) (hc : c < 0) :
    Jump 0 0 (m l b) ⟨b, shockCurve l b⟩ ⟨l,0⟩ ∧
    Jump 0 0 (m b c) ⟨c,thirdV l b c⟩ ⟨b,shockCurve l b⟩ ∧
    Jump 0 0 (m l x) ⟨x,shockCurve l x⟩ ⟨l,0⟩ := by
  refine ⟨make_jump _ _ _ ?_ ?_, make_jump _ _ _ ?_ ?_, make_jump _ _ _ ?_ ?_⟩
  · change (m l b)^2 = -(b+l)/2
    rw [m_sq (by linarith)]
    ring
  · dsimp [shockCurve]; ring
  · change (m b c)^2 = -(c+b)/2
    rw [m_sq (by linarith)]
    ring
  · dsimp [thirdV]; ring
  · change (m l x)^2 = -(x+l)/2
    rw [m_sq (by linarith)]
    ring
  · dsimp [shockCurve]; ring

theorem fan_edge {l b c s : ℝ} (hs : s ≤ 0) :
    -(-Real.sqrt (-s))^2 = s ∧
    thirdV l b c + (2/3)*((-c)*Real.sqrt (-c)) +
      (2/3)*(-Real.sqrt (-s))^3 = fanCurve l b c s := by
  have h := Real.sq_sqrt (neg_nonneg.mpr hs)
  constructor
  · nlinarith only [h]
  · unfold fanCurve
    linear_combination -(2/3 : ℝ)*Real.sqrt (-s)*h

/-- Smooth angular fan solves both equations after substitution of a = x/y. -/
theorem smooth_fan (a k : ℝ) :
    HasDerivAt (fun t : ℝ => -t^2) (-2*a) a ∧
    HasDerivAt (fun t : ℝ => k+(2/3)*t^3) (2*a^2) a ∧
    (-a^2)*(-2*a) - a*(2*a^2) = 0 ∧ (2*a^2)+a*(-2*a) = 0 := by
  refine ⟨?_, ?_, by ring, by ring⟩
  · have H : HasDerivAt (fun t : ℝ => -t^2) (-(↑(2:ℕ)*a^(2-1:ℕ))) a :=
      HasDerivAt.neg (hasDerivAt_pow 2 a)
    convert H using 1
    ring
  · have H : HasDerivAt (fun t : ℝ => k+(2/3)*t^3)
        (0+(2/3)*(↑(3:ℕ)*a^(3-1:ℕ))) a :=
      HasDerivAt.add (hasDerivAt_const a k) (HasDerivAt.const_mul _ (hasDerivAt_pow 3 a))
    convert H using 1
    ring

/-- The preassigned Hunter–Brio data as an exact rational specialization. -/
theorem unique_matched_state :
    ∃! x : ℝ, -1/16 < x ∧ x < -1/80 ∧
      shockCurve (-17/16) x = fanCurve (-17/16) (-1/16) (-1/80) x :=
  local_matching_general _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- Mechanical entropy and its flux in the one-dimensional p-system chart.
    The conserved coordinates are (u^2/2, v), with u strictly negative. -/
def mechanical (w : State) : ℝ := -w.u^3/3 + w.v^2/2
def mechanicalFlux (w : State) : ℝ := w.u*w.v

theorem psystem_entropy_jump {l r : State} {σ : ℝ}
    (hp : σ*((r.u^2-l.u^2)/2) = -(r.v-l.v))
    (hv : r.u-l.u = σ*(r.v-l.v)) :
    mechanicalFlux r - mechanicalFlux l - σ*(mechanical r-mechanical l) =
      σ*(r.u-l.u)^3/12 := by
  unfold mechanicalFlux mechanical
  linear_combination ((r.u+l.u)/2)*hp + ((r.v+l.v)/2)*hv

theorem psystem_compression_iff {l r : State} {σ : ℝ}
    (hp : σ*((r.u^2-l.u^2)/2) = -(r.v-l.v))
    (hv : r.u-l.u = σ*(r.v-l.v)) :
    mechanicalFlux r - mechanicalFlux l - σ*(mechanical r-mechanical l) ≤ 0 ↔
      σ*(r.u-l.u) ≤ 0 := by
  rw [psystem_entropy_jump hp hv]
  by_cases h : r.u-l.u = 0
  · simp [h]
  have hpos : 0 < (r.u-l.u)^2/12 := by positivity
  rw [show σ*(r.u-l.u)^3/12 = (σ*(r.u-l.u))*((r.u-l.u)^2/12) by ring]
  constructor
  · intro hle
    by_contra! hgt
    exact (not_lt_of_ge hle) (mul_pos hgt hpos)
  · intro hle
    exact mul_nonpos_of_nonpos_of_nonneg hle hpos.le

/-- A supporting-plane remainder controls the change in an arbitrary
    entropy defect along a differentiable Hugoniot curve. dp and dv are
    the jumps of the conserved coordinates, fp and fv the flux derivatives. -/
theorem hugoniot_entropy_derivative {gp gv dp dv fp fv p' v' σ σ' de : ℝ}
    (hp : fp = σ*p' + σ'*dp) (hv : fv = σ*v' + σ'*dv)
    (hσ : σ' ≤ 0) (hconv : 0 ≤ gp*dp + gv*dv - de) :
    gp*fp + gv*fv - σ*(gp*p' + gv*v') - σ'*de ≤ 0 := by
  rw [hp, hv]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hσ hconv]

/-- Relative mechanical entropy and flux, written in the primitive coordinates. -/
theorem relative_mechanical_pair (w b : State) :
    (mechanical w - mechanical b + b.u*((w.u^2-b.u^2)/2) - b.v*(w.v-b.v) =
      -(2*w.u+b.u)*(w.u-b.u)^2/6 + (w.v-b.v)^2/2) ∧
    (mechanicalFlux w - mechanicalFlux b - b.u*(w.v-b.v) - b.v*(w.u-b.u) =
      (w.u-b.u)*(w.v-b.v)) := by
  unfold mechanical mechanicalFlux
  constructor <;> ring

/-- Denominator-free Taylor remainder for the pressure in the expanding fan. -/
theorem pressure_remainder (u w : ℝ) (hw : w < 0) :
    (-2*w)*(u-w-(u^2-w^2)/(2*w)) = (u-w)^2 ∧
      0 ≤ u-w-(u^2-w^2)/(2*w) := by
  have hn : 2*w ≠ 0 := ne_of_lt (by linarith)
  have identity : (-2*w)*(u-w-(u^2-w^2)/(2*w)) = (u-w)^2 := by
    linear_combination -((div_mul_cancel₀ (u^2-w^2) hn).symm)
  refine ⟨identity, ?_⟩
  by_contra! h
  have hh := mul_neg_of_pos_of_neg (show 0 < -2*w by linarith) h
  nlinarith only [hh, identity, sq_nonneg (u-w)]

/-- Parameter b is the positive inverse shock speed; the left transverse
    velocity is set to zero, which does not change relative flux or entropy. -/
def shockStateAtSlope (l b : ℝ) : State := ⟨-2*b^2-l, 2*b*(b^2+l)⟩

def scaledBoundaryFlux (d : ℝ) (w b : State) : ℝ :=
  d*((w.u-b.u)*(w.v-b.v)) -
    (2*w.u+b.u)*(w.u-b.u)^2/6 + (w.v-b.v)^2/2

private def boundaryPrimitive (l d z : ℝ) : ℝ :=
  (10/3)*z^6 - (4*d)*z^5 + (6*l)*z^4 -
    (8*d*l)*z^3 + (2*l^2)*z^2 - (4*d*l^2)*z

/-- The boundary flux against any comparison state on the same 1-shock
    curve is nonpositive, including the zero-strength actual shock. -/
theorem shock_boundary_flux_nonpos {l lo hi d x : ℝ}
    (hlo : 0 ≤ lo) (hlower : 0 ≤ 2*lo^2+l) (hupper : hi^2+l ≤ 0)
    (hd : d ∈ Set.Icc lo hi) (hx : x ∈ Set.Icc lo hi) :
    scaledBoundaryFlux d (shockStateAtSlope l d) (shockStateAtSlope l x) ≤ 0 := by
  let F := boundaryPrimitive l d
  have value (z : ℝ) : scaledBoundaryFlux d (shockStateAtSlope l d)
      (shockStateAtSlope l z) = F z - F d := by
    dsimp [F, boundaryPrimitive, scaledBoundaryFlux, shockStateAtSlope]
    ring
  have derivF (z : ℝ) : HasDerivAt F (4*(z-d)*(z^2+l)*(5*z^2+l)) z := by
    have term (k : ℝ) (n : ℕ) := (hasDerivAt_pow n z).const_mul k
    have d1 := (term (10/3) 6).sub (term (4*d) 5)
    have d2 := (d1.add (term (6*l) 4)).sub (term (8*d*l) 3)
    have d3 := (d2.add (term (2*l^2) 2)).sub ((hasDerivAt_id z).const_mul (4*d*l^2))
    convert d3 using 1
    norm_num
    ring
  have fc : Continuous F := continuous_iff_continuousAt.mpr fun z => (derivF z).continuousAt
  have signs {z : ℝ} (hz : z ∈ Set.Icc lo hi) : z^2+l ≤ 0 ∧ 0 ≤ 5*z^2+l := by
    have hs := mul_self_le_mul_self hlo hz.1
    have ht := mul_self_le_mul_self (hlo.trans hz.1) hz.2
    constructor <;> nlinarith only [hs, ht, hlower, hupper, sq_nonneg z]
  rw [value]
  rcases lt_trichotomy x d with h | h | h
  · obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_slope F _ h fc.continuousOn (fun z _ => derivF z)
    obtain ⟨hs, ht⟩ := signs (z := z) ⟨hx.1.trans hz.1.le, hz.2.le.trans hd.2⟩
    have pos : 0 ≤ 4*(z-d)*(z^2+l)*(5*z^2+l) :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hz.2]) hs) ht
    have := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp eq
    linarith only [this, mul_nonneg pos (sub_pos.mpr h).le]
  · simp [h]
  · obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_slope F _ h fc.continuousOn (fun z _ => derivF z)
    obtain ⟨hs, ht⟩ := signs (z := z) ⟨hd.1.trans hz.1.le, hz.2.le.trans hx.2⟩
    have neg : 4*(z-d)*(z^2+l)*(5*z^2+l) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith [hz.1]) hs) ht
    have := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp eq
    linarith only [this, mul_nonpos_of_nonpos_of_nonneg neg (sub_pos.mpr h).le]

/-- Accumulation at arbitrarily small positive scales in a metric space. -/
def IsScaleCluster {A : Type*} [PseudoMetricSpace A] (f : ℝ → A) (x : A) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ r : ℝ, 0 < r ∧ r < δ ∧ dist (f r) x < ε

/-- A limit of positive dilations of a tangent is again obtainable at small
    scales. The map π allows restriction to the outgoing half-plane. -/
theorem transfer_scale_cluster {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : ℝ → A) (π : A → B) (dilate : ℝ → A → B) (h : A) (g : B)
    (hc : IsScaleCluster f h)
    (hcontinuous : ∀ k > 0, ContinuousAt (dilate k) h)
    (hcompose : ∀ k > 0, ∀ r > 0, dilate k (f r) = π (f (k*r)))
    (happrox : ∀ ε > 0, ∃ k > 0, dist (dilate k h) g < ε) :
    IsScaleCluster (π ∘ f) g := by
  intro ε hε δ hδ
  have hh : 0 < ε/2 := half_pos hε
  obtain ⟨k, hk, hnear⟩ := happrox (ε/2) hh
  obtain ⟨ρ, hρ, hmap⟩ := (Metric.continuousAt_iff.mp (hcontinuous k hk)) (ε/2) hh
  obtain ⟨r, hr, hrδ, hdist⟩ := hc ρ hρ (δ/k) (div_pos hδ hk)
  refine ⟨k*r, mul_pos hk hr, ?_, ?_⟩
  · linarith only [(lt_div_iff₀ hk).mp hrδ, mul_comm r k]
  · change dist (π (f (k*r))) g < ε
    rw [← hcompose k hk r hr]
    exact (dist_triangle _ _ _).trans_lt (by linarith only [hmap hdist, hnear])

/-- Weighted strip reconstruction for smooth longitudinal slices. -/
theorem weighted_strip_primitive (b db weight : ℝ → ℝ) (left right x : ℝ)
    (hd : ∀ z, HasDerivAt b (db z) z) (hc : Continuous db)
    (hw : (∫ z in left..right, weight z) = 1) :
    (∫ z in left..right, weight z * (b z + ∫ t in z..x, db t)) = b x := by
  have primitive (z : ℝ) : (∫ t in z..x, db t) = b x - b z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable z x)
  simp_rw [primitive, add_sub_cancel]
  rw [intervalIntegral.integral_mul_const, hw, one_mul]

/-- A strip estimate on sufficiently late indices for each fixed smoothing
    length also allows for a vanishing viscosity remainder. -/
theorem strip_reconstruction_cauchy_eventually {U G V : Type*}
    [PseudoMetricSpace U] [PseudoMetricSpace G] [PseudoMetricSpace V]
    (u : ℕ → U) (g : ℕ → G) (v : ℕ → V) {C : ℝ} (hC : 0 < C)
    (hu : CauchySeq u) (hg : CauchySeq g)
    (bound : ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ K : ℕ, ∀ n ≥ K, ∀ m ≥ K,
      dist (v n) (v m) ≤ C*(e + dist (g n) (g m) + dist (u n) (u m)/e)) :
    CauchySeq v := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let e := min 1 (ε/(4*C))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hsmall : e ≤ ε/(4*C) := min_le_right _ _
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (e*e) (mul_pos he he)
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hg e he
  obtain ⟨K, hK⟩ := bound e he (min_le_left _ _)
  refine ⟨max (max N M) K, ?_⟩
  intro n hn m hm
  have hn' : max N M ≤ n := (le_max_left _ _).trans hn
  have hm' : max N M ≤ m := (le_max_left _ _).trans hm
  have du := hN n ((le_max_left _ _).trans hn') m ((le_max_left _ _).trans hm')
  have dg := hM n ((le_max_right _ _).trans hn') m ((le_max_right _ _).trans hm')
  have dq : dist (u n) (u m)/e < e := (div_lt_iff₀ he).mpr du
  have hsum : e + dist (g n) (g m) + dist (u n) (u m)/e < 3*e := by linarith
  have hscale := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hsmall
  exact (hK n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)).trans_lt
    ((mul_lt_mul_of_pos_left hsum hC).trans_le (by nlinarith [mul_pos hC he]))

theorem strip_reconstruction_cauchy {U G V : Type*}
    [PseudoMetricSpace U] [PseudoMetricSpace G] [PseudoMetricSpace V]
    (u : ℕ → U) (g : ℕ → G) (v : ℕ → V) {C : ℝ} (hC : 0 < C)
    (hu : CauchySeq u) (hg : CauchySeq g)
    (bound : ∀ n m : ℕ, ∀ e : ℝ, 0 < e → e ≤ 1 →
      dist (v n) (v m) ≤ C*(e + dist (g n) (g m) + dist (u n) (u m)/e)) :
    CauchySeq v :=
  strip_reconstruction_cauchy_eventually u g v hC hu hg
    (fun e he he1 => ⟨0, fun n _ m _ => bound n m e he he1⟩)

/-- A derivative lower bound on the active reaction primitive controls
    errors in its inverse, including when one progress variable is zero. -/
theorem reaction_inverse_estimate (A : ℝ → ℝ) {k x y : ℝ}
    (hk : 0 < k) (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1)
    (hc : ContinuousOn A (Set.Ico 0 1))
    (hd : ∀ z ∈ Set.Ioo (0 : ℝ) 1, k ≤ deriv A z) :
    |x-y| ≤ |A x-A y|/k := by
  have step {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (hb : b ∈ Set.Ico (0 : ℝ) 1)
      (hab : a < b) : (b-a)*k ≤ A b-A a := by
    have subset : Set.Icc a b ⊆ Set.Ico (0 : ℝ) 1 := fun z hz =>
      ⟨ha.1.trans hz.1, hz.2.trans_lt hb.2⟩
    have inside {z : ℝ} (hz : z ∈ Set.Ioo a b) : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨ha.1.trans_lt hz.1, hz.2.trans hb.2⟩
    obtain ⟨z, hz, eq⟩ := exists_deriv_eq_slope A hab (hc.mono subset)
      (fun z hz => (differentiableAt_of_deriv_ne_zero (hk.trans_le (hd z (inside hz))).ne').differentiableWithinAt)
    calc
      (b-a)*k = k*(b-a) := mul_comm _ _
      _ ≤ A b-A a := (le_div_iff₀ (sub_pos.mpr hab)).mp (eq ▸ hd z (inside hz))
  apply (le_div_iff₀ hk).mpr
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_of_neg (sub_neg.mpr h), abs_sub_comm (A x) (A y)]
    simpa only [neg_sub] using (step hx hy h).trans (le_abs_self _)
  · simp [h]
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact (step hy hx h).trans (le_abs_self _)

/-- A smoothed trace has exactly one ignition front if the two tails
    straddle the threshold and the trace decreases within the transition layer. -/
theorem ignition_front_of_crossing (f : ℝ → ℝ) {a b level : ℝ} (hab : a < b)
    (hc : Continuous f) (hleft : ∀ z ≤ a, level < f z) (hright : ∀ z ≥ b, f z < level)
    (hneg : ∀ z ∈ Set.Ioo a b, deriv f z < 0) :
    ∃ x ∈ Set.Ioo a b, f x = level ∧
      (∀ z < x, level < f z) ∧ (∀ z > x, f z < level) := by
  have anti : StrictAntiOn f (Set.Icc a b) := strictAntiOn_of_deriv_neg
    (convex_Icc a b) hc.continuousOn (by simpa only [interior_Icc] using hneg)
  obtain ⟨x, hx, eq⟩ := intermediate_value_Icc' hab.le hc.continuousOn
    (show level ∈ Set.Icc (f b) (f a) from ⟨(hright b le_rfl).le, (hleft a le_rfl).le⟩)
  have ax : a < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith [hleft a le_rfl])
  have xb : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; linarith [hright x le_rfl])
  refine ⟨x, ⟨ax, xb⟩, eq, ?_, ?_⟩
  · intro z hz
    by_cases hza : z ≤ a
    · exact hleft z hza
    · rw [← eq]
      exact anti ⟨le_of_not_ge hza, hz.le.trans hx.2⟩ hx hz
  · intro z hz
    by_cases hzb : b ≤ z
    · exact hright z hzb
    · rw [← eq]
      exact anti hx ⟨hx.1.trans hz.le, le_of_not_ge hzb⟩ hz

/-- While only the first fraction of progress has been consumed, activity
    gives a positive lower bound on the square of the positive velocity. -/
theorem active_progress_square {q u lam : ℝ} (hq : 0 ≤ q)
    (hsmall : q*lam ≤ 1/2) (hon : 1 ≤ Real.sqrt q*u + q*lam) :
    1 ≤ 4*q*(max u 0)^2 := by
  have h : (1:ℝ) ≤ 2*(Real.sqrt q*u) := by linarith
  have hu : 0 ≤ u := by
    by_contra! hn
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg q) hn.le]
  rw [max_eq_left hu]
  calc
    1 ≤ (2*(Real.sqrt q*u))^2 := by nlinarith only [mul_self_le_mul_self zero_le_one h]
    _ = 4*q*u^2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hq]; ring

/-- Clipping at a fixed positive progress level controls the full column. -/
theorem clipped_column_bound {lam δ : ℝ} (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) : δ*lam ≤ min lam δ := by
  exact le_min (by simpa using mul_le_mul_of_nonneg_right hd1 hl)
    (by simpa using mul_le_mul_of_nonneg_left hl1 hd)

open MeasureTheory in
open scoped ENNReal in
/-- Ordering all upstream tails orders integrals of all cumulative weights.
    The two measures may already include different constants or densities. -/
theorem weighted_tail_domination (μ η : Measure ℝ) [SFinite μ] [SFinite η]
    (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (htail : ∀ x : ℝ, μ (Set.Ici x) ≤ η (Set.Ici x)) :
    (∫⁻ z, ∫⁻ x : ℝ, (if x ≤ z then w x else 0) ∂volume ∂μ) ≤
      ∫⁻ z, ∫⁻ x : ℝ, (if x ≤ z then w x else 0) ∂volume ∂η := by
  have layer (m : Measure ℝ) [SFinite m] :
      (∫⁻ z, ∫⁻ x : ℝ, (if x ≤ z then w x else 0) ∂volume ∂m) =
        ∫⁻ x : ℝ, w x * m (Set.Ici x) := by
    have hm : Measurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then w p.2 else 0) :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (hw.comp measurable_snd) measurable_const
    rw [lintegral_lintegral_swap (f := fun z x : ℝ => if x ≤ z then w x else 0) hm.aemeasurable]
    apply lintegral_congr
    intro x
    simpa only [Set.indicator, Set.mem_Ici] using
      (lintegral_indicator_const (μ := m) (s := Set.Ici x) measurableSet_Ici (w x))
  rw [layer μ, layer η]
  exact lintegral_mono (fun x => mul_le_mul_left' (htail x) (w x))

/-- Weighted entropy uses only an upper bound on velocity. Negative cubic
    flux and the transverse square are retained on the dissipation side. -/
theorem weighted_flux_budget {u v M ν a w p b : ℝ}
    (hM : 0 ≤ M) (hu : u ≤ M) (hν : 0 ≤ ν)
    (hp : 0 ≤ p) (hpw : p ≤ a*w) (hb : b ≤ a^2*w) :
    p*(u^3/3-v^2/2) + ν*b*u^2/2 + p*v^2/2 + p*(max (-u) 0)^3/3 ≤
      (2*a*M/3+ν*a^2)*w*u^2/2 := by
  have cubic : u^3 + (max (-u) 0)^3 ≤ M*u^2 := by
    by_cases h : 0 ≤ u
    · rw [max_eq_right (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
    · rw [max_eq_left (by linarith)]
      nlinarith only [mul_nonneg hM (sq_nonneg u)]
  nlinarith only [mul_le_mul_of_nonneg_left cubic hp,
    mul_le_mul_of_nonneg_right hpw (mul_nonneg hM (sq_nonneg u)),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hν (sq_nonneg u))]

/-- Optimization of the exponential upstream tail bound. -/
theorem upstream_exponent_minimum {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    0 < d/(2*b) ∧
      b*(d/(2*b))^2-d*(d/(2*b)) = -d^2/(4*b) ∧
      ∀ a : ℝ, -d^2/(4*b) ≤ b*a^2-d*a := by
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    ring
  · intro a
    apply (div_le_iff₀ (show 0 < 4*b by positivity)).mpr
    nlinarith only [sq_nonneg (2*b*a-d)]

/-- A classical differential version of the energy argument, retaining
    the accumulated nonnegative dissipation in the final estimate. -/
theorem energy_with_dissipation_gronwall (E D e d : ℝ → ℝ) {B t : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hE : ∀ x, HasDerivAt E (e x) x)
    (hD : ∀ x, HasDerivAt D (d x) x) (hd0 : D 0 = 0)
    (hpos : ∀ x ∈ Set.Icc 0 t, 0 ≤ D x)
    (hbudget : ∀ x ∈ Set.Icc 0 t, e x + d x ≤ B*E x) :
    E t + D t ≤ E 0 * Real.exp (B*t) := by
  let G (x : ℝ) := Real.exp (-B*x)*(E x + D x)
  have derivative (x : ℝ) : HasDerivAt G
      (Real.exp (-B*x)*((e x + d x)-B*(E x + D x))) x := by
    have factor := ((hasDerivAt_id x).const_mul (-B)).exp
    convert factor.mul ((hE x).add (hD x)) using 1
    simp only [id_eq]
    ring
  have anti : AntitoneOn G (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (continuous_iff_continuousAt.mpr (fun x => (derivative x).continuousAt)).continuousOn
      (fun x _ => (derivative x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hi : x ∈ Set.Icc 0 t := interior_subset hx
    rw [(derivative x).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    nlinarith only [hbudget x hi, mul_nonneg hB (hpos x hi)]
  have bound := anti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  change Real.exp (-B*t)*(E t + D t) ≤ Real.exp (-B*0)*(E 0 + D 0) at bound
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul] at bound
  simpa [hd0] using (div_le_iff₀ (Real.exp_pos (B*t))).mp bound

/-- The primitive of a longitudinal derivative is fixed by its right trace. -/
theorem primitive_of_flux_derivative (F dF : ℝ → ℝ) (x b : ℝ)
    (hd : ∀ z, HasDerivAt F (dF z) z) (hc : Continuous dF) (hb : F b = 0) :
    -(∫ z in x..b, dF z) = F x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (hc.intervalIntegrable x b), hb]
  ring

/-- A mixed kernel equation and a zero boundary value give the
    time derivative used in the longitudinal mode propagator. -/
theorem kernel_time_primitive (K Q : ℝ → ℝ) (c s : ℝ) (hc : Continuous K)
    (hQ : ∀ z, HasDerivAt Q (-c * K z) z) (h0 : Q 0 = 0) :
    Q s = -c * ∫ z in (0 : ℝ)..s, K z := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := s) (fun z _ => hQ z)
    ((continuous_const.mul hc).intervalIntegrable 0 s)
  rw [intervalIntegral.integral_const_mul, h0, sub_zero] at h
  exact h.symm

/-- A normalized angular average preserves a pointwise upper bound. -/
theorem angle_average_upper (g : ℝ → ℝ) {p m : ℝ} (hp : 0 < p)
    (hc : Continuous g) (hg : ∀ z ∈ Set.Icc 0 p, g z ≤ m) :
    (∫ z in (0 : ℝ)..p, g z) / p ≤ m := by
  apply (div_le_iff₀ hp).mpr
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hp.le
    (hc.intervalIntegrable 0 p) (continuous_const.intervalIntegrable 0 p) hg
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- A nonnegative time density integrates against the triangular kernel
    with cost at most the time horizon times its integral. -/
theorem triangular_time_bound (N : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hc : Continuous N) (hn : ∀ z ∈ Set.Icc 0 t, 0 ≤ N z) :
    (∫ z in (0 : ℝ)..t, (t-z)*N z) ≤ t * ∫ z in (0 : ℝ)..t, N z := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht
    (((continuous_const.sub continuous_id).mul hc).intervalIntegrable 0 t)
    ((continuous_const.mul hc).intervalIntegrable 0 t)
  intro z hz
  exact mul_le_mul_of_nonneg_right (sub_le_self t hz.1) (hn z hz)

/-- On the exponential side of the drifted heat potential (positive drift),
    the classical operator vanishes and the boundary slope gives unit mass. -/
theorem drift_potential_slope {d ν : ℝ} (hd : 0 < d) (hv : 0 < ν) :
    (∀ x : ℝ, HasDerivAt (fun z : ℝ => Real.exp ((d/ν)*z)/d)
      (Real.exp ((d/ν)*x)/ν) x) ∧
    (∀ x : ℝ, HasDerivAt (fun z : ℝ => Real.exp ((d/ν)*z)/ν)
      ((d/ν)*(Real.exp ((d/ν)*x)/ν)) x) ∧
    ν*(0-Real.exp ((d/ν)*0)/ν) = -1 := by
  have he (x : ℝ) : HasDerivAt (fun z : ℝ => Real.exp ((d/ν)*z))
      (Real.exp ((d/ν)*x)*(d/ν)) x := by
    simpa using ((hasDerivAt_id x).const_mul (d/ν)).exp
  refine ⟨?_, ?_, ?_⟩
  · intro x
    convert (he x).div_const d using 1
    field_simp
    ring
  · intro x
    convert (he x).div_const ν using 1
    ring
  · simp [hv.ne']

/-- The closest time for a uniformly increasing path also bounds the
    distance at every other time, including targets outside its image. -/
theorem drift_time_projection (h : ℝ → ℝ) {t d : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn h (Set.Icc 0 t)) (z : ℝ)
    (hs : ∀ x ∈ Set.Icc 0 t, ∀ y ∈ Set.Icc 0 t, x ≤ y →
      d*(y-x) ≤ h y-h x) :
    ∃ r ∈ Set.Icc 0 t, ∀ s ∈ Set.Icc 0 t, d*|s-r| ≤ |z-h s| := by
  have h0 := Set.left_mem_Icc.mpr ht
  have hT := Set.right_mem_Icc.mpr ht
  by_cases hl : z ≤ h 0
  · refine ⟨0, h0, ?_⟩
    intro s hS
    rw [sub_zero, abs_of_nonneg hS.1]
    linarith only [hs 0 h0 s hS hS.1, neg_le_abs (z-h s), hl]
  by_cases hr : h t ≤ z
  · refine ⟨t, hT, ?_⟩
    intro s hS
    rw [abs_of_nonpos (sub_nonpos.mpr hS.2)]
    linarith only [hs s hS t hT hS.2, le_abs_self (z-h s), hr]
  obtain ⟨r, hR, he⟩ := intermediate_value_Icc ht hc
    (show z ∈ Set.Icc (h 0) (h t) from ⟨(not_le.mp hl).le, (not_le.mp hr).le⟩)
  refine ⟨r, hR, ?_⟩
  intro s hS
  rcases le_total r s with hrs | hsr
  · rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
    linarith only [hs r hR s hS hrs, he, neg_le_abs (z-h s)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hsr)]
    linarith only [hs s hS r hR hsr, he, le_abs_self (z-h s)]

/-- Longitudinal phase and transverse position on one family of rays. -/
theorem curved_ray_derivatives (b p : ℝ → ℝ) {z k r : ℝ}
    (hb : HasDerivAt b (p z) z) (hp : HasDerivAt p k z) :
    HasDerivAt (fun w : ℝ => w-2*r*p w) (1-2*r*k) z ∧
    HasDerivAt (fun w : ℝ => b w-r*(p w)^2) (p z*(1-2*r*k)) z := by
  constructor
  · exact (hasDerivAt_id z).sub (hp.const_mul (2*r))
  · convert hb.sub ((hp.pow 2).const_mul r) using 1
    ring

/-- The derivative at a fixed observation point is independent of the
    derivative of the inverse ray map.  The launch time is t-r. -/
theorem arrival_phase_speed {r p k v py dz : ℝ}
    (hy : dz-2*p-2*r*(-py+k*dz) = 0) :
    -v+p*dz-p^2-2*r*p*(-py+k*dz) = p^2-v := by
  linear_combination p * hy

/-- The eikonal and two amplitude equations cancel every singular term. -/
theorem curved_profile_residual
    (p k pr a ar ay ayy b br by' byy f f1 f2 f3 : ℝ)
    (he : pr = p^2) (ha : ar = 2*p*ay+k*a)
    (hb : br = 2*p*by'+k*b-ayy) :
    ar*f2-a*pr*f3+br*f1-b*pr*f2 -
      (-ayy*f1+(2*ay*p+a*k)*f2-a*p^2*f3
       -byy*f+(2*by'*p+b*k)*f1-b*p^2*f2) = byy*f := by
  rw [he, ha, hb]
  ring

/-- Monotonicity in distance transfers a straight-path occupation bound to
    an increasing curved arrival path. Integrability permits a singularity at zero. -/
theorem curved_kernel_occupation (K : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {t d z B : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn h (Set.Icc 0 t))
    (hs : ∀ x ∈ Set.Icc 0 t, ∀ y ∈ Set.Icc 0 t, x ≤ y → d*(y-x) ≤ h y-h x)
    (hm : ∀ s ∈ Set.Icc 0 t, Antitone (K s))
    (hi : IntervalIntegrable (fun s => K s |z-h s|) MeasureTheory.volume 0 t)
    (href : ∀ r ∈ Set.Icc 0 t,
      IntervalIntegrable (fun s => K s (d*|s-r|)) MeasureTheory.volume 0 t ∧
      (∫ s in (0 : ℝ)..t, K s (d*|s-r|)) ≤ B) :
    (∫ s in (0 : ℝ)..t, K s |z-h s|) ≤ B := by
  obtain ⟨r, hr, hdist⟩ := drift_time_projection h ht hc z hs
  obtain ⟨hint, hmass⟩ := href r hr
  exact (intervalIntegral.integral_mono_on ht hi hint
    (fun s hS => hm s hS (hdist s hS))).trans hmass

/-- An inclusive ignition threshold is active at an infimum exactly when
    every upper iterate is active. -/
theorem ignition_at_infimum (Y : ℕ → ℝ) {l a : ℝ}
    (h : IsGLB (Set.range Y) l) : a ≤ l ↔ ∀ n, a ≤ Y n := by
  constructor
  · intro ha n
    exact ha.trans (h.1 (Set.mem_range_self n))
  · intro ha
    apply h.2
    rintro z ⟨n, rfl⟩
    exact ha n

/-- Comparison with all upper iterates gives maximality once the limit
    has been shown to solve the integral equation. -/
theorem upper_iteration_maximal {X : Type*} [PartialOrder X]
    (F : X → X) (hm : Monotone F) (U : ℕ → X) (p : X)
    (hs : ∀ n, U (n+1) = F (U n)) (hl : IsGLB (Set.range U) p)
    (hp : F p = p) : F p = p ∧ ∀ x, F x = x → x ≤ U 0 → x ≤ p := by
  refine ⟨hp, ?_⟩
  intro x hx h0
  have h (n : ℕ) : x ≤ U n := by
    induction n with
    | zero => exact h0
    | succ n hn =>
      calc
        x = F x := hx.symm
        _ ≤ F (U n) := hm hn
        _ = U (n+1) := (hs n).symm
  apply hl.2
  rintro z ⟨n, rfl⟩
  exact h n

/-- Integration of the heat evolution with a moving flux. -/
theorem moving_heat_flux (Y P Q : ℝ → ℝ) (c ν t : ℝ)
    (hp : Continuous P) (hq : Continuous Q)
    (hd : ∀ s, HasDerivAt Y (-ν * Q s - c * P s) s) :
    -(c * ∫ s in (0 : ℝ)..t, P s) =
      Y t - Y 0 + ν * ∫ s in (0 : ℝ)..t, Q s := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := t) (fun s _ => hd s)
    (((continuous_const.mul hq).sub (continuous_const.mul hp)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub ((continuous_const.mul hq).intervalIntegrable 0 t)
    ((continuous_const.mul hp).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  linarith

def frozenLayerValue (c u : ℝ) := u + (2-u^2/2)/c

theorem frozen_layer_derivative (U : ℝ → ℝ) {z p c : ℝ}
    (hp : HasDerivAt U p z) :
    HasDerivAt (fun x => frozenLayerValue c (U x))
      ((1-U z/c)*p) z := by
  unfold frozenLayerValue
  convert hp.add (((hasDerivAt_const z (2:ℝ)).sub ((hp.pow 2).div_const 2)).div_const c) using 1
  ring

/-- Every positive translation speed gives a strictly positive coefficient
    of the second velocity update somewhere inside a decreasing transition. -/
theorem frozen_second_layer_positive (U : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hcover : ∀ a : ℝ, 0 < a → a < 2 →
      ∃ z p : ℝ, U z = a ∧ HasDerivAt U p z ∧ p < 0) :
    ∃ z : ℝ, 0 < -deriv (fun x => (frozenLayerValue c (U x))^2/2) z := by
  let a : ℝ := min 1 (c/2)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hac : a ≤ c/2 := min_le_right _ _
  obtain ⟨z, p, hz, hU, hp⟩ := hcover a ha (by linarith)
  have hW : 0 < frozenLayerValue c (U z) := by
    rw [frozenLayerValue, hz]
    exact add_pos ha (div_pos (by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha1), ha1]) hc)
  have hcoef : 0 < 1-U z/c := by
    rw [hz]
    have hlt : a/c < 1 := (div_lt_iff₀ hc).mpr (by linarith)
    linarith
  have hder := (((frozen_layer_derivative (c := c) U hU).pow 2).div_const 2).deriv
  refine ⟨z, ?_⟩
  rw [hder]
  nlinarith only [mul_neg_of_pos_of_neg hW (mul_neg_of_pos_of_neg hcoef hp)]

/-- A nonzero positive rescaled limit excludes a uniform upper bound. -/
theorem no_upper_bound_of_layer_limit (a w : ℕ → ℝ) {k : ℝ}
    (hk : 0 < k) (ha : ∀ n, 0 ≤ a n)
    (hz : Filter.Tendsto a Filter.atTop (nhds 0))
    (hw : Filter.Tendsto (fun n => a n * w n) Filter.atTop (nhds k)) :
    ¬ ∃ M : ℝ, ∀ n, w n ≤ M := by
  rintro ⟨M, hM⟩
  have upper : Filter.Tendsto (fun n => a n * M) Filter.atTop (nhds (0*M)) :=
    hz.mul tendsto_const_nhds
  have h := le_of_tendsto_of_tendsto' hw upper
    (fun n => mul_le_mul_of_nonneg_left (hM n) (ha n))
  linarith

/-- The velocity increment equals the translation speed in a Galilean
    barrier, so its acceleration is the only extra Burgers source. -/
theorem burgers_accelerating_barrier {u ut ux uxx ν v f : ℝ}
    (h : ut+u*ux=ν*uxx) :
    (ut-v*ux+f)+(u+v)*ux-ν*uxx=f := by
  linear_combination h

/-- Exact time integral of a linearly growing source defect over the
    backward comparison cone of a spatial interval. -/
theorem cone_source_integral (t width M : ℝ) :
    (∫ s in (0 : ℝ)..t, s*(width+2*M*(t-s))) =
      width*t^2/2 + M*t^3/3 := by
  let P (s : ℝ) := (width+2*M*t)*s^2/2 - 2*M*s^3/3
  have hd (s : ℝ) : HasDerivAt P (s*(width+2*M*(t-s))) s := by
    have h2 := ((((hasDerivAt_id s).pow 2).const_mul (width+2*M*t)).div_const 2)
    have h3 := ((((hasDerivAt_id s).pow 3).const_mul (2*M)).div_const 3)
    convert h2.sub h3 using 1
    simp only [id_eq]
    ring
  have hc : Continuous (fun s : ℝ => s*(width+2*M*(t-s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)]
  dsimp [P]
  ring

/-- Differentiate the tilted first moment.  Here M and the two second
    moments in its derivative are unnormalised, with partition function Z. -/
theorem partition_curvature {Z M : ℝ → ℝ} {y ν curvature second : ℝ}
    (hν : 0 < ν) (hZpos : 0 < Z y)
    (hZ : HasDerivAt Z (M y / (2 * ν)) y)
    (hM : HasDerivAt M (curvature + second / (2 * ν)) y) :
    HasDerivAt (fun r => M r / Z r)
      (curvature / Z y + (second / Z y - (M y / Z y)^2) / (2 * ν)) y := by
  convert hM.div hZ hZpos.ne' using 1
  field_simp [hν.ne', hZpos.ne']
  ring

/-- If the smooth comparison gives mass at least one half to the common
    paths, its normalisation is at most twice the original one. -/
theorem shared_path_moment {mass Z refZ good tail refMoment ε B : ℝ}
    (hZ : 0 < Z) (href : 0 < refZ) (hhalf : refZ / 2 ≤ mass)
    (hcommon : mass ≤ Z) (hmoment : 0 ≤ refMoment)
    (hgood : good ≤ refMoment) (htail : tail ≤ B * ε * Z) :
    (good + tail) / Z ≤ 2 * (refMoment / refZ) + B * ε := by
  have hratio : refZ ≤ 2 * Z := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hratio (div_nonneg hmoment href.le)
  have hcancel : refMoment / refZ * refZ = refMoment :=
    div_mul_cancel₀ _ href.ne'
  apply (div_le_iff₀ hZ).2
  nlinarith only [hgood, htail, hscaled, hcancel]

/-- The downward Gaussian exponent dominates the Lipschitz tilt on
    each shell n ≥ 1 when 16 L t ≤ d. -/
theorem tilted_shell_exponent {d L t n : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (hn : 1 ≤ n) (hshort : 16 * L * t ≤ d) :
    4 * L * t * (n + 2) * d ≤ n^2 * d^2 := by
  have hn' : 0 ≤ n := by linarith
  have hs : 4 * L * t * (n + 2) ≤ (16 * L * t) * n := by
    have hp := mul_nonneg (mul_nonneg hL ht) (sub_nonneg.mpr hn)
    nlinarith [mul_nonneg hL ht]
  have hnd := mul_le_mul_of_nonneg_right hshort hn'
  have hq : n ≤ n^2 := by nlinarith [mul_nonneg hn' (sub_nonneg.mpr hn)]
  have hfinal := mul_le_mul_of_nonneg_right (hs.trans hnd) hd
  have hsq := mul_le_mul_of_nonneg_right hq (sq_nonneg d)
  nlinarith only [hfinal, hsq]

/-- Returning from X=x-b(y) applies the directional Hessian in (-b',1)
    and the acceleration -b'' times the first derivative. -/
theorem interface_shear_curvature (xx xy yy x slope bend : ℝ) :
    (yy - slope * xy) - bend * x - slope * (xy - slope * xx) =
      yy - 2 * slope * xy + slope^2 * xx - bend * x := by ring

/-- The constant downstream forcing paired against a transverse test
    function accumulates quadratically in the second scalar update. -/
theorem downstream_source_integral (t k : ℝ) :
    (∫ s in (0 : ℝ)..t, -s * k) = -(t^2 * k) / 2 := by
  let F (s : ℝ) := -(s^2 * k) / 2
  have hd (s : ℝ) : HasDerivAt F (-s * k) s := by
    convert (((((hasDerivAt_id s).pow 2).mul_const k).neg).div_const 2) using 1
    simp only [id_eq]
    ring
  have hc : Continuous (fun s : ℝ => -s * k) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)]
  simp [F]

/-- A bounded transverse primitive makes every limit of long-column
    derivative pairings vanish when the test gradients tend to zero. -/
theorem bounded_column_derivative {q ε : ℕ → ℝ} {c B : ℝ}
    (hq : Filter.Tendsto q Filter.atTop (nhds c))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hbound : ∀ n, |q n| ≤ ε n * B) : c = 0 := by
  have hz : Filter.Tendsto (fun n => ε n * B) Filter.atTop (nhds (0 * B)) :=
    hε.mul tendsto_const_nhds
  have h := le_of_tendsto_of_tendsto' hq.abs hz hbound
  simpa using h

/-- Upper derivative estimate on the active reaction branch. -/
theorem active_reaction_slope_upper {R gap K β d ux A : ℝ}
    (hR : 0 ≤ R) (hg : 0 < gap) (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (hcap : R ≤ K * gap) (hu : ux ≤ A) :
    R * (β * ux - d * R + R / gap) ≤ R * (β * A + K) := by
  apply mul_le_mul_of_nonneg_left _ hR
  linarith [mul_le_mul_of_nonneg_left hu hβ, mul_nonneg hd hR,
    (div_le_iff₀ hg).2 hcap]

/-- Weighted primitive energy after expanding the two divergence terms;
    B is the upstream primitive of the transverse derivative. -/
theorem coupled_primitive_energy {h hx hxx hy ht a ax ν α B By g : ℝ}
    (heq : ht = ν*hxx - a*hx + By + g) :
    2*h*ht + 2*ν*hx^2 + α*B^2 - ((ν*α^2+ax+α*a)*h^2+2*h*g) =
      α*(2*ν*h*hx-ν*α*h^2-a*h^2+B^2)
      + 2*ν*(hx^2+h*hxx) - 2*ν*α*h*hx - ax*h^2
      - 2*a*h*hx - 2*B*hy + 2*(hy*B+h*By) := by
  rw [heq]
  ring

/-- Joint longitudinal diffusion and transverse damping on a nonnegative
    Neumann frequency k, with A the squared shifted longitudinal frequency. -/
theorem coupled_mode_damping (r s k : ℝ) {A : ℝ} (hA : 0 < A) :
    2*r*s*k ≤ r^2*A + s^2*k^2/A := by
  calc
    2*r*s*k ≤ (r^2*A^2+s^2*k^2)/A := (le_div_iff₀ hA).2 (by
      nlinarith only [sq_nonneg (r*A-s*k)])
    _ = r^2*A + s^2*k^2/A := by field_simp; ring

/-- Perturbation energy in a longitudinally varying planar background.
    The compatibility v_x = p_y has been substituted in the flux. -/
theorem localized_perturbation_energy {p pt px py v vy S Sx f : ℝ}
    (h : pt + Sx*p + S*px + p*px + vy = f) :
    p*pt + Sx*p^2/2 + S*p*px + p^2*px - v*py + py*v + p*vy =
      p*f - Sx*p^2/2 := by
  linear_combination p*h

/-- Sign of the full boundary flux in the half-strip to the right of
    a moving longitudinal cut, including its transverse velocity term. -/
theorem right_front_flux {S p v M : ℝ} (h : S + 2*p/3 ≤ M) :
    (S-M)*p^2/2 + p^3/3 - v^2/2 ≤ 0 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg p), sq_nonneg v]

/-- Vanishing initial half-strip energy persists under the classical
    scalar energy inequality on a common time interval. -/
theorem right_energy_stays_zero (E e : ℝ → ℝ) {B t : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hE : ∀ x, HasDerivAt E (e x) x)
    (h0 : E 0 = 0) (hpos : 0 ≤ E t)
    (hbudget : ∀ x ∈ Set.Icc 0 t, e x ≤ B*E x) : E t = 0 := by
  have upper := energy_with_dissipation_gronwall E (fun _ => 0) e (fun _ => 0)
    ht hB hE (fun x => hasDerivAt_const x 0) rfl (fun _ _ => le_rfl)
    (fun x hx => by simpa using hbudget x hx)
  simpa [h0] using le_antisymm (show E t ≤ 0 by simpa [h0] using upper) hpos

/-- Entropy flux excess across the planar leading discontinuity, oriented
    from its left state 2 to its right state 0 at speed 1. -/
theorem planar_front_entropy_defect :
    ((0:ℝ)^3/3-2^3/3) - (0^2/2-2^2/2) = -(2:ℝ)/3 := by norm_num

/-- Testing the viscous residual against a primitive only requires the
    square-integrable first derivative after subtracting the planar tail. -/
theorem primitive_residual_absorption (p b e f : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    -2*ν*p*b-2*ν*e*f ≤ ν*p^2+ν*b^2+ν*e^2+ν*f^2 := by
  nlinarith only [mul_nonneg hν (sq_nonneg (p+b)),
    mul_nonneg hν (sq_nonneg (e+f))]

/-- Quadratic flux of a smoothly blended planar profile.  Its derivative
    can be bounded using a small uniform mismatch and bounded variation. -/
theorem blended_planar_flux (θ z q : ℝ) :
    (θ*z+(1-θ)*q)^2/2 =
      θ*(z^2/2)+(1-θ)*(q^2/2)-θ*(1-θ)*(z-q)^2/2 := by ring

/-- At a slope barrier the singular derivative of the increasing switch
    is favourable; the remaining linear drift is absorbed by the square. -/
theorem ignition_slope_contact {p drift curvature switchTerm rest clock : ℝ}
    (hc : curvature ≤ 1/2) (hs : switchTerm ≤ 0)
    (ht : drift^2/2 + rest ≤ clock) :
    (curvature-1)*p^2 + drift*p + switchTerm + rest - clock ≤ 0 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg p),
    sq_nonneg (p-drift), hs, ht]

/-- A profile decreasing at rate m/h loses at most h times its level
    discrepancy divided by m in the position of a crossing. -/
theorem ignition_band_width {m h a b va vb err : ℝ}
    (hm : 0 < m) (hh : 0 < h)
    (hs : m/h*(b-a) ≤ va-vb) (he : va-vb ≤ err) :
    b-a ≤ h*err/m := by
  have hs' : (m*(b-a))/h ≤ err := by
    calc
      _ = m/h*(b-a) := by ring
      _ ≤ err := hs.trans he
  apply (le_div_iff₀ hm).2
  nlinarith only [(div_le_iff₀ hh).1 hs']

/-- Change of variable from a nonnegative intensity w to its decreasing
    primitive I.  G' can be taken to be the absolute reaction curvature. -/
theorem cumulative_intensity_integral (I w G g : ℝ → ℝ) (a b : ℝ)
    (hI : ∀ x, HasDerivAt I (-w x) x)
    (hG : ∀ s, HasDerivAt G (g s) s)
    (hc : Continuous (fun x => w x*g (I x))) :
    (∫ x in a..b, w x*g (I x)) = G (I a)-G (I b) := by
  have hd (x : ℝ) : HasDerivAt (fun z => -G (I z)) (w x*g (I x)) x := by
    convert ((hG (I x)).comp x (hI x)).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable a b)]
  ring

/-- Balancing the spatial doubling error with the viscous test error. -/
theorem doubled_viscosity_scale {ν : ℝ} (hν : 0 < ν) :
    Real.sqrt ν + ν/Real.sqrt ν = 2*Real.sqrt ν := by
  have h := Real.sqrt_pos.2 hν
  have hs := Real.sq_sqrt hν.le
  have he : ν/Real.sqrt ν = Real.sqrt ν := (div_eq_iff h.ne').2 (by nlinarith)
  rw [he]
  ring

/-- Endpoint and weight derivatives in the doubled-space viscous test. -/
theorem weighted_diagonal_test (α ρ ρx ρxx weight : ℝ) :
    (α^2*weight*ρ + 2*α*weight*ρx + weight*ρxx) =
    α^2*(weight*ρ)-2*α*(-weight*ρx)+weight*ρxx := by ring

/-- Diameter squared of either half of a parabolic kernel sublevel set. -/
theorem parabola_sublevel_diameter {a b center radius : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hlo : -radius ≤ center + a^2) (hhi : center + b^2 ≤ radius) :
    (b-a)^2 ≤ 2*radius := by
  nlinarith only [hlo, hhi, mul_nonneg ha (sub_nonneg.mpr hab)]

/-- A viscosity-dependent stability factor preserves an exponential error
    on a time interval whose endpoint can be chosen independently of ν. -/
theorem exponential_error_on_common_time {ν cost t margin : ℝ}
    (hν : 0 < ν) (ht : 2*cost*t ≤ margin) :
    Real.exp (cost*t/ν)*Real.exp (-margin/ν) ≤ Real.exp (-(margin/2)/ν) := by
  rw [← Real.exp_add, ← add_div]
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (by linarith) hν.le

/-- Difference of transverse derivatives of the two quadratic fluxes
    after subtracting the smooth perturbation equation. -/
theorem coupled_transverse_flux_error (z s p e py ey : ℝ) :
    (z+p+e)*(py+ey)-(s+p)*py =
      (z+p+e)*ey+e*py+(z-s)*py := by ring

/-- Right minus left relative entropy flux on a moving line. The two
    reference states satisfy the transverse jump condition at slope a. -/
theorem two_state_relative_boundary_flux (m d vbar u v a b speed ν ux : ℝ) :
    let flux := fun (U V : ℝ) =>
      U*(u-U)^2/2+(u-U)^3/3-(v-V)^2/2-b*(u-U)*(v-V)-
        speed*(u-U)^2/2-ν*(u-U)*ux
    flux (m-d/2) (vbar+a*d/2) - flux (m+d/2) (vbar-a*d/2) =
      d*((u-m)^2/2-d^2/24-(speed-b^2-m)*(u-m)-
        (b-a)*(v-vbar+b*(u-m))-ν*ux) := by
  dsimp
  ring

/-- Moving the longitudinal weight combines transverse transport and the
    time derivative of the weight into a square and the effective speed. -/
theorem moving_weight_entropy_flux (u v b speed : ℝ) :
    u^3/3-v^2/2-b*u*v-speed*u^2/2 =
      u^3/3-(speed-b^2)*u^2/2-(v+b*u)^2/2 := by ring

/-- The product rule for the curvature term on a graph.  The last
    hypothesis is the transverse compatibility equation for the errors. -/
theorem curvature_divergence_cancellation (f fp w z b byy wy zx : ℝ)
    (hc : zx = wy) :
    byy*f*w+b*(-b*fp)*w+b*f*wy-(b*fp*z+b*f*zx) =
      f*w*byy-b*fp*(z+b*w) := by rw [hc]; ring

/-- Young's inequality in the weighted transverse flux, with an explicit
    quarter of the square reserved for absorption. -/
theorem curved_flux_absorption {a : ℝ} (ha : 0 < a) (b k W : ℝ) :
    b*k*W ≤ a*W^2/4+(b*k)^2/a := by
  apply (mul_le_mul_iff_of_pos_right ha).mp
  rw [add_mul, div_mul_cancel₀ _ ha.ne']
  nlinarith only [sq_nonneg (a*W/2-b*k)]

/-- Coercivity left over after applying the localized shock Poincaré
    inequality. D is viscosity times the longitudinal error dissipation. -/
theorem localized_shock_budget (d J U D E : ℝ)
    (hJ : d*J ≤ 5/4*U+5/4*D+E) (hU : 0 ≤ U) (hD : 0 ≤ D) :
    -D-7/4*U+9/16*(d*J) ≤ -D/4-U+9/16*E := by linarith

/-- Longitudinal derivative of the cross flux of two incoming layers. -/
theorem incoming_cross_flux_derivative {Z₁ Z₂ : ℝ → ℝ}
    {x h₁ h₂ : ℝ} (g₁ : HasDerivAt Z₁ h₁ x) (g₂ : HasDerivAt Z₂ h₂ x)
    (d₁ d₂ : ℝ) :
    HasDerivAt (fun s => -(d₁*d₂)*((1-Z₁ s)*Z₂ s))
      (d₁*d₂*(h₁*Z₂ x-(1-Z₁ x)*h₂)) x := by
  convert ((((hasDerivAt_const x (1:ℝ)).sub g₁).mul g₂).const_mul (-(d₁*d₂))) using 1
  ring

/-- Flux across the two longitudinal endpoints of a superlevel component. -/
theorem superlevel_endpoint_flux (v g : ℝ → ℝ) (a b : ℝ)
    (hv : ∀ x, HasDerivAt v (g x) x)
    (hc : Continuous (fun x => v x * g x)) :
    (∫ x in a..b, v x * g x) = (v b+v a)/2*(v b-v a) := by
  have hd (x : ℝ) : HasDerivAt (fun s => (v s * v s) / 2) (v x * g x) x := by
    convert ((hv x).mul (hv x)).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable a b)]
  ring

/-- A drift weighted by the compressive slopes cancels both singular
    transverse terms, including where the two layers overlap. -/
theorem overlapping_layer_drift (p q b₁ b₂ a k₁ k₂ C₁ C₂ ux vy : ℝ)
    (ha : a*(p+q) = b₁^2*p+b₂^2*q) :
    -(vy-k₁*C₁-k₂*C₂-b₁^2*p-b₂^2*q)+a*(ux-p-q) =
      -vy+k₁*C₁+k₂*C₂+a*ux := by linear_combination -ha

/-- Exponential substitution for the scalar upper barrier. -/
theorem superlevel_barrier_transform (K : ℝ → ℝ) (x β H C : ℝ)
    (hK : HasDerivAt K (H+C*Real.exp (β*K x)) x) :
    HasDerivAt (fun t => Real.exp (-β*K t))
      (-β*H*Real.exp (-β*K x)-β*C) x := by
  have hp : Real.exp (β*K x)*Real.exp (-β*K x) = 1 := by
    rw [← Real.exp_add]
    have hzero : β*K x + -β*K x = 0 := by ring
    rw [hzero, Real.exp_zero]
  convert ((hK.const_mul (-β)).exp) using 1
  linear_combination β*C*hp

/-- Maximizing the reaction rate after bounding cumulative depletion
    removes the dependence on the pointwise Arrhenius factor. -/
theorem reaction_depletion_envelope (z : ℝ) {a : ℝ} (ha : 0 < a) :
    z * Real.exp (-(a*z)) ≤ Real.exp (-1) / a := by
  have ht : a*z ≤ Real.exp (a*z-1) := by
    linarith only [Real.add_one_le_exp (a*z-1)]
  apply (le_div_iff₀ ha).2
  calc
    z * Real.exp (-(a*z)) * a = (a*z)*Real.exp (-(a*z)) := by ring
    _ ≤ Real.exp (a*z-1)*Real.exp (-(a*z)) :=
      mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    _ = Real.exp (-1) := by
      rw [← Real.exp_add, show a*z-1 + -(a*z) = -1 by ring]

/-- The two face fluxes give exactly a drift times the difference of the
    means, plus the variance and progress differences. -/
theorem strip_face_flux (l r Vl Vr pl pr : ℝ) :
    (l^2+Vl+pl-(r^2+Vr+pr))/2 =
      (l+r)/2*(l-r)+(Vl-Vr+pl-pr)/2 := by ring

theorem strip_source_interval {Vl Vr pl pr bound : ℝ}
    (hl : 0 ≤ Vl) (hr : 0 ≤ Vr) (hlb : Vl ≤ bound) (hrb : Vr ≤ bound)
    (hprog : pr ≤ pl) (hspan : pl-pr ≤ 1) :
    -bound ≤ Vl-Vr+pl-pr ∧ Vl-Vr+pl-pr ≤ bound+1 := by
  constructor <;> linarith

/-- Evolution of the total flux in the frame of speed c. -/
theorem comoving_mean_flux_evolution (m c ν mx mxx mxxx wx wxx wt : ℝ) :
    let mt := -m*mx-wx+ν*mxx
    let mxt := -mx^2-m*mxx-wxx+ν*mxxx
    let fx := (m-c)*mx+wx-ν*mxx
    let fxx := mx^2+(m-c)*mxx+wxx-ν*mxxx
    (m-c)*mt+wt-ν*mxt+m*fx-ν*fxx = wt+c*wx := by
  dsimp
  ring

/-- On the whole line a bounded differentiable velocity cannot exceed a
    positive level at which its Riccati inequality forces forward growth. -/
theorem bounded_riccati_upper (n g : ℝ → ℝ) {r ν B : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hb : ∀ x, n x ≤ B)
    (hd : ∀ x, HasDerivAt n (g x) x)
    (hg : ∀ x, n x ^ 2-r^2 ≤ 2*ν*g x) (x₀ : ℝ) : n x₀ ≤ r := by
  let k := r/ν
  have hk : 0 < k := div_pos hr hν
  have hs (x : ℝ) : k*(n x-r) ≤ g x := by
    apply (mul_le_mul_iff_of_pos_right hν).mp
    have he : k*(n x-r)*ν = r*(n x-r) := by dsimp [k]; field_simp
    rw [he]
    nlinarith only [hg x, sq_nonneg (n x-r)]
  let f := fun x => (n x-r)*Real.exp (-k*(x-x₀))
  have hf (x : ℝ) : HasDerivAt f
      ((g x-k*(n x-r))*Real.exp (-k*(x-x₀))) x := by
    have hlin : HasDerivAt (fun y : ℝ => -k*(y-x₀)) (-k) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul (-k))
    convert ((hd x).sub_const r).mul hlin.exp using 1
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hf x).differentiableAt) (fun x => by
      rw [(hf x).deriv]
      exact mul_nonneg (sub_nonneg.mpr (hs x)) (Real.exp_pos _).le)
  by_contra! hbad
  let p := n x₀-r
  have hp : 0 < p := sub_pos.mpr hbad
  let t := (|B-r|+1)/p
  have ht : 0 ≤ t := div_nonneg (by positivity) hp.le
  have hx : x₀ ≤ x₀+t/k := le_add_of_nonneg_right (div_nonneg ht hk.le)
  have hexp : -k*(x₀+t/k-x₀) = -t := by field_simp; ring
  have hcomp := hm hx
  change (n x₀-r)*Real.exp (-k*(x₀-x₀)) ≤
    (n (x₀+t/k)-r)*Real.exp (-k*(x₀+t/k-x₀)) at hcomp
  rw [hexp, sub_self, mul_zero, Real.exp_zero, mul_one, Real.exp_neg,
    ← div_eq_mul_inv] at hcomp
  have hbound : p*Real.exp t ≤ B-r :=
    ((le_div_iff₀ (Real.exp_pos t)).mp hcomp).trans (sub_le_sub_right (hb _) r)
  have htval : t*p = |B-r|+1 := div_mul_cancel₀ _ hp.ne'
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hp.le,
    hbound, htval, le_abs_self (B-r), hp]

/-- Averaging two Hamilton--Jacobi solutions translated at opposite
    velocities costs at most half the square of that velocity. -/
theorem translated_pair_cost (left right speed : ℝ) :
    -speed^2/2 ≤ (left^2+right^2)/4 - ((left+right)/2)^2/2
      + speed*(right-left)/2 := by
  nlinarith only [sq_nonneg (right-left+2*speed)]

/-- A decreasing progress profile only uses the mass on its right half
    interval in the upper bound for its negative second difference. -/
theorem progress_second_difference {left mid right mass : ℝ}
    (hm : mid ≤ left) (hd : mid-right ≤ mass) :
    (2*mid-left-right)/2 ≤ mass/2 := by linarith

/-- Convergence of the one-sided interval means turns estimates between
    successive scales into a pointwise estimate with no derivative of m. -/
theorem nested_mean_limit {a cost : ℕ → ℝ} {m budget : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds m))
    (hstep : ∀ n, a (n+1)-a n ≤ cost n)
    (hbudget : ∀ n, ∑ i ∈ Finset.range n, cost i ≤ budget) :
    m-a 0 ≤ budget := by
  have hfin (n : ℕ) : a n-a 0 ≤ ∑ i ∈ Finset.range n, cost i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hstep n]
  have hall : ∀ n, a n ≤ budget+a 0 := fun n => by
    linarith only [(hfin n).trans (hbudget n)]
  have hl := le_of_tendsto ha (Filter.Eventually.of_forall hall)
  linarith only [hl]

/-- For the project's exponential coefficient, a strip mass of one
    eighth gives a coefficient strictly smaller than the lower bound
    7/12 for log 2. -/
theorem eighth_mass_coefficient {β : ℝ} (hsq : β^2=125/27) :
    β/4 < 7/12 := by
  by_contra! h
  nlinarith only [hsq, h, mul_nonneg (show 0 ≤ β-7/3 by linarith) (show 0 ≤ β+7/3 by linarith)]

/-- In the downstream coordinate, this change of progress cancels the
    exponential factor depending on progress in the reaction law. -/
theorem transformed_progress_derivative {l : ℝ → ℝ} {a k s : ℝ} (ha : a ≠ 0)
    (hl : HasDerivAt l (k*(1-l s)*Real.exp (a*l s)) s) :
    HasDerivAt (fun t => (1-Real.exp (-a*l t))/a) (k*(1-l s)) s := by
  have h := (((hl.const_mul (-a)).exp.const_sub 1).div_const a)
  convert h using 1
  rw [neg_mul, Real.exp_neg]
  field_simp
  ring

/-- At a positive progress deficit the actual intensity can only increase
    that deficit through the missing part of the reference intensity. -/
theorem progress_deficit_drift {ref actual lr la : ℝ} (ha : 0 ≤ actual)
    (horder : la ≤ lr) (hcap : lr ≤ 1) :
    ref*(1-lr)-actual*(1-la) ≤ max (ref-actual) 0*(1-lr) := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr horder)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left (ref-actual) 0) (sub_nonneg.mpr hcap)
  nlinarith only [h₁, h₂]

/-- A differentiable deficit obeys a nonnegative accumulated error bound
    even when its derivative estimate holds only on its nonnegative set. -/
theorem deficit_below_budget {f df B dB : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (df t) t) (hB : ∀ t, HasDerivAt B (dB t) t)
    (hstart : f a ≤ B a) (hpos : ∀ t ∈ Set.Icc a b, 0 ≤ B t)
    (hbound : ∀ t ∈ Set.Ico a b, 0 ≤ f t → df t ≤ dB t) :
    f b ≤ B b := by
  by_contra! hbad
  let ε := (f b-B b)/(2*(b-a+1))
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by linarith)
  let g := fun t => B t+ε*(t-a+1)
  have hg (t : ℝ) : HasDerivAt g (dB t+ε) t := by
    simpa [g] using (hB t).add (((((hasDerivAt_id t).sub_const a).add_const 1)).const_mul ε)
  have hi : f a ≤ g a := by dsimp [g]; linarith
  have hc : ∀ t ∈ Set.Ico a b, f t=g t → df t < dB t+ε := by
    intro t ht htouch
    have hp := hpos t ⟨ht.1, ht.2.le⟩
    have hnon : 0 ≤ f t := by
      rw [htouch]
      exact add_nonneg hp (mul_nonneg he.le (by linarith [ht.1]))
    linarith only [hbound t ht hnon, he]
  have hh := image_le_of_deriv_right_lt_deriv_boundary
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) hi hg hc (Set.right_mem_Icc.mpr hab)
  have hmul : ε*(2*(b-a+1)) = f b-B b := div_mul_cancel₀ _ (by linarith : 2*(b-a+1) ≠ 0)
  dsimp [g] at hh
  nlinarith only [hh, hmul, hbad]

/-- A clipped transformed deficit still controls the physical deficit
    because the latter takes values in the unit interval. -/
theorem clipped_progress_deficit {s d w c : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hc : 0 ≤ c) (hw : c*s ≤ w) :
    c*(d*s) ≤ min w (c*d) := by
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs hd₁) hc).trans hw
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd hs₁) hc

/-- A test supported away from a strip bounds its mass using only a
    lower estimate for the tested mass and the unit total mass. -/
theorem strip_mass_of_complement {strip obs ref tail width density err : ℝ}
    (hbudget : strip+obs ≤ 1) (href : 1-tail-width*density ≤ ref)
    (hobs : ref-err ≤ obs) : strip ≤ tail+width*density+err := by linarith

/-- The unit range and the two reference end states determine the
    additive constant left by the longitudinal momentum equation. -/
theorem progress_constant_from_end_states {p : ℝ → ℝ} {c : ℝ}
    (hrange : ∀ x, 0 ≤ p x+c ∧ p x+c ≤ 1)
    (hu : Filter.Tendsto p Filter.atTop (nhds 0))
    (hd : Filter.Tendsto p Filter.atBot (nhds 1)) : c=0 := by
  have hl : -c ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hu
    (fun x => by linarith only [(hrange x).1])
  have hh : 1 ≤ 1-c := le_of_tendsto_of_tendsto' hd tendsto_const_nhds
    (fun x => by linarith only [(hrange x).2])
  linarith

/-- Only the coarse scales can see temporal excess over the prescribed mass. -/
theorem time_excess_at_scale {mass strip cap δ : ℝ}
    (hs : mass ≤ strip) (hc : mass ≤ cap) :
    mass ≤ min δ cap + (if δ < cap then max (strip-δ) 0 else 0) := by
  by_cases h : δ < cap
  · rw [if_pos h, min_eq_left h.le]
    linarith only [hs, le_max_left (strip-δ) 0]
  · simpa [h, min_eq_right (le_of_not_gt h)] using hc

/-- Sum of the inverse lengths of the first N half-intervals.
    The last inverse length controls the entire error. -/
theorem coarse_inverse_length_sum (h : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (2:ℝ)^(j+1)/h) =
      (2*((2:ℝ)^n-1))/h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- A continuous running bound cannot reach H, even when the scalar
    inequality admits values on a separate, large branch. -/
theorem first_crossing_exponential_budget {M : ℝ → ℝ} {T C γ A β H : ℝ}
    (hc : ContinuousOn M (Set.Icc 0 T))
    (hstart : M 0 < H)
    (hbudget : ∀ s ∈ Set.Icc 0 T, M s ≤ C+γ*M s+A*Real.exp (β*M s))
    (hgap : C+γ*H+A*Real.exp (β*H) < H) :
    ∀ t ∈ Set.Icc 0 T, M t < H := by
  intro t hT
  by_contra! hbig
  have hsub : Set.Icc (0:ℝ) t ⊆ Set.Icc 0 T :=
    fun s hs => ⟨hs.1, hs.2.trans hT.2⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hT.1 (hc.mono hsub)
    (show H ∈ Set.Icc (M 0) (M t) from ⟨hstart.le,hbig⟩)
  have hb := hbudget s (hsub hs)
  rw [he] at hb
  exact (not_lt_of_ge hb) hgap

/-- Explicit allowed time integral of the excess at a fixed trial level. -/
theorem temporal_excess_gap {C γ L δ β H E : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : E < 2*δ*((1-γ)*H-C)*Real.exp (-(β*H))/L) :
    C+γ*H+L*E/(2*δ)*Real.exp (β*H) < H := by
  rw [Real.exp_neg] at hE
  have he := (lt_div_iff₀ hL).mp hE
  have hmult := mul_lt_mul_of_pos_right he (Real.exp_pos (β*H))
  field_simp at hmult
  have hfrac : L*E*Real.exp (β*H)/(2*δ) < H-(C+γ*H) := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*δ)).mpr
    nlinarith only [hmult]
  rw [div_mul_eq_mul_div]
  linarith only [hfrac]

/-- At contact with a stationary slope barrier, either the source
    vanishes, the squared slope pays its cost, or the barrier derivative
    dominates the positive source term. -/
theorem stationary_slope_contact {z diffusion F slope drift switchTerm : ℝ}
    (hd : diffusion ≤ 1/2) (hF : 0 ≤ F) (hj : switchTerm ≤ 0)
    (hregion : F=0 ∨ (0 ≤ slope ∧ F*drift ≤ z^2/2) ∨ drift ≤ slope) :
    (diffusion-1)*z^2+F*(drift-slope)+switchTerm ≤ 0 := by
  have hquad := mul_le_mul_of_nonneg_right hd (sq_nonneg z)
  rcases hregion with hz | ⟨hs, hp⟩ | hs
  · rw [hz, zero_mul]
    nlinarith only [hquad, sq_nonneg z, hj]
  · nlinarith only [hquad, mul_nonneg hF hs, hp, hj]
  · nlinarith only [hquad, mul_nonpos_of_nonneg_of_nonpos hF (sub_nonpos.mpr hs),
      sq_nonneg z, hj]

/-- In a cubic cutoff, a gap of at least one to the exterior barrier
    height forces a large derivative as the cutoff amplitude grows. -/
theorem cubic_cutoff_slope {amp dist target : ℝ} (ha : 0 ≤ amp)
    (hgap : 1 ≤ amp*dist^3) (hscale : target^3 ≤ 27*amp) :
    target ≤ 3*amp*dist^2 := by
  have hsq : 1 ≤ (amp*dist^3)^2 := by
    nlinarith only [hgap, sq_nonneg (amp*dist^3-1)]
  have hpow : target^3 ≤ (3*amp*dist^2)^3 := calc
    target^3 ≤ 27*amp := hscale
    _ ≤ 27*amp*(amp*dist^3)^2 := by
      simpa using mul_le_mul_of_nonneg_left hsq (show 0 ≤ 27*amp by positivity)
    _ = (3*amp*dist^2)^3 := by ring
  by_contra! hsmall
  exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hsmall (by positivity) (by decide : (3:ℕ) ≠ 0))

/-- Local cubic energy balance. Spatial chain rules are expanded using
    u_y = v_x, Q_x = v_y and lambda_x = -R; neither slope has a sign
    restriction. The last two hypotheses are the two time evolutions. -/
theorem cubic_transverse_balance
    (u v Q l R L ν ux vx vy Qy ly uxx vxx ut vt : ℝ)
    (hu : ut = ν*uxx-u*ux-vy+R/2)
    (hv : vt = ν*vxx-u*vx-Qy-ly/2) :
    (u^2/2+L*u)*ut + v*vt +
      ((u^3/2+L*u^2)*ux - L*v*vx - Q*vy - (vy*l-Q*R)/2) +
      ((u+L)*vx*v+(u^2/2+L*u)*vy+vy*Q+v*Qy+(vy*l+v*ly)/2) =
      ν*((u+L)*ux^2+(u^2/2+L*u)*uxx+vx^2+v*vxx) -
      ν*((u+L)*ux^2+vx^2)+(u^2/2+L*u+Q)*R/2 := by
  rw [hu, hv]
  ring

/-- The progress and rate terms in the weighted cubic energy use only
    the square of Q with the derivative of the weight. -/
theorem transverse_source_absorption (w d R l Q : ℝ) (hd : 0 < d) :
    (w*R-d*l)*Q/2 ≤ d*Q^2/4 + (w*R)^2/(2*d) + d*l^2/2 := by
  calc
    _ = (2*d*(w*R-d*l)*Q)/(4*d) := by field_simp; ring
    _ ≤ (d^2*Q^2 + 2*(w*R)^2 + 2*d^2*l^2)/(4*d) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [sq_nonneg (d*Q-(w*R-d*l)), sq_nonneg (w*R+d*l)]
    _ = _ := by field_simp; ring

/-- On a segment the positive variation and the endpoint drop determine
    the total variation, even for profiles with very steep slopes. -/
theorem row_variation_from_increases (u du : ℝ → ℝ) (x b : ℝ)
    (hd : ∀ s, HasDerivAt u (du s) s) (hc : Continuous du) :
    (∫ s in x..b, |du s|) = 2 * (∫ s in x..b, max (du s) 0) + u x - u b := by
  have hp (s : ℝ) : |du s| = 2 * max (du s) 0 - du s := by
    rcases le_total 0 (du s) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp_rw [hp]
  rw [intervalIntegral.integral_sub
    ((continuous_const.mul (hc.max continuous_const)).intervalIntegrable x b)
    (hc.intervalIntegrable x b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable x b)]
  ring

/-- In the centered simple wave the integral of the longitudinal slope
    across the fan is the same on every positive-height slice. -/
theorem fan_row_increase (leftAngle rightAngle : ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ s in (leftAngle*η)..(rightAngle*η), -2*s/η^2) =
      leftAngle^2 - rightAngle^2 := by
  have hd (s : ℝ) : HasDerivAt (fun z : ℝ => -(z^2)/η^2) (-2*s/η^2) s := by
    convert (((hasDerivAt_id s).pow 2).neg.div_const (η^2)) using 1
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((continuous_const.mul continuous_id).div_const (η^2)).intervalIntegrable _ _)]
  field_simp [ne_of_gt hη]
  ring

/-- The two product derivatives in the spatial determinant identity.
    Both traces of the potential agree at the point and Q_x = v_y. -/
theorem transverse_square_divergence (phiY phiX vY qX : ℝ → ℝ)
    {x y u v d : ℝ} (hy : HasDerivAt phiY v y) (hx : HasDerivAt phiX u x)
    (hv : HasDerivAt vY d y) (hq : HasDerivAt qX d x)
    (hphi : phiY y = phiX x) (hval : vY y = v) :
    deriv (fun s => phiY s * vY s) y - deriv (fun s => phiX s * qX s) x =
      v^2 - u * qX x := by
  rw [(hy.mul hv).deriv, (hx.mul hq).deriv, hphi, hval]
  ring

/-- Increment of the momentum potential paired with the quadratic
    entropy flux. Both longitudinal viscous fluxes are retained. -/
theorem longitudinal_entropy_increment
    (u₀ u₁ v₀ v₁ k l ν z₀ z₁ : ℝ) :
    (u₁-u₀)*((u₁^3-u₀^3)/3-(v₁^2-v₀^2)/2-ν*(u₁*z₁-u₀*z₀)) +
      (v₁-v₀)*(u₁*v₁-u₀*v₀) -
      ((u₁^2-u₀^2)/2+k+l/2-ν*(z₁-z₀))*((u₁^2-u₀^2)/2) =
    (u₁-u₀)^4/12 + (u₁+u₀)/2*((v₁-v₀)^2-(u₁-u₀)*k) -
      l*(u₁^2-u₀^2)/4 - ν*(u₁-u₀)^2*(z₁+z₀)/2 := by ring

/-- Positivity of the weighted transverse square after choosing
    a local slope. -/
theorem tilted_increment_bound (d e k b a L : ℝ) (hw : 1 ≤ a+L) :
    d^4/12 + (e-b*d)^2 ≤
    d^4/12 + (a+L)*(e^2-d*k) + (a+L)*d*(k-2*b*e+b^2*d) := by
  calc
    _ ≤ d^4/12 + (a+L)*(e-b*d)^2 := by
      exact add_le_add_left (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hw (sq_nonneg (e-b*d))) _
    _ = _ := by ring

/-- A two-layer superposition contributes only its mixed increment
    to the transverse determinant. -/
theorem two_layer_increment_determinant (d₁ d₂ b₁ b₂ : ℝ) :
    (d₁+d₂)*(b₁^2*d₁+b₂^2*d₂) - (b₁*d₁+b₂*d₂)^2 =
      (b₁-b₂)^2*d₁*d₂ := by ring

/-- One-dimensional squared increment estimate used before integrating
    in x to absorb the viscous flux, uniformly in the translation size. -/
theorem squared_increment_from_derivative (u du : ℝ → ℝ) (x : ℝ) {h : ℝ}
    (hh : 0 < h) (hd : ∀ s, HasDerivAt u (du s) s) (hc : Continuous du) :
    (u (x+h)-u x)^2 ≤ h * (∫ s in x..(x+h), (du s)^2) := by
  have lower (c : ℝ) :
      2*c*(u (x+h)-u x)-h*c^2 ≤ ∫ s in x..(x+h), (du s)^2 := by
    have h₁ : Continuous (fun s => 2*c*du s) := continuous_const.mul hc
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (show x ≤ x+h by linarith)
      ((h₁.sub continuous_const).intervalIntegrable x (x+h))
      ((hc.pow 2).intervalIntegrable x (x+h))
      (fun s _ => show 2*c*du s-c^2 ≤ (du s)^2 by nlinarith only [sq_nonneg (du s-c)])
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd s) (hc.intervalIntegrable _ _)] at hm
    simpa only [smul_eq_mul, add_sub_cancel_left] using hm
  let d := u (x+h)-u x
  calc
    d^2 = h*(2*(d/h)*d-h*(d/h)^2) := by field_simp [ne_of_gt hh]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower (d/h)) hh.le

/-- Curvature replaces a lower bound on the crossing angle when the
    squared slope difference weights a pair of layer increments. -/
theorem weighted_profile_overlap (g dg ddg F f : ℝ → ℝ) (a b : ℝ)
    (hg : ∀ s, HasDerivAt g (dg s) s) (hdg : ∀ s, HasDerivAt dg (ddg s) s)
    (hF : ∀ s, HasDerivAt F (f s) s)
    (hc : Continuous (fun s => ddg s * F (g s)))
    (hs : Continuous (fun s => (dg s)^2 * f (g s))) :
    (∫ s in a..b, (dg s)^2 * f (g s)) =
      dg b * F (g b) - dg a * F (g a) - ∫ s in a..b, ddg s * F (g s) := by
  have hd (s : ℝ) : HasDerivAt (fun z => dg z * F (g z))
      (ddg s * F (g s) + (dg s)^2 * f (g s)) s := by
    convert (hdg s).mul ((hF (g s)).comp s (hg s)) using 1
    simp only [Function.comp_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun s _ => hd s) ((hc.add hs).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable a b)
    (hs.intervalIntegrable a b)] at hi
  linarith

/-- It suffices to classify subsequences at dyadic radii if each local
    error at an intermediate radius is bounded by eight times the error
    at its enclosing dyadic radius. For homogeneous profiles the factor
    eight is the volume change on a three-dimensional spacetime ball. -/
theorem all_scales_of_dyadic_errors {Profile : Type*} (allowed : Set Profile)
    (err : ℝ → Profile → ℕ → ℝ) (hpos : ∀ r G R, 0 ≤ err r G R)
    (hball : ∀ k : ℕ, ∀ r : ℝ, (1/2 : ℝ)^(k+1) < r → r ≤ (1/2 : ℝ)^k →
      ∀ G ∈ allowed, ∀ R, err r G R ≤ 8 * err ((1/2 : ℝ)^k) G R)
    (hdy : ∀ k : ℕ → ℕ, StrictMono k → ∃ G ∈ allowed, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ R, Filter.Tendsto (fun n => err ((1/2 : ℝ)^(k (j n))) G R) Filter.atTop (nhds 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hz : Filter.Tendsto r Filter.atTop (nhds 0)) :
    ∃ G ∈ allowed, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ R, Filter.Tendsto (fun n => err (r (j n)) G R) Filter.atTop (nhds 0) := by
  have bracket (n : ℕ) := exists_nat_pow_near_of_lt_one
    (lt_min (hr n) (show (0:ℝ) < 1 by norm_num)) (min_le_right (r n) 1)
    (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)
  choose k hlo hhi using bracket
  have hk : Filter.Tendsto k Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [hz.eventually_lt_const (show (0:ℝ) < (1/2:ℝ)^m by positivity)] with n hn
    by_contra! h
    have hp := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) ≤ 1 by norm_num) (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge hp) ((hlo n).trans_le (min_le_left _ _) |>.trans hn)
  obtain ⟨i, hi, hki⟩ := Filter.strictMono_subseq_of_tendsto_atTop hk
  obtain ⟨G, hG, j, hj, hlim⟩ := hdy (k ∘ i) hki
  refine ⟨G, hG, i ∘ j, hi.comp hj, fun R => ?_⟩
  have hlim' := (hlim R).const_mul (8:ℝ)
  rw [mul_zero] at hlim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Filter.Eventually.of_forall (fun _ => hpos _ _ _))
  have hsmall := (hz.comp (hi.comp hj).tendsto_atTop).eventually_lt_const
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hsmall] with n hn
  have heq : min (r ((i ∘ j) n)) 1 = r ((i ∘ j) n) := min_eq_left (le_of_lt hn)
  exact hball _ _ (by simpa only [heq] using hlo ((i ∘ j) n))
    (by simpa only [heq] using hhi ((i ∘ j) n)) G hG R

/-- At a nonnegative value exceeding the Riccati threshold the profile
    would grow at least linearly on the entire right half-line. -/
private theorem riccati_at_nonnegative_value (f df : ℝ → ℝ) {ν A M z : ℝ}
    (hν : 0 < ν) (hf : ∀ s, HasDerivAt f (df s) s)
    (hM : ∀ s, f s ≤ M) (hr : ∀ s, (f s)^2/2-A ≤ ν*df s)
    (hz : 0 ≤ f z) : (f z)^2 ≤ 2*A := by
  by_contra! hbad
  let m := ((f z)^2/2-A)/(2*ν)
  have hm : 0 < m := div_pos (by linarith) (by positivity)
  have hmν : m*(2*ν) = (f z)^2/2-A := div_mul_cancel₀ _ (by positivity)
  let b := z+(M-f z+1)/m
  have hzb : z ≤ b := by
    dsimp [b]
    exact le_add_of_nonneg_right (div_nonneg (by linarith [hM z]) hm.le)
  let g := fun s : ℝ => -f z-m*(s-z)
  have hg (s : ℝ) : HasDerivAt g (-m) s := by
    simpa [g] using ((((hasDerivAt_id s).sub_const z).const_mul m).const_sub (-f z))
  have hc : ∀ s ∈ Set.Ico z b, -f s = g s → -df s < -m := by
    intro s hs he
    dsimp [g] at he
    have hfs : f z ≤ f s := by linarith [mul_nonneg hm.le (sub_nonneg.mpr hs.1)]
    have hsq : (f z)^2 ≤ (f s)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hfs) (show 0 ≤ f s+f z by linarith)]
    have hdiff : ν*m < ν*df s := by nlinarith only [hmν, hr s, hsq, mul_pos hν hm]
    exact neg_lt_neg ((mul_lt_mul_iff_of_pos_left hν).mp hdiff)
  have hline := image_le_of_deriv_right_lt_deriv_boundary
    (fun s _ => (hf s).neg.continuousAt.continuousWithinAt)
    (fun s _ => (hf s).neg.hasDerivWithinAt)
    (show -f z ≤ g z by simp [g]) hg hc (Set.right_mem_Icc.mpr hzb)
  have hend : m*(b-z) = M-f z+1 := by
    dsimp [b]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hm.ne']
  dsimp [g] at hline
  linarith only [hline, hend, hM b]

/-- A bounded row on the full real line obeying a Riccati lower
    derivative bound lies between the two algebraic thresholds. -/
theorem bounded_row_riccati_cap (u du : ℝ → ℝ) {ν A c M : ℝ}
    (hν : 0 < ν) (hu : ∀ s, HasDerivAt u (du s) s)
    (hM : ∀ s, |u s-c| ≤ M)
    (hr : ∀ s, (u s-c)^2/2-A ≤ ν*du s) (x : ℝ) : (u x-c)^2 ≤ 2*A := by
  rcases le_total 0 (u x-c) with hx | hx
  · exact riccati_at_nonnegative_value (fun s => u s-c) du hν
      (fun s => (hu s).sub_const c) (fun s => (le_abs_self _).trans (hM s)) hr hx
  · let f := fun s : ℝ => -(u (-s)-c)
    have hf (s : ℝ) : HasDerivAt f (du (-s)) s := by
      simpa [f, Function.comp_def] using
        (((hu (-s)).comp s (hasDerivAt_id s).neg).sub_const c).neg
    have hh := riccati_at_nonnegative_value f (fun s => du (-s)) (z := -x) (A := A) hν hf
      (fun s => (neg_le_abs _).trans (hM (-s)))
      (fun s => by dsimp [f]; rw [neg_sq]; exact hr (-s))
      (by simpa [f] using neg_nonneg.mpr hx)
    simpa only [f, neg_neg, neg_sq] using hh

/-- With a linear perturbation removed from the potential, a one-sided
    bound on the corrected forcing yields a two-sided velocity bound. -/
theorem compensated_potential_row_cap (u du G V ell dxEll : ℝ → ℝ)
    {ν c M B : ℝ} (hν : 0 < ν) (hu : ∀ s, HasDerivAt u (du s) s)
    (hM : ∀ s, |u s-c| ≤ M)
    (hG : ∀ s, G s = ν*(-du s+dxEll s)+(u s)^2/2 + V s-c*(u s-ell s))
    (hB : ∀ s, G s-V s-c*ell s-ν*dxEll s ≤ B) (x : ℝ) :
    (u x-c)^2 ≤ 2*B+c^2 := by
  have h := bounded_row_riccati_cap u du (A := B+c^2/2) hν hu hM
    (fun s => by nlinarith only [hG s, hB s]) x
  linarith only [h]

/-- Along a line of speed c at fixed y, r is the signed distance
    x-X. The transverse potential is slope^2 * U(r) - curvature * A(r)
    with A' = U. Only the first derivative term contains U'. -/
theorem curved_layer_comoving_derivative
    (r slope curvature U A : ℝ → ℝ) {t c speed slopeRate bendRate profileRate : ℝ}
    (hr : HasDerivAt r (c-speed) t)
    (hs : HasDerivAt slope slopeRate t)
    (hk : HasDerivAt curvature bendRate t)
    (hU : HasDerivAt U profileRate (r t))
    (hA : HasDerivAt A (U (r t)) (r t)) :
    HasDerivAt (fun τ => slope τ ^ 2 * U (r τ) - curvature τ * A (r τ))
      (slope t ^ 2 * (c-speed) * profileRate +
       ((2*slope t*slopeRate-curvature t*(c-speed))*U (r t)-bendRate*A (r t))) t := by
  convert (((hs.pow 2).mul (hU.comp t hr)).sub (hk.mul (hA.comp t hr))) using 1
  simp only [Function.comp_apply]
  ring

/-- Any finite family of compressive layers may overlap. If the observing
    speed dominates their speeds, the upper flux derivative uses only the
    signed remainders in the preceding chain rule. -/
theorem overlapping_comoving_flux_upper {ι : Type*} (layers : Finset ι)
    (flux : ι → ℝ → ℝ) (slope speed profileRate remainder : ι → ℝ) (t c : ℝ)
    (hder : ∀ i ∈ layers, HasDerivAt (flux i)
      (slope i ^ 2 * (c-speed i) * profileRate i + remainder i) t)
    (hspeed : ∀ i ∈ layers, speed i ≤ c)
    (hcompression : ∀ i ∈ layers, profileRate i ≤ 0) :
    deriv (fun τ => layers.sum (fun i => flux i τ)) t ≤ layers.sum remainder := by
  rw [(HasDerivAt.sum hder).deriv]
  apply Finset.sum_le_sum
  intro i hi
  have hsign := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg (slope i)) (sub_nonneg.mpr (hspeed i hi))) (hcompression i hi)
  linarith only [hsign]

/-- For layers with the same normalized profile, a balanced pair of
    curvatures cancels the common part of its primitive. The absolute
    cost is controlled by the distance between layer centers. -/
theorem balanced_curvature_pair_cost (B₁ B₂ A dA : ℝ → ℝ)
    {d₁ d₂ t k₁ k₂ x x₁ x₂ : ℝ} (hd : 0 ≤ d₁)
    (hk₁ : HasDerivAt B₁ k₁ t) (hk₂ : HasDerivAt B₂ k₂ t)
    (hbal : ∀ s, d₁ * B₁ s + d₂ * B₂ s = 0)
    (hA : ∀ s, HasDerivAt A (dA s) s) (hunit : ∀ s, |dA s| ≤ 1) :
    |d₁*k₁*A (x-x₁) + d₂*k₂*A (x-x₂)| ≤ d₁ * |k₁| * |x₁-x₂| := by
  have hsum := (hk₁.const_mul d₁).add (hk₂.const_mul d₂)
  change HasDerivAt (fun s => d₁ * B₁ s + d₂ * B₂ s) _ t at hsum
  rw [show (fun s => d₁ * B₁ s + d₂ * B₂ s) = (fun _ : ℝ => 0) from funext hbal] at hsum
  have hr : d₁*k₁ + d₂*k₂ = 0 := hsum.unique (hasDerivAt_const t 0)
  have hlip := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hA s).differentiableAt)
    (fun s _ => by simpa only [(hA s).deriv, Real.norm_eq_abs] using hunit s)
    (Set.mem_univ (x-x₂)) (Set.mem_univ (x-x₁))
  simp only [Real.norm_eq_abs, one_mul] at hlip
  rw [show (x-x₁)-(x-x₂) = x₂-x₁ by ring, abs_sub_comm x₂ x₁] at hlip
  have hre : d₁*k₁*A (x-x₁) + d₂*k₂*A (x-x₂) =
      (d₁*k₁)*(A (x-x₁)-A (x-x₂)) := by linear_combination A (x-x₂) * hr
  rw [hre, abs_mul, abs_mul, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left hlip (mul_nonneg hd (abs_nonneg _))

/-- On a smooth row of forced viscous Burgers, differentiating the PDE
    in space gives the exact forcing of the quadratic gradient quantity.
    The mixed derivative hypothesis identifies the two derivative orders. -/
theorem forced_gradient_flux_identity
    (u p : ℝ → ℝ → ℝ) (q f : ℝ → ℝ) {t x ν c r fx : ℝ}
    (hu : ∀ s, HasDerivAt (u t) (p t s) s)
    (hp : ∀ s, HasDerivAt (p t) (q s) s)
    (hq : HasDerivAt q r x) (hf : HasDerivAt f fx x)
    (hpde : ∀ s, HasDerivAt (fun τ => u τ s) (ν*q s-u t s*p t s+f s) t)
    (hmix : HasDerivAt (fun τ => p τ x) (deriv (fun s => deriv (fun τ => u τ s) t) x) t) :
    let K := fun τ s => -ν*p τ s+(u τ s-c)^2/2
    deriv (fun τ => K τ x) t + u t x * deriv (K t) x -
      ν * deriv (fun s => deriv (K t) s) x = (u t x-c)*f x-ν*fx := by
  let K := fun τ s => -ν*p τ s+(u τ s-c)^2/2
  change deriv (fun τ => K τ x) t + u t x * deriv (K t) x -
    ν * deriv (fun s => deriv (K t) s) x = _
  have hrow : (fun s => deriv (fun τ => u τ s) t) =
      (fun s => ν*q s-u t s*p t s+f s) := funext fun s => (hpde s).deriv
  rw [hrow, ((((hq.const_mul ν).sub ((hu x).mul (hp x))).add hf).deriv)] at hmix
  have hKt := ((hmix.const_mul (-ν)).add ((((hpde x).sub_const c).pow 2).div_const 2)).deriv
  have hKrow (s : ℝ) : HasDerivAt (K t) (-ν*q s+(u t s-c)*p t s) s := by
    convert ((hp s).const_mul (-ν)).add ((((hu s).sub_const c).pow 2).div_const 2) using 1
    ring
  have hKx : (fun s => deriv (K t) s) = fun s => -ν*q s+(u t s-c)*p t s :=
    funext fun s => (hKrow s).deriv
  have hKxx := ((hq.const_mul (-ν)).add (((hu x).sub_const c).mul (hp x))).deriv
  change deriv (fun τ => K τ x) t = _ at hKt
  rw [hKt, hKx, hKxx, (hKrow x).deriv]
  ring

/-- Adding half of the reaction progress cancels the spatial derivative
    of its rate. All derivatives here are classical at the point. -/
theorem progress_corrected_flux_identity
    (K progress : ℝ → ℝ → ℝ) (rate : ℝ → ℝ)
    {t x ν c u vy uyy progressT rx : ℝ}
    (hKt : DifferentiableAt ℝ (fun τ => K τ x) t)
    (hKx : ∀ s, DifferentiableAt ℝ (K t) s)
    (hKxx : DifferentiableAt ℝ (fun s => deriv (K t) s) x)
    (hTime : HasDerivAt (fun τ => progress τ x) progressT t)
    (hSpace : ∀ s, HasDerivAt (progress t) (-rate s) s)
    (hr : HasDerivAt rate rx x)
    (hK : deriv (fun τ => K τ x) t + u * deriv (K t) x -
      ν * deriv (fun s => deriv (K t) s) x =
      (u-c)*(-vy+rate x/2)-ν*(-uyy+rx/2)) :
    let H := fun τ s => K τ s + progress τ s/2
    deriv (fun τ => H τ x) t + u * deriv (H t) x -
      ν * deriv (fun s => deriv (H t) s) x =
      (c-u)*vy+ν*uyy+(progressT+c*deriv (progress t) x)/2 := by
  let H := fun τ s => K τ s + progress τ s/2
  change deriv (fun τ => H τ x) t + u * deriv (H t) x -
    ν * deriv (fun s => deriv (H t) s) x = _
  have hHt := (hKt.hasDerivAt.add (hTime.div_const 2)).deriv
  change deriv (fun τ => H τ x) t = _ at hHt
  have hHx : (fun s => deriv (H t) s) = fun s => deriv (K t) s+(-rate s)/2 :=
    funext fun s => ((hKx s).hasDerivAt.add ((hSpace s).div_const 2)).deriv
  rw [hHt, hHx, (hKxx.hasDerivAt.add (hr.neg.div_const 2)).deriv, (hSpace x).deriv,
    congrFun hHx x]
  linear_combination hK

/-- Test the spatial cancellation against a derivative of a test function
    that vanishes at the endpoints. One-sided progress derivatives allow
    jumps of the rate, with its right-hand value taken at such points. -/
theorem progress_rate_weak_cancellation (progress rate test dtest : ℝ → ℝ)
    {a b : ℝ} (hP : ContinuousOn progress (Set.uIcc a b))
    (hT : ContinuousOn test (Set.uIcc a b))
    (hp : ∀ s ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt progress (-rate s) (Set.Ioi s) s)
    (ht : ∀ s ∈ Set.Ioo (min a b) (max a b), HasDerivAt test (dtest s) s)
    (hr : IntervalIntegrable rate MeasureTheory.volume a b)
    (hd : IntervalIntegrable dtest MeasureTheory.volume a b)
    (ha : test a = 0) (hb : test b = 0) :
    (∫ s in a..b, progress s * dtest s) = ∫ s in a..b, rate s * test s := by
  have hrt := hr.mul_continuousOn hT
  have hpt := hd.continuousOn_mul hP
  have hint : (∫ s in a..b, (-rate s)*test s + progress s*dtest s) =
      progress b*test b - progress a*test a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right (hP.mul hT)
      (fun s hs => (hp s hs).mul (ht s hs).hasDerivWithinAt)
      ((hr.neg.mul_continuousOn hT).add hpt)
  have he (s : ℝ) : (-rate s)*test s + progress s*dtest s =
      progress s*dtest s-rate s*test s := by ring
  simp_rw [he] at hint
  rw [intervalIntegral.integral_sub hpt hrt, ha, hb] at hint
  linarith

/-- The layer correction uses the actual drift u, independently of
    the speed of its center X. Differentiate its translated profile. -/
theorem moving_layer_drift_diffusion (p X w dw : ℝ → ℝ)
    {t x u ν speed dp ddw : ℝ}
    (hp : HasDerivAt p dp t) (hX : HasDerivAt X speed t)
    (hw : ∀ z, HasDerivAt w (dw z) z) (hdw : HasDerivAt dw ddw (x-X t)) :
    let C := fun τ s => p τ ^ 2 * w (s-X τ)
    deriv (fun τ => C τ x) t + u * deriv (C t) x -
      ν * deriv (fun s => deriv (C t) s) x =
      p t ^ 2*(u-speed)*dw (x-X t) + 2*p t*dp*w (x-X t) - ν*p t^2*ddw := by
  let C := fun τ s => p τ ^ 2 * w (s-X τ)
  change deriv (fun τ => C τ x) t + u * deriv (C t) x -
    ν * deriv (fun s => deriv (C t) s) x = _
  have hCt := ((hp.pow 2).mul ((hw (x-X t)).comp t (hX.const_sub x))).deriv
  change deriv (fun τ => C τ x) t = _ at hCt
  have hCr (s : ℝ) : HasDerivAt (C t) (p t^2 * dw (s-X t)) s := by
    simpa using (((hw (s-X t)).comp s ((hasDerivAt_id s).sub_const (X t))).const_mul (p t^2))
  have hCx : (fun s => deriv (C t) s) = fun s => p t^2 * dw (s-X t) :=
    funext fun s => (hCr s).deriv
  have hCxx := ((hdw.comp x ((hasDerivAt_id x).sub_const (X t))).const_mul (p t^2)).deriv
  simp only [Function.comp_apply, id_eq] at hCxx hCt
  rw [hCt, hCx, hCxx, (hCr x).deriv]
  ring

/-- Correcting any finite number of layers removes all second profile
    derivatives from the transverse source, even for overlapping layers.
    The coefficient of each profile derivative uses the center speed. -/
theorem corrected_layer_transverse_source {ι : Type*} (layers : Finset ι)
    (p dp speed w dw ddw : ι → ℝ) {c u ν g gx vy uyy : ℝ}
    (hv : vy = g + layers.sum (fun i => p i^2 * dw i))
    (hy : uyy = gx + layers.sum (fun i => p i^2 * ddw i)) :
    (c-u)*vy + ν*uyy +
      layers.sum (fun i => p i^2*(u-speed i)*dw i + 2*p i*dp i*w i - ν*p i^2*ddw i) =
      (c-u)*g + ν*gx + layers.sum (fun i => p i^2*(c-speed i)*dw i + 2*p i*dp i*w i) := by
  rw [hv, hy, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hpair : layers.sum (fun i => (c-u)*(p i^2*dw i)) +
      layers.sum (fun i => ν*(p i^2*ddw i)) +
      layers.sum (fun i => p i^2*(u-speed i)*dw i+2*p i*dp i*w i-ν*p i^2*ddw i) =
      layers.sum (fun i => p i^2*(c-speed i)*dw i+2*p i*dp i*w i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [hpair]

/-- The first dyadic time shell is [t/2,t]. -/
def budgetRadius (t : ℝ) (j : ℕ) : ℝ := (t/2) * (1/2 : ℝ)^j

def dyadicPowerTotal (t β : ℝ) : ℝ := (t/2)^β * (1-(1/2 : ℝ)^β)⁻¹

theorem budget_radius_power_hasSum {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) :
    HasSum (fun j => (budgetRadius t j)^β) (dyadicPowerTotal t β) := by
  have hr := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hβ
  have hs := (hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) β) hr).mul_left
    ((t/2)^β)
  have he (j : ℕ) : (budgetRadius t j)^β = (t/2)^β * ((1/2 : ℝ)^β)^j := by
    rw [budgetRadius, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 1/2)]
  simpa only [he, dyadicPowerTotal] using hs

/-- The nonnegative coefficients A,B,C specialize to |c|+M, 5M²,
    and 2ν log 2, respectively, in the adjoint shell estimate. -/
def adjointShellCost (A B C t : ℝ) (E : ℕ → ℝ) (j : ℕ) : ℝ :=
  let r := budgetRadius t j
  (A*r+Real.sqrt (r*(B*r+C)))*E j

theorem adjoint_budget_subcritical (A B C D t α : ℝ) (E : ℕ → ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (hα : α < 1/2)
    (hE : ∀ j, 0 ≤ E j ∧ E j ≤ D*(budgetRadius t j)^(-α)) :
    Summable (adjointShellCost A B C t E) ∧
    ∑' j, adjointShellCost A B C t E j ≤
      (D*A)*dyadicPowerTotal t (1-α) +
      (D*Real.sqrt (B*t+C))*dyadicPowerTotal t (1/2-α) := by
  have h₁ := (budget_radius_power_hasSum ht.le (by linarith : 0 < 1-α)).mul_left (D*A)
  have h₂ := (budget_radius_power_hasSum ht.le (by linarith : 0 < 1/2-α)).mul_left
    (D*Real.sqrt (B*t+C))
  have hs := h₁.add h₂
  have hn (j : ℕ) : 0 ≤ adjointShellCost A B C t E j := by
    have hr : 0 ≤ budgetRadius t j := by unfold budgetRadius; positivity
    exact mul_nonneg (add_nonneg (mul_nonneg hA hr) (Real.sqrt_nonneg _)) (hE j).1
  have hb (j : ℕ) : adjointShellCost A B C t E j ≤
      (D*A)*(budgetRadius t j)^(1-α) +
      (D*Real.sqrt (B*t+C))*(budgetRadius t j)^(1/2-α) := by
    let r := budgetRadius t j
    have hr : 0 < r := by dsimp [r, budgetRadius]; positivity
    have hrt : r ≤ t := by
      calc r ≤ t/2 := mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
           _ ≤ t := by linarith
    have hroot : Real.sqrt (r*(B*r+C)) ≤ Real.sqrt r * Real.sqrt (B*t+C) := by
      rw [Real.sqrt_mul hr.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (add_le_add_right (mul_le_mul_of_nonneg_left hrt hB) C)) (Real.sqrt_nonneg _)
    change (A*r+Real.sqrt (r*(B*r+C)))*E j ≤ (D*A)*r^(1-α)+(D*Real.sqrt (B*t+C))*r^(1/2-α)
    calc _ ≤ (A*r+Real.sqrt r*Real.sqrt (B*t+C))*(D*r^(-α)) :=
            mul_le_mul (add_le_add_left hroot _) (hE j).2 (hE j).1
              (add_nonneg (mul_nonneg hA hr.le) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
         _ = _ := by
            simp only [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, Real.sqrt_eq_rpow]
            ring
  have hsum := Summable.of_nonneg_of_le hn hb hs.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq⟩

/-- The upper bound in the subcritical criterion tends to zero as the
    terminal horizon decreases to zero. -/
theorem adjoint_budget_bound_tendsto_zero (A B C D α : ℝ) (hα : α < 1/2) :
    Filter.Tendsto (fun t : ℝ => (D*A)*dyadicPowerTotal t (1-α) +
      (D*Real.sqrt (B*t+C))*dyadicPowerTotal t (1/2-α))
      (nhds 0) (nhds 0) := by
  have hc (β : ℝ) (hβ : 0 < β) : Continuous (fun t => dyadicPowerTotal t β) :=
    ((Real.continuous_rpow_const hβ.le).comp (continuous_id.div_const 2)).mul continuous_const
  have h₁ : 0 < 1-α := by linarith
  have h₂ : 0 < 1/2-α := by linarith
  have hh : Continuous (fun t : ℝ => (D*A)*dyadicPowerTotal t (1-α) +
      (D*Real.sqrt (B*t+C))*dyadicPowerTotal t (1/2-α)) :=
    (continuous_const.mul (hc _ h₁)).add ((continuous_const.mul
      (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).add continuous_const))).mul (hc _ h₂))
  have hlim := hh.continuousAt (x := (0:ℝ))
  simpa only [dyadicPowerTotal, zero_div, Real.zero_rpow h₁.ne', Real.zero_rpow h₂.ne',
    zero_mul, mul_zero, add_zero] using hlim.tendsto

theorem adjoint_budget_tendsto_zero (A B C D α : ℝ) (E : ℝ → ℕ → ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : α < 1/2)
    (hE : ∀ t > 0, ∀ j, 0 ≤ E t j ∧ E t j ≤ D*(budgetRadius t j)^(-α)) :
    Filter.Tendsto (fun t : ℝ => ∑' j, adjointShellCost A B C t (E t) j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((adjoint_budget_bound_tendsto_zero A B C D α hα).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply tsum_nonneg
    intro j
    have hr : 0 ≤ budgetRadius t j := by
      have : 0 < t := ht
      unfold budgetRadius
      positivity
    exact mul_nonneg (add_nonneg (mul_nonneg hA hr) (Real.sqrt_nonneg _)) (hE t ht j).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (adjoint_budget_subcritical A B C D t α (E t) hA hB ht hα (hE t ht)).2

/-- With a positive diffusive coefficient, the borderline power law can
    already make every time shell contribute at least sqrt C. -/
theorem adjoint_budget_critical_not_summable {A B C t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C) (ht : 0 < t) :
    ¬ Summable (adjointShellCost A B C t (fun j => (budgetRadius t j)^(-(1/2 : ℝ)))) := by
  intro hs
  have hlo (j : ℕ) : Real.sqrt C ≤
      adjointShellCost A B C t (fun j => (budgetRadius t j)^(-(1/2 : ℝ))) j := by
    let r := budgetRadius t j
    have hr : 0 < r := by dsimp [r, budgetRadius]; positivity
    have hroot : Real.sqrt r * Real.sqrt C ≤ A*r + Real.sqrt (r*(B*r+C)) := by
      rw [Real.sqrt_mul hr.le]
      exact le_add_of_nonneg_of_le (mul_nonneg hA hr.le) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hB hr.le))) (Real.sqrt_nonneg _))
    calc Real.sqrt C = (Real.sqrt r*Real.sqrt C)*r^(-(1/2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow r]
            have hc : r^(1/2 : ℝ)*r^(-(1/2 : ℝ))=1 := by
              rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
            linear_combination -(Real.sqrt C) * hc
         _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hr.le _)
  have hc : Summable (fun _ : ℕ => Real.sqrt C) :=
    Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) hlo hs
  exact (Real.sqrt_pos.2 hC).ne' (tendsto_nhds_unique tendsto_const_nhds hc.tendsto_atTop_zero)

/-- The times at which two labelled graphs are within width w, on one
    time interval. Using their signed separation also permits a crossing. -/
def encounterTimes (gap : ℝ → ℝ) (a b w : ℝ) : Set ℝ :=
  {s | s ∈ Set.Icc a b ∧ |gap s| ≤ w}

/-- A transverse encounter gives at most one interval of bad times of
    length at most 2w/σ, without requiring an exact crossing in [a,b]. -/
theorem transverse_encounter_volume {X Y : ℝ → ℝ} {a b w σ : ℝ}
    (hσ : 0 < σ) (hX : ContinuousOn X (Set.Icc a b)) (hY : ContinuousOn Y (Set.Icc a b))
    (hspeed : ∀ s ∈ Set.Ioo a b, ∃ vx vy, HasDerivAt X vx s ∧ HasDerivAt Y vy s ∧ σ ≤ vx-vy) :
    let S := encounterTimes (fun s => X s-Y s) a b w
    S.OrdConnected ∧ MeasureTheory.volume S ≤ ENNReal.ofReal (2*w/σ) := by
  let gap := fun s => X s-Y s
  let S := encounterTimes gap a b w
  have hd (s : ℝ) (hs : s ∈ interior (Set.Icc a b)) :
      ∃ v, HasDerivAt gap v s ∧ σ ≤ v := by
    rw [interior_Icc] at hs
    obtain ⟨vx,vy,hx,hy,hv⟩ := hspeed s hs
    exact ⟨vx-vy,hx.sub hy,hv⟩
  have hinc := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (hX.sub hY)
    (fun s hs => (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hd s hs).choose_spec.1.deriv]; exact (hd s hs).choose_spec.2)
  have hmono {s z : ℝ} (hs : s ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (h : s ≤ z) :
      gap s ≤ gap z := by
    have hi := hinc s hs z hz h
    change σ*(z-s) ≤ gap z-gap s at hi
    linarith [mul_nonneg hσ.le (sub_nonneg.mpr h)]
  have hspan {s z : ℝ} (hs : s ∈ S) (hz : z ∈ S) (h : s ≤ z) : z-s ≤ 2*w/σ := by
    apply (le_div_iff₀ hσ).2
    have hi := hinc s hs.1 z hz.1 h
    change σ*(z-s) ≤ gap z-gap s at hi
    linarith [abs_le.mp hs.2, abs_le.mp hz.2]
  constructor
  · constructor
    intro s hs z hz r hr
    have hrI : r ∈ Set.Icc a b := ⟨hs.1.1.trans hr.1, hr.2.trans hz.1.2⟩
    exact ⟨hrI, abs_le.mpr ⟨(abs_le.mp hs.2).1.trans (hmono hs.1 hrI hr.1),
      (hmono hrI hz.1 hr.2).trans (abs_le.mp hz.2).2⟩⟩
  · refine (Real.volume_le_diam S).trans (EMetric.diam_le ?_)
    intro s hs z hz
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total s z with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact hspan hs hz h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hspan hz hs h

/-- A lower bound on separation of order m confines every bad time to
    an explicit interval about the given encounter time. -/
theorem power_contact_encounter_volume (gap : ℝ → ℝ) {a b τ w σ m : ℝ}
    (hw : 0 ≤ w) (hσ : 0 < σ) (hm : 0 < m)
    (hcontact : ∀ s ∈ Set.Icc a b, σ*|s-τ|^m ≤ |gap s|) :
    MeasureTheory.volume (encounterTimes gap a b w) ≤ ENNReal.ofReal (2*(w/σ)^m⁻¹) := by
  let d := (w/σ)^m⁻¹
  have hsub : encounterTimes gap a b w ⊆ Set.Icc (τ-d) (τ+d) := by
    intro s hs
    have hr : |s-τ|^m ≤ w/σ := (le_div_iff₀ hσ).2 (by
      rw [mul_comm]; exact (hcontact s hs.1).trans hs.2)
    have hd : |s-τ| ≤ d := (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (div_nonneg hw hσ.le) hm).2 hr
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    exact ⟨by linarith, by linarith⟩
  refine (MeasureTheory.measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  dsimp [d]
  ring

/-- Sum the signed dual costs over finitely many bad intervals. Only
    their count and total length enter the resulting upper bound. -/
theorem finite_encounter_dual_cost {ι : Type*} (intervals : Finset ι)
    (cost length : ι → ℝ) {A B : ℝ} (hB : 0 ≤ B) (hl : ∀ i, 0 ≤ length i)
    (hcost : ∀ i ∈ intervals, |cost i| ≤ A*length i+B*Real.sqrt (length i)) :
    |intervals.sum cost| ≤ A*intervals.sum length +
      B*Real.sqrt (intervals.card * intervals.sum length) := by
  have hcs := Real.sum_sqrt_mul_sqrt_le intervals (fun _ : ι => (zero_le_one : (0:ℝ) ≤ 1)) hl
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg intervals.card)] at hcs
  calc |intervals.sum cost| ≤ intervals.sum (fun i => |cost i|) := Finset.abs_sum_le_sum_abs _ _
       _ ≤ intervals.sum (fun i => A*length i+B*Real.sqrt (length i)) := Finset.sum_le_sum hcost
       _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hcs hB) _

/-- A bounded number of bad intervals of total length bounded by
    K ν log(1/ν) has a vanishing dual cost even at height 1/sqrt ν. -/
theorem logarithmic_encounter_cost_tendsto_zero (A B N K : ℝ) :
    Filter.Tendsto (fun ν : ℝ =>
      A*(K*ν*(-Real.log ν))/Real.sqrt ν + B*Real.sqrt (N*(K*ν*(-Real.log ν))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hs : Filter.Tendsto (fun ν : ℝ => Real.log ν*Real.sqrt ν)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)
  have hl : Filter.Tendsto (fun ν : ℝ => Real.log ν*ν)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := ((hs.const_mul (-(A*K))).add
    ((Real.continuous_sqrt.continuousAt.tendsto.comp (hl.const_mul (-(N*K)))).const_mul B))
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hp : 0 < ν := hν
  have he : -(A*K)*(Real.log ν*Real.sqrt ν) = A*(K*ν*(-Real.log ν))/Real.sqrt ν := by
    apply (eq_div_iff (Real.sqrt_pos.mpr hp).ne').2
    linear_combination -(A*K*Real.log ν)*Real.sq_sqrt hp.le
  change -(A*K)*(Real.log ν*Real.sqrt ν) + B*Real.sqrt (-(N*K)*(Real.log ν*ν)) = _
  rw [he, show -(N*K)*(Real.log ν*ν) = N*(K*ν*(-Real.log ν)) by ring]

/-- The specified compact bump and its interior coordinate T=(1-s²)⁻¹. -/
def seedCoord (s : ℝ) : ℝ := (1-s^2)⁻¹

def seedBump (s : ℝ) : ℝ := if |s| < 1 then Real.exp (-seedCoord s) else 0

def seedSlope (s : ℝ) : ℝ :=
  if |s| < 1 then (-2*s)*(seedCoord s)^2*Real.exp (-seedCoord s) else 0

def seedCurvature (s : ℝ) : ℝ :=
  (seedCoord s)^2*((2*seedCoord s-3)^2-3)*Real.exp (-seedCoord s)

private theorem seed_den_pos {s : ℝ} (hs : |s| < 1) : 0 < 1-s^2 := by
  have h₁ : 0 < 1-s := sub_pos.mpr (abs_lt.mp hs).2
  have h₂ : 0 < 1+s := by linarith [(abs_lt.mp hs).1]
  nlinarith only [mul_pos h₁ h₂]

private theorem seedCoord_derivative {s : ℝ} (hs : |s| < 1) :
    HasDerivAt seedCoord (2*s*(seedCoord s)^2) s := by
  have hp := seed_den_pos hs
  convert ((((hasDerivAt_id s).pow 2).const_sub 1).inv hp.ne') using 1
  dsimp [seedCoord]
  field_simp

theorem seed_bump_hasDerivAt {s : ℝ} (hs : |s| < 1) :
    HasDerivAt seedBump (seedSlope s) s := by
  have h := (seedCoord_derivative hs).neg.exp
  apply HasDerivAt.congr_of_eventuallyEq (f := fun z => Real.exp (-seedCoord z))
  · convert h using 1
    simp only [seedSlope, if_pos hs]
    ring
  · filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hs] with z hz
    simp [seedBump, hz]

theorem seed_slope_hasDerivAt {s : ℝ} (hs : |s| < 1) :
    HasDerivAt seedSlope (seedCurvature s) s := by
  have hT := seedCoord_derivative hs
  have h := ((((hasDerivAt_id s).const_mul (-2)).mul (hT.pow 2)).mul hT.neg.exp)
  have hp := seed_den_pos hs
  apply HasDerivAt.congr_of_eventuallyEq
    (f := fun z => (-2*z)*(seedCoord z)^2*Real.exp (-seedCoord z))
  · convert h using 1
    dsimp [seedCurvature, seedCoord]
    field_simp [hp.ne']
    ring
  · filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hs] with z hz
    simp [seedSlope, hz]

theorem seed_bump_second_derivative {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (deriv seedBump) (seedCurvature s) s := by
  apply (seed_slope_hasDerivAt hs).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hs] with z hz
  exact (seed_bump_hasDerivAt hz).deriv

theorem seed_curvature_sample :
    deriv (deriv seedBump) (2/3) = -(5346/625)*Real.exp (-(9/5)) ∧
    deriv (deriv seedBump) (4/5) = (178750/6561)*Real.exp (-(25/9)) := by
  constructor <;> rw [(seed_bump_second_derivative (by rw [abs_lt]; constructor <;> norm_num)).deriv] <;>
    norm_num [seedCurvature, seedCoord]

/-- A global in-support lower bound on curvature, obtained without
    sampling by completing the square and maximizing T² exp(-T). -/
theorem seed_curvature_lower (s : ℝ) (hs : |s| < 1) :
    -12*Real.exp (-2) ≤ deriv (deriv seedBump) s := by
  rw [(seed_bump_second_derivative hs).deriv]
  let T := seedCoord s
  have hT : 0 ≤ T := by
    have hp := seed_den_pos hs
    exact inv_nonneg.mpr hp.le
  have he : T/2 ≤ Real.exp (T/2-1) := by linarith [Real.add_one_le_exp (T/2-1)]
  have hsq := sq_le_sq' (by linarith [Real.exp_pos (T/2-1)] : -Real.exp (T/2-1) ≤ T/2) he
  have hprod : Real.exp (T/2-1)^2 * Real.exp (-T) = Real.exp (-2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-T)).le
  rw [hprod] at hm
  change _ ≤ T^2*((2*T-3)^2-3)*Real.exp (-T)
  nlinarith only [hm, mul_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg (2*T-3))) (Real.exp_pos (-T)).le]

/-- The normalization constant is bounded below using s=3/4 and y=0.
    This single sample needs no optimization over the bump support. -/
theorem seed_normalization_gt_half {M : ℝ}
    (hM : 2 * |deriv seedBump (3/4)| * seedBump 0 ≤ M) : 1/2 < M := by
  have hs : |(3/4 : ℝ)| < 1 := abs_lt.mpr ⟨by norm_num, by norm_num⟩
  have he := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 23/448)
    (by norm_num)
  have hbig : Real.exp (23/7) < 1536/49 := by
    have hb := pow_le_pow_left₀ (Real.exp_pos _).le he 64
    rw [← Real.exp_nat_mul] at hb
    norm_num at hb
    linarith
  have hex : Real.exp (-(16/7))*Real.exp (-1) = Real.exp (-(23/7)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [(seed_bump_hasDerivAt hs).deriv] at hM
  norm_num [seedSlope, hs, seedBump, seedCoord, abs_mul, abs_of_pos (Real.exp_pos _)] at hM
  rw [abs_of_pos (by norm_num : (0:ℝ) < 384/49)] at hM
  have he' : 1/2 < (768/49)*Real.exp (-(23/7)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  nlinarith only [hM, he', hex]

/-- On the interior x-support of the given perturbation, the normalized
    contribution to u_x is strictly above -1/5 at every transverse row. -/
theorem normalized_seed_curvature_lower (s y M : ℝ) (hs : |s| < 1)
    (hM : 2 * |deriv seedBump (3/4)| * seedBump 0 ≤ M) :
    -(1/5 : ℝ) < (deriv (deriv seedBump) s)*seedBump y/(2*(1+M)) := by
  have hm := seed_normalization_gt_half hM
  have hy : 0 ≤ seedBump y ∧ seedBump y ≤ Real.exp (-1) := by
    by_cases hi : |y| < 1
    · rw [seedBump, if_pos hi]
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      have hden := seed_den_pos hi
      have hb : 1 ≤ seedCoord y := by
        change 1 ≤ (1-y^2)⁻¹
        rw [← one_div, le_div_iff₀ hden]
        nlinarith [sq_nonneg y]
      linarith
    · simp [seedBump, hi, (Real.exp_pos _).le]
  have hl := mul_le_mul_of_nonneg_right (seed_curvature_lower s hs) hy.1
  have hu := mul_le_mul_of_nonpos_left hy.2 (by linarith [Real.exp_pos (-2)] : -12*Real.exp (-2) ≤ 0)
  have he : Real.exp (-2)*Real.exp (-1) = Real.exp (-3) := by
    rw [← Real.exp_add]
    norm_num
  have h20 : 20 < Real.exp 3 := by
    have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have he3 : Real.exp (-3) < 1/20 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  apply (lt_div_iff₀ (by linarith : 0 < 2*(1+M))).2
  nlinarith only [hm, he, he3, hu, hl]

/-- Conditional assembly for the actual longitudinal slice of the
    specified initial velocity. Only the base profile slope and the
    single normalization sample are needed. -/
theorem initial_seed_slice_increasing (U : ℝ → ℝ) {x y M uSlope : ℝ}
    (hx : |2*x+3| < 1) (hU : HasDerivAt U uSlope x) (hbase : 0.62/2.9 ≤ uSlope)
    (hM : 2 * |deriv seedBump (3/4)| * seedBump 0 ≤ M) :
    1/100 < deriv (fun z => U z + 2*deriv seedBump (2*z+3)*seedBump (y-10)/(8*(1+M))) x := by
  have hd := (seed_bump_second_derivative hx).comp x (((hasDerivAt_id x).const_mul 2).add_const 3)
  have htotal := (hU.add (((hd.const_mul 2).mul_const (seedBump (y-10))).div_const (8*(1+M)))).deriv
  change deriv (fun z => U z + 2*deriv seedBump (2*z+3)*seedBump (y-10)/(8*(1+M))) x = _ at htotal
  have hm := seed_normalization_gt_half hM
  have hb := normalized_seed_curvature_lower (2*x+3) (y-10) M hx hM
  rw [(seed_bump_second_derivative hx).deriv] at hb
  rw [htotal]
  have hp : 1/100 < uSlope + seedCurvature (2*x+3)*seedBump (y-10)/(2*(1+M)) := by
    linarith only [hb, hbase]
  convert hp using 1
  field_simp [show 1+M ≠ 0 by linarith]
  all_goals ring

/-- At a fixed interior longitudinal point the transverse velocity
    generated by a positive multiple of the bump has derivative of
    opposite signs at two specified transverse locations. -/
theorem transverse_seed_signs {k : ℝ} (hk : 0 < k) :
    deriv (fun y => k*deriv seedBump (y-10)) (10+2/3) < 0 ∧
    0 < deriv (fun y => k*deriv seedBump (y-10)) (10+4/5) := by
  have hh (s : ℝ) (hs : |s| < 1) :
      deriv (fun y => k*deriv seedBump (y-10)) (10+s) = k*deriv (deriv seedBump) s := by
    have hh' : |10+s-10| < 1 := by simpa using hs
    have h := (((seed_bump_second_derivative hh').comp (10+s)
      ((hasDerivAt_id (10+s)).sub_const 10)).const_mul k).deriv
    simp only [Function.comp_apply, id_eq, mul_one, add_sub_cancel_left] at h
    rw [(seed_bump_second_derivative hs).deriv]
    simpa using h
  rw [hh _ (abs_lt.mpr ⟨by norm_num, by norm_num⟩),
    hh _ (abs_lt.mpr ⟨by norm_num, by norm_num⟩), seed_curvature_sample.1, seed_curvature_sample.2]
  exact ⟨mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)),
    mul_pos hk (mul_pos (by norm_num) (Real.exp_pos _))⟩

/-- Differentiating the characteristic spacing on a smooth ray
    cancels the square in the Riccati equation for compression. -/
theorem characteristic_spacing_equation (L m F : ℝ → ℝ) {t : ℝ}
    (hL : ∀ᶠ s in nhds t, HasDerivAt L (-m s*L s) s)
    (hm : HasDerivAt m ((m t)^2+F t) t) :
    HasDerivAt (deriv L) (-F t*L t) t := by
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => -m s*L s)
  · convert hm.neg.mul hL.self_of_nhds using 1
    ring
  · filter_upwards [hL] with s hs
    exact hs.deriv

/-- A positive forcing sustained long enough changes the sign of a
    regular compression rate, starting from a negative value. -/
theorem compression_crosses_zero (m F : ℝ → ℝ) {T f : ℝ}
    (hT : 0 ≤ T) (hm : ∀ s ∈ Set.Icc 0 T, HasDerivAt m ((m s)^2+F s) s)
    (hF : ∀ s ∈ Set.Icc 0 T, f ≤ F s) (h₀ : m 0 < 0) (hbudget : 0 < m 0+f*T) :
    m 0+f*T ≤ m T ∧ ∃ s ∈ Set.Ioo 0 T, m s = 0 := by
  have hc : ContinuousOn m (Set.Icc 0 T) := fun s hs => (hm s hs).continuousAt.continuousWithinAt
  have inc := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hc
    (fun s hs => (hm s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hm s (interior_subset hs)).deriv]
      exact (hF s (interior_subset hs)).trans (le_add_of_nonneg_left (sq_nonneg _)))
    0 (Set.left_mem_Icc.mpr hT) T (Set.right_mem_Icc.mpr hT) hT
  have hlo : m 0+f*T ≤ m T := by linarith only [inc]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hT hc
    (show (0:ℝ) ∈ Set.Icc (m 0) (m T) from ⟨h₀.le,hbudget.le.trans hlo⟩)
  exact ⟨hlo,s,⟨lt_of_le_of_ne hs.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hs.2 (by rintro rfl; linarith)⟩,he⟩

/-- While the normalized spacing stays at least one, velocity loses
    at least fT in time T. This bound does not assume that velocity
    keeps a particular sign. -/
theorem characteristic_spacing_velocity_drop (L V F : ℝ → ℝ) {T f : ℝ}
    (hT : 0 ≤ T) (hf : 0 ≤ f)
    (hV : ∀ s ∈ Set.Icc 0 T, HasDerivAt V (-F s*L s) s)
    (hL : ∀ s ∈ Set.Icc 0 T, 1 ≤ L s) (hF : ∀ s ∈ Set.Icc 0 T, f ≤ F s) :
    V T ≤ V 0-f*T := by
  have hc : ContinuousOn (fun s => -V s) (Set.Icc 0 T) :=
    fun s hs => (hV s hs).neg.continuousAt.continuousWithinAt
  have hi := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hc
    (fun s hs => (hV s (interior_subset hs)).neg.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hz := interior_subset hs
      rw [(hV s hz).neg.deriv, neg_mul, neg_neg]
      simpa only [mul_one] using (mul_le_mul (hF s hz) (hL s hz) zero_le_one (hf.trans (hF s hz))))
    0 (Set.left_mem_Icc.mpr hT) T (Set.right_mem_Icc.mpr hT) hT
  linarith only [hi]

private theorem spacing_trig_derivatives (x : ℝ) :
    HasDerivAt Real.sin (Real.cos x) x ∧ HasDerivAt Real.cos (-Real.sin x) x := by
  have he := ((hasDerivAt_id (x : ℂ)).mul_const Complex.I).cexp
  constructor
  · simpa [Complex.mul_re, Complex.mul_im] using (he.mul_const (-Complex.I)).real_of_complex
  · simpa [Complex.mul_re, Complex.mul_im] using he.real_of_complex

/-- Sturm comparison on one half-period. A classical spacing with
    positive starting value must vanish strictly before the endpoint
    if the forcing is at least ω² on the entire interval. -/
theorem characteristic_spacing_vanishes (L V F : ℝ → ℝ) {T ω : ℝ}
    (hω : 0 < ω) (hphase : ω*T = Real.pi) (h₀ : 0 < L 0)
    (hL : ∀ s ∈ Set.Icc 0 T, HasDerivAt L (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 T, HasDerivAt V (-F s*L s) s)
    (hF : ∀ s ∈ Set.Icc 0 T, ω^2 ≤ F s) :
    ∃ s ∈ Set.Ioo 0 T, L s = 0 := by
  have hT : 0 < T := pos_of_mul_pos_right (hphase.symm ▸ Real.pi_pos) hω.le
  have hc : ContinuousOn L (Set.Icc 0 T) := fun s hs => (hL s hs).continuousAt.continuousWithinAt
  by_contra hn
  have hpos (s : ℝ) (hs : s ∈ Set.Ioo 0 T) : 0 < L s := by
    by_contra h
    have hsub : Set.Icc 0 s ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hs.2.le
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hs.1.le (hc.mono hsub)
      (show (0:ℝ) ∈ Set.Icc (L s) (L 0) from ⟨le_of_not_gt h,h₀.le⟩)
    exact hn ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith), hr.2.trans_lt hs.2⟩, he⟩
  have hend : 0 ≤ L T := by
    by_contra h
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hT.le hc
      (show (0:ℝ) ∈ Set.Icc (L T) (L 0) from ⟨(lt_of_not_ge h).le,h₀.le⟩)
    exact hn ⟨s, ⟨lt_of_le_of_ne hs.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hs.2 (by rintro rfl; linarith)⟩, he⟩
  let W := fun s => V s*Real.sin (ω*s)-ω*L s*Real.cos (ω*s)
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt W ((ω^2-F s)*L s*Real.sin (ω*s)) s := by
    have hg := (hasDerivAt_id s).const_mul ω
    obtain ⟨hsin,hcos⟩ := spacing_trig_derivatives (ω*s)
    convert ((hV s hs).mul (hsin.comp s hg)).sub (((hL s hs).const_mul ω).mul (hcos.comp s hg)) using 1
    dsimp [Function.comp]
    ring
  have ha : AntitoneOn W (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hz : s ∈ Set.Icc 0 T := interior_subset hs
    rw [interior_Icc] at hs
    rw [(hd s hz).deriv]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le hz.1)
      ((mul_le_mul_of_nonneg_left hz.2 hω.le).trans_eq hphase)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hF s hz)) (hpos s hs).le) hsin
  have he := ha (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le) hT.le
  simp [W, hphase] at he
  nlinarith only [he, mul_pos hω h₀, mul_nonneg hω.le hend]

/-- A sign-changing forcing can be tested by one weighted integral.
    For a regular Riccati solution the excess over the weighted source
    is the integral of a square. Use the quadratic test s*(T-s). -/
theorem regular_compression_weighted_budget (m F : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hm : ∀ s ∈ Set.Icc 0 T, HasDerivAt m ((m s)^2+F s) s)
    (hF : ContinuousOn F (Set.Icc 0 T)) :
    (∫ s in (0:ℝ)..T, F s*(s*(T-s))^2) ≤ T^3/3 := by
  let φ := fun s : ℝ => s*(T-s)
  let P := fun s : ℝ => m s*(φ s)^2+T^2*s-2*T*s^2+4*s^3/3
  let D := fun s : ℝ => F s*(φ s)^2+(m s*φ s+(T-2*s))^2
  have hφ (s : ℝ) : HasDerivAt φ (T-2*s) s := by
    convert (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub T) using 1
    simp only [id_eq]
    ring
  have hP (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt P (D s) s := by
    have h₁ := (hm s hs).mul ((hφ s).pow 2)
    have ht := hasDerivAt_id s
    convert ((h₁.add (ht.const_mul (T^2))).sub ((ht.pow 2).const_mul (2*T))).add
      (((ht.pow 3).const_mul 4).div_const 3) using 1
    dsimp [D, φ]
    ring
  have hmC : ContinuousOn m (Set.Icc 0 T) :=
    fun s hs => (hm s hs).continuousAt.continuousWithinAt
  have hφC : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hsource := hF.mul (hφC.continuousOn.pow 2)
  have hD : ContinuousOn D (Set.Icc 0 T) :=
    hsource.add (((hmC.mul hφC.continuousOn).add
      (continuous_const.continuousOn.sub (continuous_const.continuousOn.mul continuous_id.continuousOn))).pow 2)
  have hI := Set.uIcc_of_le hT
  have hDi : IntervalIntegrable D MeasureTheory.volume 0 T := (hI ▸ hD).intervalIntegrable
  have hSi : IntervalIntegrable (fun s => F s*(φ s)^2) MeasureTheory.volume 0 T :=
    (hI ▸ hsource).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hP s (hI ▸ hs)) hDi
  have hle := intervalIntegral.integral_mono_on hT hSi hDi
    (fun s _ => le_add_of_nonneg_right (sq_nonneg (m s*φ s+(T-2*s))))
  rw [he] at hle
  simpa [P, φ] using (hle.trans_eq (show P T-P 0 = T^3/3 by dsimp [P,φ]; ring))

/-- If the weighted forcing exceeds the regular budget then the
    spacing of the extended Jacobi equation vanishes by T. No
    pointwise sign condition on the forcing is needed. -/
theorem characteristic_spacing_weighted_zero (L V F : ℝ → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (h₀ : L 0 ≠ 0) (hF : ContinuousOn F (Set.Icc 0 T))
    (hL : ∀ s ∈ Set.Icc 0 T, HasDerivAt L (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 T, HasDerivAt V (-F s*L s) s)
    (hbudget : T^3/3 < ∫ s in (0:ℝ)..T, F s*(s*(T-s))^2) :
    ∃ s ∈ Set.Ioc 0 T, L s = 0 := by
  by_contra hn
  have hne (s : ℝ) (hs : s ∈ Set.Icc 0 T) : L s ≠ 0 := by
    rcases hs.1.eq_or_lt with he | hp
    · simpa [← he] using h₀
    · exact fun hz => hn ⟨s,⟨hp,hs.2⟩,hz⟩
  let m := fun s => -V s/L s
  have hm (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt m ((m s)^2+F s) s := by
    convert (hV s hs).neg.div (hL s hs) (hne s hs) using 1
    dsimp [m]
    field_simp [hne s hs]
    all_goals ring
  exact (not_lt.mpr (regular_compression_weighted_budget m F hT hm hF)) hbudget

/-- A narrow pulse has scale 1024 in x and unit scale in y. The two
    transverse centers can therefore be chosen independently. -/
def narrowSeed (a b y x : ℝ) : ℝ :=
  seedBump (1024*(x-a))*seedBump (y-b)/(16*1024)

def pairedSeed (a₁ b₁ a₂ b₂ y x : ℝ) : ℝ :=
  narrowSeed a₁ b₁ y x + narrowSeed a₂ b₂ y x

private theorem seed_value_bounds (s : ℝ) :
    0 ≤ seedBump s ∧ seedBump s ≤ Real.exp (-1) := by
  by_cases hs : |s| < 1
  · rw [seedBump, if_pos hs]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    have h : 1 ≤ seedCoord s := by
      change 1 ≤ (1-s^2)⁻¹
      rw [← one_div, le_div_iff₀ (seed_den_pos hs)]
      nlinarith [sq_nonneg s]
    linarith
  · simp [seedBump, hs, (Real.exp_pos _).le]

theorem seed_slope_amplitude (s : ℝ) : |deriv seedBump s| ≤ 8*Real.exp (-2) := by
  by_cases hs : |s| < 1
  · let T := seedCoord s
    have hT : 0 ≤ T := inv_nonneg.mpr (seed_den_pos hs).le
    have he : T/2 ≤ Real.exp (T/2-1) := by linarith [Real.add_one_le_exp (T/2-1)]
    have hsq := sq_le_sq' (by linarith [Real.exp_pos (T/2-1)] : -Real.exp (T/2-1) ≤ T/2) he
    have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-T)).le
    have hex : Real.exp (T/2-1)^2*Real.exp (-T) = Real.exp (-2) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hex] at hm
    have hfac := mul_le_mul_of_nonneg_right hs.le
      (mul_nonneg (sq_nonneg T) (Real.exp_pos (-T)).le)
    rw [(seed_bump_hasDerivAt hs).deriv, seedSlope, if_pos hs]
    simp only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (seedCoord s)), abs_of_pos (Real.exp_pos _)]
    norm_num
    change 2*|s| * T^2*Real.exp (-T) ≤ _
    nlinarith only [hfac, hm]
  · have hz : seedBump s = 0 := by simp [seedBump, hs]
    have hmin : IsLocalMin seedBump s := (show IsMinOn seedBump Set.univ s from
      fun z _ => hz ▸ (seed_value_bounds z).1).isLocalMin (by simp)
    rw [hmin.deriv_eq_zero, abs_zero]
    positivity

private theorem narrow_seed_active {a b y x : ℝ} (hx : |1024*(x-a)| < 1) :
    HasDerivAt (narrowSeed a b y) (seedSlope (1024*(x-a))*seedBump (y-b)/16) x := by
  have h := (seed_bump_hasDerivAt hx).comp x (((hasDerivAt_id x).sub_const a).const_mul 1024)
  convert (h.mul_const (seedBump (y-b))).div_const (16*1024) using 1
  ring

private theorem narrow_seed_inactive {a b y x : ℝ} (hx : 1 < |1024*(x-a)|) :
    HasDerivAt (narrowSeed a b y) 0 x := by
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  have hc : Continuous (fun z : ℝ => |1024*(z-a)|) := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hx] with z hz
  simp [narrowSeed, seedBump, not_lt.mpr hz.le]

private theorem paired_seed_active {a₁ b₁ a₂ b₂ y x : ℝ}
    (h₁ : |1024*(x-a₁)| < 1) (h₂ : 1 < |1024*(x-a₂)|) :
    HasDerivAt (pairedSeed a₁ b₁ a₂ b₂ y)
      (seedSlope (1024*(x-a₁))*seedBump (y-b₁)/16) x := by
  simpa only [pairedSeed, add_zero] using
    (narrow_seed_active (b := b₁) (y := y) h₁).add (narrow_seed_inactive (b := b₂) (y := y) h₂)

theorem paired_seed_velocity_derivative (U : ℝ → ℝ) {a₁ b₁ a₂ b₂ y x d : ℝ}
    (hU : HasDerivAt U d x) (h₁ : |1024*(x-a₁)| < 1) (h₂ : 1 < |1024*(x-a₂)|) :
    HasDerivAt (fun z => U z + deriv (pairedSeed a₁ b₁ a₂ b₂ y) z)
      (d+64*seedCurvature (1024*(x-a₁))*seedBump (y-b₁)) x := by
  have h := (seed_slope_hasDerivAt h₁).comp x (((hasDerivAt_id x).sub_const a₁).const_mul 1024)
  apply HasDerivAt.congr_of_eventuallyEq
    (f := fun z => U z+seedSlope (1024*(z-a₁))*seedBump (y-b₁)/16)
  · convert hU.add ((h.mul_const (seedBump (y-b₁))).div_const 16) using 1
    ring
  · have hc (a : ℝ) : Continuous (fun z : ℝ => |1024*(z-a)|) := by fun_prop
    filter_upwards [(hc a₁).continuousAt.eventually_lt continuousAt_const h₁,
      continuousAt_const.eventually_lt (hc a₂).continuousAt h₂] with z hz₁ hz₂
    rw [(paired_seed_active hz₁ hz₂).deriv]

private theorem paired_seed_exchange (a₁ b₁ a₂ b₂ y : ℝ) :
    pairedSeed a₁ b₁ a₂ b₂ y = pairedSeed a₂ b₂ a₁ b₁ y := by
  funext z
  exact add_comm _ _

private theorem center_compression (U : ℝ → ℝ) {a b A B d : ℝ}
    (hsep : 1 < |1024*(a-A)|) (hU : HasDerivAt U d a) (hd : d < 1) :
    deriv (fun z => U z+deriv (pairedSeed a b A B b) z) a = d-128*Real.exp (-2) ∧
    deriv (fun z => U z+deriv (pairedSeed a b A B b) z) a < -15 := by
  have h := (paired_seed_velocity_derivative (a₁ := a) (b₁ := b) (b₂ := B) (y := b) U hU
    (by simp) hsep).deriv
  rw [h]
  norm_num [seedCurvature, seedCoord, seedBump]
  have he : Real.exp (-1)*Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  have hb := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)) 64
  rw [← Real.exp_nat_mul] at hb
  norm_num at hb
  have h8 : 1/8 < Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith
  constructor <;> nlinarith only [he, hd, h8]

/-- The two distinct centers of the specified potential, including
    the small transverse displacement, both start in compression. -/
theorem paired_seed_centers_compress (U : ℝ → ℝ) (a₁ b₁ a₂ b₂ : ℝ) {d₁ d₂ : ℝ}
    (hsep : 1 < |1024*(a₁-a₂)|)
    (h₁ : HasDerivAt U d₁ a₁) (h₂ : HasDerivAt U d₂ a₂) (hd₁ : d₁ < 1) (hd₂ : d₂ < 1) :
    let v := fun y x => U x+deriv (pairedSeed a₁ b₁ a₂ b₂ y) x
    (deriv (v b₁) a₁ = d₁-128*Real.exp (-2) ∧ deriv (v b₁) a₁ < -15) ∧
    (deriv (v b₂) a₂ = d₂-128*Real.exp (-2) ∧ deriv (v b₂) a₂ < -15) := by
  dsimp only
  constructor
  · exact center_compression U hsep h₁ hd₁
  · rw [paired_seed_exchange]
    exact center_compression U (by simpa only [abs_mul, abs_sub_comm a₂ a₁] using hsep) h₂ hd₂

theorem paired_seed_gap (U : ℝ → ℝ) (y : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-3/2-1/2048:ℝ) (-3/2+1/2048)) :
    U x+deriv (pairedSeed (-769/512) (79/8) (-767/512) (81/8) y) x = U x := by
  have h₁ : 1 < |1024*(x-(-769/512))| := lt_abs.mpr (Or.inl (by linarith [hx.1]))
  have h₂ : 1 < |1024*(x-(-767/512))| := lt_abs.mpr (Or.inr (by linarith [hx.2]))
  have h := (narrow_seed_inactive (b := 79/8) (y := y) h₁).add
    (narrow_seed_inactive (b := 81/8) (y := y) h₂)
  change HasDerivAt (pairedSeed (-769/512) (79/8) (-767/512) (81/8) y) _ x at h
  simp [h.deriv]

private theorem paired_seed_interior_bound {a₁ b₁ a₂ b₂ y x : ℝ}
    (h₁ : |1024*(x-a₁)| < 1) (h₂ : 1 < |1024*(x-a₂)|) :
    |deriv (pairedSeed a₁ b₁ a₂ b₂ y) x| ≤ Real.exp (-3)/2 := by
  have hβ := seed_slope_amplitude (1024*(x-a₁))
  rw [(seed_bump_hasDerivAt h₁).deriv] at hβ
  rw [(paired_seed_active h₁ h₂).deriv, abs_div, abs_mul, abs_of_nonneg (seed_value_bounds _).1,
    abs_of_pos (by norm_num : (0:ℝ) < 16)]
  have he : Real.exp (-2)*Real.exp (-1) = Real.exp (-3) := by rw [← Real.exp_add]; norm_num
  have hb := mul_le_mul hβ (seed_value_bounds (y-b₁)).2 (seed_value_bounds _).1
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (Real.exp_pos _).le)
  nlinarith only [he,hb]

/-- The bound is global, including points exactly at the edge of a
    bump. With disjoint interiors only one pulse contributes. -/
theorem paired_seed_global_amplitude (a₁ b₁ a₂ b₂ y x : ℝ)
    (hsep : 2 < |1024*(a₁-a₂)|) :
    |deriv (pairedSeed a₁ b₁ a₂ b₂ y) x| ≤ Real.exp (-3)/2 ∧
    |deriv (pairedSeed a₁ b₁ a₂ b₂ y) x| < 1/8 := by
  have hout {a A : ℝ} (h : |1024*(x-a)| < 1) (hg : 2 < |1024*(a-A)|) :
      1 < |1024*(x-A)| := by
    by_contra! hn
    have he := abs_sub (1024*(x-A)) (1024*(x-a))
    rw [show 1024*(x-A)-1024*(x-a)=1024*(a-A) by ring] at he
    linarith only [he,hg,h,hn]
  have hb : |deriv (pairedSeed a₁ b₁ a₂ b₂ y) x| ≤ Real.exp (-3)/2 := by
    by_cases h₁ : |1024*(x-a₁)| < 1
    · exact paired_seed_interior_bound h₁ (hout h₁ hsep)
    by_cases h₂ : |1024*(x-a₂)| < 1
    · rw [paired_seed_exchange]
      have hrev : 2 < |1024*(a₂-a₁)| := by simpa only [abs_mul, abs_sub_comm a₂ a₁] using hsep
      exact paired_seed_interior_bound h₂ (hout h₂ hrev)
    have hz : pairedSeed a₁ b₁ a₂ b₂ y x = 0 := by simp [pairedSeed,narrowSeed,seedBump,h₁,h₂]
    have hm : IsMinOn (pairedSeed a₁ b₁ a₂ b₂ y) Set.univ x := by
      intro z _
      rw [hz]
      change 0 ≤ narrowSeed a₁ b₁ y z + narrowSeed a₂ b₂ y z
      apply add_nonneg <;> exact div_nonneg (mul_nonneg (seed_value_bounds _).1 (seed_value_bounds _).1)
        (by norm_num)
    rw [(hm.isLocalMin (by simp)).deriv_eq_zero, abs_zero]
    positivity
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  refine ⟨hb, hb.trans_lt ?_⟩
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).2
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  linarith

/-- On the common row y=10 choose the samples at scaled coordinates
    -1/4 in the left pulse and +1/4 in the right pulse. The initial
    characteristic velocities at these two distinct points approach. -/
theorem paired_seed_initial_approach (U d : ℝ → ℝ)
    (hd : ∀ s ∈ Set.Icc (-6153/4096:ℝ) (-6135/4096), HasDerivAt U (d s) s ∧ d s ≤ 1) :
    let v := fun x => U x+deriv (pairedSeed (-769/512) (79/8) (-767/512) (81/8) 10) x
    1/300 < v (-6153/4096)-v (-6135/4096) := by
  have hl := (paired_seed_active (a₁ := -769/512) (b₁ := 79/8) (a₂ := -767/512) (b₂ := 81/8)
    (y := 10) (x := -6153/4096) (by norm_num [abs_lt]) (by norm_num [lt_abs])).deriv
  have hr := (paired_seed_active (a₁ := -767/512) (b₁ := 81/8) (a₂ := -769/512) (b₂ := 79/8)
    (y := 10) (x := -6135/4096) (by norm_num [abs_lt]) (by norm_num [lt_abs])).deriv
  rw [paired_seed_exchange] at hr
  norm_num [seedBump, seedCoord, seedSlope, abs_lt] at hl hr
  have hu := (convex_Icc (-6153/4096:ℝ) (-6135/4096)).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hd s (interior_subset hs)).1.deriv]; exact (hd s (interior_subset hs)).2)
    _ (Set.left_mem_Icc.mpr (by norm_num)) _ (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have he : Real.exp (-(16/15))*Real.exp (-(64/63)) = Real.exp (-(656/315)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 41/1260) (by norm_num)) 64
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  have h9 : 1/9 < Real.exp (-(656/315)) := by
    rw [Real.exp_neg, div_lt_iff₀ (by norm_num : (0:ℝ) < 9), inv_mul_eq_div,
      lt_div_iff₀ (Real.exp_pos _)]
    linarith
  dsimp only
  simp only [neg_div] at hu ⊢
  rw [hl, hr]
  nlinarith only [hu,he,h9]

/-- Subtract the remaining nonnegative adverse-forcing budget from
    compression. Its monotone compensated value dominates the
    autonomous Riccati blow-up clock on the entire classical interval. -/
theorem remaining_budget_riccati_lifespan (m b dm db : ℝ → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (h₀ : 0 < m 0-b 0)
    (hm : ∀ s ∈ Set.Icc 0 T, HasDerivAt m (dm s) s)
    (hb : ∀ s ∈ Set.Icc 0 T, HasDerivAt b (db s) s)
    (hremain : ∀ s ∈ Set.Icc 0 T, 0 ≤ b s)
    (hforce : ∀ s ∈ Set.Icc 0 T, (m s)^2 ≤ dm s-db s) :
    T < (m 0-b 0)⁻¹ := by
  let n := fun s => m s-b s
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt n (dm s-db s) s :=
    (hm s hs).sub (hb s hs)
  have hmono : MonotoneOn n (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s (interior_subset hs)).deriv]
    exact (sq_nonneg _).trans (hforce s (interior_subset hs))
  have hpos (s : ℝ) (hs : s ∈ Set.Icc 0 T) : 0 < n s :=
    h₀.trans_le (hmono (Set.left_mem_Icc.mpr hT) hs hs.1)
  have hclock (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt (fun z => (n z)⁻¹+z) (-(dm s-db s)/(n s)^2+1) s :=
    ((hd s hs).inv (hpos s hs).ne').add (hasDerivAt_id s)
  have ha : AntitoneOn (fun z => (n z)⁻¹+z) (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hclock s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hclock s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hz : s ∈ Set.Icc 0 T := interior_subset hs
    rw [(hclock s hz).deriv]
    have hmge : n s ≤ m s := sub_le_self _ (hremain s hz)
    have hnsq := sq_le_sq' (by linarith [hpos s hz] : -m s ≤ n s) hmge
    have hdiv := (div_le_iff₀ (sq_pos_of_pos (hpos s hz))).mpr
      (by linarith [hforce s hz] : -(dm s-db s) ≤ -1*(n s)^2)
    linarith only [hdiv]
  have he := ha (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  change (n T)⁻¹+T ≤ (n 0)⁻¹+0 at he
  change T < (n 0)⁻¹
  linarith [inv_pos.mpr (hpos T (Set.right_mem_Icc.mpr hT))]

/-- On the transverse line through either longitudinal center, the
    initial longitudinal velocity is constant as a function of y.
    Hence this transverse curvature contributes zero to initial forcing. -/
theorem paired_center_transverse_curvature (U : ℝ → ℝ) {a b A B : ℝ}
    (hsep : 1 < |1024*(a-A)|) (y : ℝ) :
    let row := fun η => U a+deriv (pairedSeed a b A B η) a
    (∀ η, row η = U a) ∧ deriv (deriv row) y = 0 := by
  have hr (η : ℝ) : U a+deriv (pairedSeed a b A B η) a = U a := by
    rw [(paired_seed_active (a₁ := a) (b₁ := b) (a₂ := A) (b₂ := B) (y := η) (x := a)
      (by simp) hsep).deriv]
    simp [seedSlope]
  refine ⟨hr,?_⟩
  have he : (fun η => U a+deriv (pairedSeed a b A B η) a) = (fun _ : ℝ => U a) := funext hr
  rw [he]
  simp

/-- At fixed time and x, differentiate ut+u*ux=H on the actual y
    slice. Smooth mixed derivatives identify the resulting coordinates
    with the derivatives used along a longitudinal characteristic. -/
theorem transverse_momentum_rows (u p ut H b px h : ℝ → ℝ) {y c pyy hyy : ℝ}
    (hpde : ∀ z, ut z = H z-u z*p z)
    (hu : ∀ z, HasDerivAt u (b z) z) (hp : ∀ z, HasDerivAt p (px z) z)
    (hH : ∀ z, HasDerivAt H (h z) z)
    (hb : HasDerivAt b c y) (hpx : HasDerivAt px pyy y) (hh : HasDerivAt h hyy y) :
    deriv ut y+u y*px y = h y-b y*p y ∧
    deriv (deriv ut) y+u y*pyy = hyy-c*p y-2*b y*px y := by
  have he : ut = fun z => H z-u z*p z := funext hpde
  have hd : deriv ut = fun z => h z-(b z*p z+u z*px z) := by
    funext z
    rw [he, ((hH z).sub ((hu z).mul (hp z))).deriv]
  have hdd := (hh.sub ((hb.mul (hp y)).add ((hu y).mul hpx))).deriv
  rw [hd, hdd]
  constructor <;> ring

/-- Transporting b and c by the Jacobian removes their respective
    compression terms. Both equalities are derivatives of functions. -/
theorem transverse_jacobian_products (J b c : ℝ → ℝ) {t m hy hyy bx : ℝ}
    (hJ : HasDerivAt J (-m*J t) t)
    (hb : HasDerivAt b (m*b t+hy) t)
    (hc : HasDerivAt c (m*c t-2*b t*bx+hyy) t) :
    HasDerivAt (fun s => J s*b s) (J t*hy) t ∧
    HasDerivAt (fun s => J s*c s) (J t*(hyy-2*b t*bx)) t := by
  constructor
  · convert hJ.mul hb using 1
    ring
  · convert hJ.mul hc using 1
    ring

/-- Write B=J*c, S=Hyy-2*b*bx. Testing the exact equations against
    the linear and quadratic backward weights avoids division by J. -/
theorem curvature_kernel_derivatives (J V B : ℝ → ℝ) {s t Q S : ℝ}
    (hJ : HasDerivAt J (V s) s) (hV : HasDerivAt V (-B s-J s*Q) s)
    (hB : HasDerivAt B (J s*S) s) :
    HasDerivAt (fun z => V z-(t-z)*B z) (-J s*Q-(t-s)*J s*S) s ∧
    HasDerivAt (fun z => J z+(t-z)*V z-(t-z)^2*B z/2)
      (-(t-s)*J s*Q-(t-s)^2*J s*S/2) s := by
  have hw := (hasDerivAt_id s).const_sub t
  constructor
  · convert hV.sub (hw.mul hB) using 1
    simp only [id_eq]
    ring
  · convert (hJ.add (hw.mul hV)).sub (((hw.pow 2).mul hB).div_const 2) using 1
    simp only [id_eq]
    ring

private theorem below_of_strict_prefix (V : ℝ → ℝ) {T k : ℝ}
    (hc : ContinuousOn V (Set.Icc 0 T)) (h₀ : V 0 < k)
    (hstep : ∀ t ∈ Set.Icc 0 T, (∀ s ∈ Set.Icc 0 t, V s ≤ k) → V t < k) :
    ∀ t ∈ Set.Icc 0 T, V t < k := by
  intro t ht
  by_contra! hbad
  let Z := Set.Icc 0 T ∩ V ⁻¹' {k}
  have hs : IsClosed Z := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton)
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.1 (hc.mono hsub)
    (show k ∈ Set.Icc (V 0) (V t) from ⟨h₀.le,hbad⟩)
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset hs (fun _ h => h.1)
  obtain ⟨z,hz⟩ := hZ.exists_isLeast ⟨r,hsub hr,he⟩
  obtain ⟨hzI,hzE⟩ := hz.1
  change V z = k at hzE
  have hpre (s : ℝ) (hsi : s ∈ Set.Icc 0 z) : V s ≤ k := by
    by_contra! hv
    have hh : Set.Icc 0 s ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right (hsi.2.trans hzI.2)
    obtain ⟨q,hq,eq⟩ := intermediate_value_Icc hsi.1 (hc.mono hh)
      (show k ∈ Set.Icc (V 0) (V s) from ⟨h₀.le,hv.le⟩)
    have hmin := hz.2 (show q ∈ Z from ⟨hh hq,eq⟩)
    have hsz := le_antisymm hsi.2 (hmin.trans hq.2)
    rw [hsz,hzE] at hv
    exact lt_irrefl _ hv
  exact (hstep z hzI hpre).ne hzE

/-- A weighted bound on the adverse source closes the velocity gate by
    first contact. The hypotheses do not ask for J≤1 or for V to stay
    below its exit value. Q need have the favorable sign only while
    the comparison compression threshold is met. -/
theorem curvature_source_bootstrap (J V B S Q A : ℝ → ℝ) {T k D : ℝ}
    (hT : 0 ≤ T) (hk : 0 ≤ k) (hD : 0 ≤ D) (hstart : J 0 = 1) (hB₀ : B 0 = 0)
    (hmargin : V 0+D < -k)
    (hJ : ∀ s ∈ Set.Icc 0 T, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 T, HasDerivAt V (-B s-J s*Q s) s)
    (hB : ∀ s ∈ Set.Icc 0 T, HasDerivAt B (J s*S s) s)
    (hpos : ∀ s ∈ Set.Icc 0 T, 0 < J s)
    (hQ : ∀ s ∈ Set.Icc 0 T, V s ≤ -k*J s → 0 ≤ Q s)
    (hc : ContinuousOn A (Set.Icc 0 T))
    (hA : ∀ s ∈ Set.Icc 0 T, 0 ≤ A s ∧ -A s ≤ S s)
    (hbudget : (∫ s in (0:ℝ)..T, (T-s)*A s) ≤ D) :
    (∀ t ∈ Set.Icc 0 T, V t < -k) ∧ J T ≤ 1+T*V 0+T*D/2 := by
  let weight := fun s => (T-s)*A s
  have hwC : ContinuousOn weight (Set.Icc 0 T) :=
    (continuous_const.continuousOn.sub continuous_id.continuousOn).mul hc
  have hw (s : ℝ) (hs : s ∈ Set.Icc 0 T) : 0 ≤ weight s :=
    mul_nonneg (sub_nonneg.mpr hs.2) (hA s hs).1
  have hpart (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (∫ s in (0:ℝ)..t, weight s) ≤ D := by
    have hl : IntervalIntegrable weight MeasureTheory.volume 0 T :=
      ((Set.uIcc_of_le hT) ▸ hwC).intervalIntegrable
    refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ hl).trans hbudget
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) measurableSet_Ioc]
      with s hs using hw s ⟨hs.1.le,hs.2⟩
  have hgate (t : ℝ) (ht : t ∈ Set.Icc 0 T) (hp : ∀ s ∈ Set.Icc 0 t, V s ≤ -k) :
      ∀ s ∈ Set.Icc 0 t, J s ≤ 1 ∧ 0 ≤ Q s ∧ -J s*S s ≤ A s := by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hanti : AntitoneOn J (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs => (hJ s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hJ s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      intro s hs
      rw [(hJ s (hsub (interior_subset hs))).deriv]
      exact (hp s (interior_subset hs)).trans (neg_nonpos.mpr hk)
    intro s hs
    have hh := hanti (Set.left_mem_Icc.mpr ht.1) hs hs.1
    rw [hstart] at hh
    have hz := hsub hs
    refine ⟨hh,hQ s hz ?_,?_⟩
    · have hm := mul_le_mul_of_nonneg_left hh hk
      linarith only [hm,hp s hs]
    · have ha := mul_le_mul_of_nonneg_left (hA s hz).2 (hpos s hz).le
      have hb := mul_le_mul_of_nonneg_right hh (hA s hz).1
      linarith only [ha,hb]
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 T) (t : ℝ) :=
    curvature_kernel_derivatives J V B (t := t) (hJ s hs) (hV s hs) (hB s hs)
  have hstrict := below_of_strict_prefix V
    (fun s hs => (hV s hs).continuousAt.continuousWithinAt)
    (by linarith : V 0 < -k) (by
      intro t ht hp
      have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1
        (fun s hs => (hd s (hsub hs) t).1.continuousAt.continuousWithinAt)
        (fun s hs => (hd s (hsub ⟨hs.1.le,hs.2.le⟩) t).1.hasDerivWithinAt)
        ((hwC.mono hsub).integrableOn_Icc) (by
          intro s hs
          have hz : s ∈ Set.Icc 0 t := ⟨hs.1.le,hs.2.le⟩
          obtain ⟨_,hq,ha⟩ := hgate t ht hp s hz
          have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.2)
          have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 s) (hA s (hsub hz)).1
          change _ ≤ (T-s)*A s
          linarith only [h₁,h₂,mul_nonneg (hpos s (hsub hz)).le hq])
      simp only [hB₀,sub_self,zero_mul,sub_zero,mul_zero] at hi
      linarith only [hi,hpart t ht,hmargin])
  refine ⟨hstrict,?_⟩
  have hin := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
    (fun s hs => (hd s hs T).2.continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1.le,hs.2.le⟩ T).2.hasDerivWithinAt)
    ((continuous_const.continuousOn.mul hwC :
      ContinuousOn (fun s => (T/2)*weight s) (Set.Icc 0 T)).integrableOn_Icc) (by
      intro s hs
      have hz : s ∈ Set.Icc 0 T := ⟨hs.1.le,hs.2.le⟩
      obtain ⟨_,hq,ha⟩ := hgate T (Set.right_mem_Icc.mpr hT) (fun z hz => (hstrict z hz).le) s hz
      have h₁ := mul_le_mul_of_nonneg_left ha (sq_nonneg (T-s))
      have h₂ := mul_le_mul_of_nonneg_right (show T-s ≤ T by linarith [hz.1]) (hw s hz)
      dsimp [weight] at h₂ ⊢
      linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hz.2) (mul_nonneg (hpos s hz).le hq)])
  simp only [hstart,hB₀,sub_self,sub_zero,zero_mul,mul_zero,zero_div,zero_pow,
    OfNat.ofNat_ne_zero,add_zero,intervalIntegral.integral_const_mul] at hin
  have hfinal := mul_le_mul_of_nonneg_left (hpart T (Set.right_mem_Icc.mpr hT)) (by linarith : 0 ≤ T/2)
  linarith only [hin,hfinal]

/-- For a positive inverse slope z, the integrating factor exp(-A)
    closes a conditional derivative inequality up to its first exit.
    Keeping cumulative adverse curvature below a gives this strictly
    finite upper bound on the classical positive-inverse-slope lifetime. -/
theorem inverse_slope_budget_lifespan (z A dz dA : ℝ → ℝ) {T a k : ℝ}
    (hT : 0 ≤ T) (hA₀ : A 0 = 0) (hgate : Real.exp a*z 0 < k)
    (hz : ∀ s ∈ Set.Icc 0 T, HasDerivAt z (dz s) s)
    (hA : ∀ s ∈ Set.Icc 0 T, HasDerivAt A (dA s) s)
    (hpos : ∀ s ∈ Set.Icc 0 T, 0 < z s)
    (hcap : ∀ s ∈ Set.Icc 0 T, A s ≤ a)
    (hforce : ∀ s ∈ Set.Icc 0 T, z s ≤ k → dz s ≤ -1+dA s*z s) :
    (∀ t ∈ Set.Icc 0 T, z t < k) ∧ T < Real.exp a*z 0 := by
  let P := fun s => z s*Real.exp (-A s)+s*Real.exp (-a)
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt P
      (Real.exp (-A s)*(dz s-dA s*z s)+Real.exp (-a)) s := by
    convert ((hz s hs).mul (hA s hs).neg.exp).add ((hasDerivAt_id s).mul_const (Real.exp (-a))) using 1
    ring
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 T) (hh : ∀ s ∈ Set.Icc 0 t, z s ≤ k) :
      z t+t ≤ Real.exp a*z 0 := by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have ha : AntitoneOn P (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      intro s hs
      have hsi : s ∈ Set.Icc 0 t := interior_subset hs
      have he := Real.exp_le_exp.mpr (neg_le_neg (hcap s (hsub hsi)))
      rw [(hd s (hsub hsi)).deriv]
      have hsrc := mul_le_mul_of_nonneg_left (hforce s (hsub hsi) (hh s hsi)) (Real.exp_pos (-A s)).le
      nlinarith only [he,hsrc]
    have he := ha (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
    dsimp [P] at he
    rw [hA₀,neg_zero,Real.exp_zero,mul_one,zero_mul,add_zero] at he
    have hcomp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hcap t ht))) (hpos t ht).le
    have hscale : (z t+t)/Real.exp a ≤ z 0 := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      linarith only [he,hcomp]
    simpa only [mul_comm (z 0)] using (div_le_iff₀ (Real.exp_pos _)).mp hscale
  have ha : 0 ≤ a := hA₀ ▸ hcap 0 (Set.left_mem_Icc.mpr hT)
  have hz₀ := hpos 0 (Set.left_mem_Icc.mpr hT)
  have h₀ : z 0 < k := (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp ha) hz₀.le :
    z 0 ≤ Real.exp a*z 0).trans_lt hgate
  have hstrict := below_of_strict_prefix z
    (fun s hs => (hz s hs).continuousAt.continuousWithinAt) h₀ (by
      intro t ht hp
      have h := hbound t ht hp
      linarith only [h,ht.1,hgate])
  refine ⟨hstrict,?_⟩
  have ht := Set.right_mem_Icc.mpr hT
  have h := hbound T ht (fun s hs => (hstrict s hs).le)
  linarith only [h,hpos T ht]

/-- Liouville's identity for the actual determinant of the two-column
    variational system in the (w,y) coordinates of a corrected ray. -/
theorem corrected_flow_determinant (a b c d : ℝ → ℝ) {t Bw By pw K : ℝ}
    (ha : HasDerivAt a (Bw*a t+By*c t) t) (hb : HasDerivAt b (Bw*b t+By*d t) t)
    (hc : HasDerivAt c (-2*pw*a t-2*K*c t) t) (hd : HasDerivAt d (-2*pw*b t-2*K*d t) t) :
    HasDerivAt (fun s => a s*d s-b s*c s) ((Bw-2*K)*(a t*d t-b t*c t)) t := by
  convert (ha.mul hd).sub (hb.mul hc) using 1
  ring

/-- In z/L the geometric curvature cancels. Weighting the actual area
    by exp(-2P), where P'=C, also removes the chemical term, including
    when C changes sign. -/
theorem corrected_flow_area_identities (z L P : ℝ → ℝ) {t K C : ℝ}
    (hz : HasDerivAt z (-1-(K+C)*z t) t)
    (hL : HasDerivAt L ((C-K)*L t) t) (hP : HasDerivAt P C t) (hn : L t ≠ 0) :
    HasDerivAt (fun s => z s*L s) (-L t-2*K*(z t*L t)) t ∧
    HasDerivAt (fun s => z s/L s) (-(L t)⁻¹-2*C*(z t/L t)) t ∧
    HasDerivAt (fun s => z s/(Real.exp (-2*P s)*L s))
      (-(Real.exp (-2*P t)*L t)⁻¹) t := by
  refine ⟨?_,?_,?_⟩
  · convert hz.mul hL using 1
    ring
  · convert hz.div hL hn using 1
    field_simp [hn]
    all_goals ring
  · have hY := ((hP.const_mul (-2)).exp).mul hL
    convert hz.div hY (mul_ne_zero (Real.exp_ne_zero _) hn) using 1
    field_simp [Real.exp_ne_zero,hn]
    all_goals ring

private theorem area_cost_of_clock (Y : ℝ → ℝ) {T Z : ℝ} (hT : 0 < T) (hZ : 0 < Z)
    (hpos : ∀ s ∈ Set.Icc 0 T, 0 < Y s) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hstrict : (∫ s in (0:ℝ)..T, (Y s)⁻¹) < Z) :
    T^2 < Z*(∫ s in (0:ℝ)..T, Y s) := by
  have hI := Set.uIcc_of_le hT.le
  have hinv : ContinuousOn (fun s => (Y s)⁻¹) (Set.Icc 0 T) :=
    hY.inv₀ (fun s hs => (hpos s hs).ne')
  let k := T/Z
  have hlin := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.le
    (continuous_const.intervalIntegrable 0 T)
    ((hI ▸ hY.add (continuous_const.continuousOn.mul hinv) :
      ContinuousOn (fun s => Y s+k^2*(Y s)⁻¹) (Set.uIcc 0 T)).intervalIntegrable)
    (fun s hs => show 2*k ≤ Y s+k^2*(Y s)⁻¹ by
      rw [← div_eq_mul_inv, ← sub_le_iff_le_add', le_div_iff₀ (hpos s hs)]
      nlinarith only [sq_nonneg (Y s-k)])
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hI ▸ hY).intervalIntegrable
    ((hI ▸ continuous_const.continuousOn.mul hinv).intervalIntegrable),
    intervalIntegral.integral_const_mul] at hlin
  simp only [sub_zero, smul_eq_mul] at hlin
  have hk : 0 < k := div_pos hT hZ
  have h := mul_lt_mul_of_pos_left hstrict (sq_pos_of_pos hk)
  have he : k*Z = T := div_mul_cancel₀ _ hZ.ne'
  have he₂ : k^2*Z = k*T := by linear_combination k*he
  rw [he₂] at h
  have hfin : k*T < ∫ s in (0:ℝ)..T, Y s := by linarith only [h,hlin]
  have hbad := mul_lt_mul_of_pos_left hfin hZ
  calc T^2 = Z*(k*T) := by linear_combination -T*he
       _ < _ := hbad

/-- A positive regular ray consumes inverse effective area. Optimizing
    2k ≤ Y+k²/Y gives the sharp mean-area requirement T² < Z ∫Y. -/
theorem regular_ray_area_cost (z Y : ℝ → ℝ) {T Z : ℝ} (hT : 0 < T) (hZ : 0 < Z)
    (hpos : ∀ s ∈ Set.Icc 0 T, 0 < Y s) (hzT : 0 < z T)
    (hstart : z 0/Y 0 ≤ Z) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hclock : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun r => z r/Y r) (-(Y s)⁻¹) s) :
    T^2 < Z*(∫ s in (0:ℝ)..T, Y s) := by
  have hI := Set.uIcc_of_le hT.le
  have hinv := hY.inv₀ (fun s hs => (hpos s hs).ne')
  have htime := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hclock s (hI ▸ hs)) ((hI ▸ hinv.neg).intervalIntegrable)
  rw [intervalIntegral.integral_neg] at htime
  apply area_cost_of_clock Y hT hZ hpos hY
  linarith only [htime,hstart,div_pos hzT (hpos T (Set.right_mem_Icc.mpr hT.le))]

/-- With y fixed, the moving velocity-level endpoint has physical
    speed w+p². The input derivative of χ is its full differential in
    (time,velocity), evaluated along the endpoint satisfying w'=B. -/
theorem fixed_row_endpoint_derivative (χ : ℝ × ℝ → ℝ) (w : ℝ → ℝ)
    (D : (ℝ × ℝ) →L[ℝ] ℝ) {t B p : ℝ} (hw : HasDerivAt w B t)
    (hχ : HasFDerivAt χ D (t,w t))
    (hpde : D (1,0)+B*D (0,1)=w t+p^2) :
    HasDerivAt (fun s => χ (s,w s)) (w t+p^2) t := by
  have he : ((1,B) : ℝ × ℝ) = (1,0)+B • (0,1) := by ext <;> simp
  have hwc : HasDerivAt (fun s : ℝ => (s,w s)) (1,B) t := by
    simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk hw.hasFDerivAt).hasDerivAt
  have hd := hχ.comp_hasDerivAt (f := fun s => (s,w s)) t hwc
  convert hd using 1
  rw [he,map_add,map_smul]
  exact hpde.symm

/-- The transported compression density L/z cancels the curvature
    even without a pointwise lower bound on compression. -/
theorem flow_compression_density (L z : ℝ → ℝ) {t K C g j R : ℝ}
    (hz : HasDerivAt z (-1-(K+C)*z t) t)
    (hL : HasDerivAt L ((C-K)*L t) t) (hn : z t ≠ 0)
    (hC : C = R*(g+j*R*z t)/2) :
    HasDerivAt (fun s => L s/z s)
      (L t*((z t)⁻¹^2 + g*R*(z t)⁻¹ + j*R^2)) t := by
  convert hL.div hz hn using 1
  rw [hC]
  field_simp [hn]
  all_goals ring

/-- The mass M and area A of a material tube obey a scalar restriction
    whenever the averaged density inequality M' ≥ M²/A−cA holds.
    Subtract the remaining adverse area c∫_t^T A before using the
    inverse mass. No pointwise lower bound on the compression occurs. -/
theorem flow_tube_mass_budget (M dM A : ℝ → ℝ) {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hA : Continuous A) (hpos : ∀ s ∈ Set.Icc 0 T, 0 < A s)
    (hM : ∀ s ∈ Set.Icc 0 T, HasDerivAt M (dM s) s)
    (hforce : ∀ s ∈ Set.Icc 0 T, (M s)^2/A s-c*A s ≤ dM s)
    (hstart : 0 < M 0-c*(∫ s in (0:ℝ)..T, A s)) :
    (M 0-c*(∫ s in (0:ℝ)..T, A s))*T^2 < ∫ s in (0:ℝ)..T, A s := by
  let P := fun t : ℝ => ∫ s in (0:ℝ)..t, A s
  let Y := fun t => M t-c*(P T-P t)
  have hP (t : ℝ) : HasDerivAt P (A t) t := intervalIntegral.integral_hasDerivAt_right
    (hA.intervalIntegrable _ _) hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hY (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt Y (dM s+c*A s) s := by
    convert (hM s hs).sub (((hP s).const_sub (P T)).const_mul c) using 1
    ring
  have h₀ : 0 < Y 0 := by simpa [Y,P] using hstart
  have hmono : MonotoneOn Y (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (hY s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hY s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hi := interior_subset hs
    rw [(hY s hi).deriv]
    linarith only [hforce s hi,div_nonneg (sq_nonneg (M s)) (hpos s hi).le]
  have hy (s : ℝ) (hs : s ∈ Set.Icc 0 T) : 0 < Y s :=
    h₀.trans_le (hmono (Set.left_mem_Icc.mpr hT.le) hs hs.1)
  have hle (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Y s ≤ M s := by
    have hb := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := (0:ℝ)) (b := s) (c := T)
      (hA.intervalIntegrable _ _) (hA.intervalIntegrable _ _)
    have hn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hs.2
      (fun r hr => (hpos r ⟨hs.1.trans hr.1,hr.2⟩).le)
    apply sub_le_self
    apply mul_nonneg hc
    dsimp [P]
    linarith only [hb,hn]
  have hinv := hA.continuousOn.inv₀ (fun s hs => (hpos s hs).ne')
  have hbound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT.le
    (fun s hs => ((hY s hs).inv (hy s hs).ne').continuousAt.continuousWithinAt)
    (fun s hs => ((hY s ⟨hs.1.le,hs.2.le⟩).inv (hy s ⟨hs.1.le,hs.2.le⟩).ne').hasDerivWithinAt)
    hinv.neg.integrableOn_Icc (by
      intro s hs
      have hi : s ∈ Set.Icc 0 T := ⟨hs.1.le,hs.2.le⟩
      have hsq := sq_le_sq' (by linarith [hy s hi,hle s hi] : -M s ≤ Y s) (hle s hi)
      have hf := hforce s hi
      have hf' : (Y s)^2/A s ≤ dM s+c*A s :=
        (div_le_div_of_nonneg_right hsq (hpos s hi).le).trans (by linarith only [hf])
      have hmul := (div_le_iff₀ (hpos s hi)).mp hf'
      change -(dM s+c*A s)/(Y s)^2 ≤ -(A s)⁻¹
      rw [div_le_iff₀ (sq_pos_of_pos (hy s hi)), neg_mul, ← one_div, div_mul_eq_mul_div,
        one_mul, neg_le_neg_iff, div_le_iff₀ (hpos s hi)]
      exact hmul)
  rw [intervalIntegral.integral_neg] at hbound
  have hi := area_cost_of_clock A hT (inv_pos.mpr h₀) hpos hA.continuousOn (by
    linarith only [hbound,inv_pos.mpr (hy T (Set.right_mem_Icc.mpr hT.le))])
  rw [inv_mul_eq_div,lt_div_iff₀ h₀] at hi
  simpa [Y,P,mul_comm] using hi

open MeasureTheory in
/-- Fixed-time integral comparison on the material tube. If its mass
    production density dominates m²-c, the integrated production is
    at least M²/A-cA. The affine supporting line to the square suffices. -/
theorem flow_tube_production_bound {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] (m f : ι → ℝ) {c : ℝ}
    (ha : 0 < μ.real Set.univ) (hm : Integrable m μ) (hf : Integrable f μ)
    (hsrc : ∀ᵐ i ∂μ, (m i)^2-c ≤ f i) :
    (∫ i, m i ∂μ)^2/μ.real Set.univ-c*μ.real Set.univ ≤ ∫ i, f i ∂μ := by
  let k := (∫ i, m i ∂μ)/μ.real Set.univ
  have hl : ∀ᵐ i ∂μ, (2*k)*m i-(k^2+c) ≤ f i := by
    filter_upwards [hsrc] with i hi
    nlinarith only [hi,sq_nonneg (m i-k)]
  have hg := integral_mono_ae ((hm.const_mul (2*k)).sub (integrable_const (k^2+c))) hf hl
  change (∫ i, (2*k)*m i-(k^2+c) ∂μ) ≤ ∫ i, f i ∂μ at hg
  rw [integral_sub (hm.const_mul (2*k)) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at hg
  have he : k*μ.real Set.univ = ∫ i, m i ∂μ := div_mul_cancel₀ _ ha.ne'
  have hid : (∫ i, m i ∂μ)^2/μ.real Set.univ = k*(∫ i, m i ∂μ) := by dsimp [k]; ring
  rw [hid]
  nlinarith only [hg, congrArg (fun v => k*v) he]

/-- With initial mean compression above 14, adverse chemical
    coefficient at most 7.4, and mean area at most 1.3 times its
    initial area up to t=0.1, the regular mass budget is impossible. -/
theorem flow_tube_tenth_obstruction {M₀ A₀ I : ℝ} (ha : 0 < A₀)
    (hm : 14*A₀ < M₀) (hi : I ≤ (13/100)*A₀) :
    0 < M₀-(37/5)*I ∧ ¬ ((M₀-(37/5)*I)*(1/10)^2 < I) := by
  constructor <;> linarith

/-- On a fixed transverse row the exact amount of physical width
    consumed between the two moving velocity-level endpoints is the
    integrated velocity gap corrected by the two endpoint slope squares. -/
theorem fixed_row_width_balance (Xlow Xhigh wlow whigh plow phigh : ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hl : ∀ s ∈ Set.Icc 0 T, HasDerivAt Xlow (wlow s+(plow s)^2) s)
    (hh : ∀ s ∈ Set.Icc 0 T, HasDerivAt Xhigh (whigh s+(phigh s)^2) s)
    (hi : IntervalIntegrable (fun s => whigh s-wlow s+(phigh s)^2-(plow s)^2)
      MeasureTheory.volume 0 T) :
    Xlow T-Xhigh T = Xlow 0-Xhigh 0 -
      ∫ s in (0:ℝ)..T, whigh s-wlow s+(phigh s)^2-(plow s)^2 := by
  have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 T) :
      HasDerivAt (fun r => Xhigh r-Xlow r) (whigh s-wlow s+(phigh s)^2-(plow s)^2) s := by
    rw [Set.uIcc_of_le hT] at hs
    convert (hh s hs).sub (hl s hs) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  linarith only [h]

/-- Outward contribution to the energy in x>r(t,y). Here rt and ry
    denote the derivative and transverse slope of that moving graph. -/
def slopingCutFlux (W e z rt ry : ℝ) : ℝ :=
  W*e^2/2+e^3/3-z^2/2-ry*(e*z)-rt*e^2/2

theorem sloping_cut_flux_square (W e z rt ry : ℝ) :
    slopingCutFlux W e z rt ry =
      (W+2*e/3-rt+ry^2)*e^2/2-(z+ry*e)^2/2 := by
  unfold slopingCutFlux
  ring

theorem sloping_cut_flux_dissipation {W e z rt ry : ℝ} (hs : W+2*e/3+ry^2 ≤ rt) :
    slopingCutFlux W e z rt ry ≤ -(z+ry*e)^2/2 := by
  rw [sloping_cut_flux_square]
  have hn : W+2*e/3-rt+ry^2 ≤ 0 := by linarith
  linarith only [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg e)]

/-- The Volterra part of a downstream reaction difference closes in
    quadratic energy. A common upstream endpoint b is essential here. -/
theorem protected_row_reaction_energy (e f : ℝ → ℝ) {a b L K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (he : Continuous e) (hf : Continuous f)
    (hdiff : ∀ s ∈ Set.Icc a b, |f s| ≤ L * |e s|+K*(∫ x in s..b, |e x|)) :
    (∫ s in a..b, e s*f s) ≤ (L+K*(b-a)/2)*(∫ s in a..b, (e s)^2) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let G := fun s : ℝ => ∫ x in s..b, |e x|
  have hd (s : ℝ) : HasDerivAt G (-|e s|) s :=
    intervalIntegral.integral_hasDerivAt_left (he.abs.intervalIntegrable _ _)
      he.abs.stronglyMeasurable.stronglyMeasurableAtFilter he.abs.continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hGb : G b = 0 := by simp [G]
  have hcs := squared_increment_from_derivative G (fun s => -|e s|) a
    (h := b-a) (sub_pos.mpr hlt) hd he.abs.neg
  rw [show a+(b-a) = b by ring,hGb,zero_sub] at hcs
  simp only [neg_sq,sq_abs] at hcs
  have hprim (s : ℝ) : HasDerivAt (fun z => -(G z)^2/2) (|e s| * G s) s := by
    convert (((hd s).pow 2).neg.div_const 2) using 1
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun s _ => hprim s) ((he.abs.mul hG).intervalIntegrable a b)
  rw [hGb] at hint
  have hi₁ := (continuous_const.mul (he.pow 2) : Continuous (fun s => L*(e s)^2)).intervalIntegrable
    (μ := MeasureTheory.volume) a b
  have hi₂ := (continuous_const.mul (he.abs.mul hG) :
    Continuous (fun s => K*(|e s| * G s))).intervalIntegrable (μ := MeasureTheory.volume) a b
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hlt.le
    ((he.mul hf).intervalIntegrable a b) (hi₁.add hi₂) (by
      intro s hs
      have hm := mul_le_mul_of_nonneg_left (hdiff s hs) (abs_nonneg (e s))
      change |e s| * |f s| ≤ |e s| * (L * |e s|+K*G s) at hm
      change e s*f s ≤ L*(e s)^2+K*(|e s| * G s)
      have hsq : L * |e s|^2 = L*(e s)^2 := by rw [sq_abs]
      nlinarith only [le_abs_self (e s*f s),abs_mul (e s) (f s),hsq,hm])
  change (∫ s in a..b, e s*f s) ≤ ∫ s in a..b, L*(e s)^2+K*(|e s| * G s) at hle
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint] at hle
  nlinarith only [hle,mul_le_mul_of_nonneg_left hcs hK]

open MeasureTheory in
/-- Local-in-time Grönwall rigidity, with the actual sloping boundary
    flux integrated over transverse labels. The bulk source estimate
    and the moving-domain energy inequality are explicit inputs. -/
theorem sloping_cut_energy_rigidity {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (E dE bulk : ℝ → ℝ) (W e z rt ry : ℝ → ι → ℝ) {T C : ℝ}
    (hT : 0 ≤ T) (h₀ : E 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (dE t) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    (hcut : ∀ t ∈ Set.Icc 0 T, ∀ᵐ i ∂μ, W t i+2*e t i/3+(ry t i)^2 ≤ rt t i)
    (hbulk : ∀ t ∈ Set.Icc 0 T, bulk t ≤ C*E t)
    (hbal : ∀ t ∈ Set.Icc 0 T, dE t ≤ bulk t +
      ∫ i, slopingCutFlux (W t i) (e t i) (z t i) (rt t i) (ry t i) ∂μ) :
    ∀ t ∈ Set.Icc 0 T, E t = 0 := by
  let P := fun t => Real.exp (-C*t)*E t
  have hP (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt P (Real.exp (-C*t)*(dE t-C*E t)) t := by
    convert (((hasDerivAt_id t).const_mul (-C)).exp).mul (hd t ht) using 1
    simp only [id_eq]
    ring
  have ha : AntitoneOn P (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hP s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hP s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hi := interior_subset hs
    have hnon : (∫ i, slopingCutFlux (W s i) (e s i) (z s i) (rt s i) (ry s i) ∂μ) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hcut s hi] with i h
      change slopingCutFlux _ _ _ _ _ ≤ (0:ℝ)
      exact (sloping_cut_flux_dissipation (z := z s i) h).trans (by nlinarith [sq_nonneg (z s i+ry s i*e s i)])
    rw [(hP s hi).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hbal s hi,hbulk s hi])
  intro t ht
  have h := ha (Set.left_mem_Icc.mpr hT) ht ht.1
  simp only [P,h₀,mul_zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _)) (hpos t ht)

/-- Differentiating in y gives a quadratic energy for q=u_y, h=v_y.
    Its boundary speed coefficient is the actual longitudinal velocity. -/
theorem transverse_gradient_cut {u q h rt ry : ℝ} (hs : u+ry^2 ≤ rt) :
    u*q^2/2-h^2/2-ry*q*h-rt*q^2/2 =
      (u-rt+ry^2)*q^2/2-(h+ry*q)^2/2 ∧
    u*q^2/2-h^2/2-ry*q*h-rt*q^2/2 ≤ -(h+ry*q)^2/2 := by
  have he : u*q^2/2-h^2/2-ry*q*h-rt*q^2/2 = (u-rt+ry^2)*q^2/2-(h+ry*q)^2/2 := by ring
  refine ⟨he,?_⟩
  rw [he]
  have hn : u-rt+ry^2 ≤ 0 := by linarith
  linarith only [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg q)]

/-- Flat active characteristics preserve the favorable reaction sign
    by first contact. This proves a genuine strict lifespan bound from
    the scalar chemical bounds, without assuming compression stays ≥7. -/
theorem flat_active_compression_lifespan (m dm g R jR : ℝ → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (h₀ : 16 < m 0)
    (hm : ∀ s ∈ Set.Icc 0 T, HasDerivAt m (dm s) s)
    (hcoef : ∀ s ∈ Set.Icc 0 T, 2 ≤ g s ∧ 0 ≤ R s ∧ -13 ≤ jR s)
    (hd : ∀ s ∈ Set.Icc 0 T, dm s = (m s)^2+R s*(g s*m s+jR s)/2) :
    (∀ s ∈ Set.Icc 0 T, m 0 ≤ m s) ∧ T < (m 0)⁻¹ ∧ T < 1/16 := by
  have hsrc (s : ℝ) (hs : s ∈ Set.Icc 0 T) (hg : 7 ≤ m s) : (m s)^2 ≤ dm s := by
    obtain ⟨h₁,h₂,h₃⟩ := hcoef s hs
    have hgm := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ m s)
    have hpos : 0 ≤ g s*m s+jR s := by linarith
    rw [hd s hs]
    linarith only [mul_nonneg h₂ hpos]
  have hv (t : ℝ) (ht : t ∈ Set.Icc 0 T) (hg : ∀ s ∈ Set.Icc 0 t, 7 ≤ m s) :
      m 0 ≤ m t := by
    have hsub := Set.Icc_subset_Icc_right (a := 0) ht.2
    have hmono : MonotoneOn m (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs => (hm s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hm s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      intro s hs
      have hi := interior_subset hs
      rw [(hm s (hsub hi)).deriv]
      exact (sq_nonneg _).trans (hsrc s (hsub hi) (hg s hi))
    exact hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
  have hgate := below_of_strict_prefix (fun s => -m s)
    (fun s hs => (hm s hs).neg.continuousAt.continuousWithinAt)
    (by linarith : -m 0 < -7) (by
      intro t ht hp
      have h := hv t ht (fun s hs => neg_le_neg_iff.mp (hp s hs))
      change -m t < -7
      linarith only [h,h₀])
  have hall (s : ℝ) (hs : s ∈ Set.Icc 0 T) : 7 ≤ m s := (neg_lt_neg_iff.mp (hgate s hs)).le
  have hfin := remaining_budget_riccati_lifespan m (fun _ => 0) dm (fun _ => 0) hT
    (by linarith : 0 < m 0-0) hm (fun s _ => hasDerivAt_const s 0) (fun _ _ => le_rfl)
    (fun s hs => by simpa only [sub_zero] using hsrc s hs (hall s hs))
  rw [sub_zero] at hfin
  refine ⟨fun t ht => hv t ht (fun s hs => hall s (Set.Icc_subset_Icc_right ht.2 hs)),hfin,?_⟩
  exact hfin.trans (by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h₀)

/-- If Γ=A' is the physical boundary circulation, initial circulation
    and a bound on Γ' control its full time-weighted area contribution.
    The integral coefficient is 567/20000 = 0.02835. -/
theorem tenth_weighted_circulation_budget (Γ dΓ : ℝ → ℝ) {A₀ : ℝ} (ha : 0 < A₀)
    (hstart : Γ 0 ≤ (67/100)*A₀)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) (1/10), HasDerivAt Γ (dΓ t) t ∧ dΓ t ≤ 150*A₀) :
    (∫ t in (0:ℝ)..(1/10), (1/10-t)*Γ t) ≤ (567/20000)*A₀ ∧
    (∫ t in (0:ℝ)..(1/10), (1/10-t)*Γ t) < (3/100)*A₀ := by
  have hc : ContinuousOn Γ (Set.Icc (0:ℝ) (1/10)) :=
    fun s hs => (hd s hs).1.continuousAt.continuousWithinAt
  have hg (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) (1/10)) : Γ s ≤ (67/100+150*s)*A₀ := by
    have hh := (convex_Icc (0:ℝ) (1/10)).image_sub_le_mul_sub_of_deriv_le hc
      (fun s hs => (hd s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s (interior_subset hs)).1.deriv]; exact (hd s (interior_subset hs)).2)
      0 (by constructor <;> norm_num) s hs hs.1
    nlinarith only [hh,hstart]
  let P := fun s : ℝ => A₀*((67/1000)*s+(1433/200)*s^2-50*s^3)
  have hp (s : ℝ) : HasDerivAt P ((1/10-s)*((67/100+150*s)*A₀)) s := by
    have hi := hasDerivAt_id s
    convert (((hi.const_mul (67/1000)).add ((hi.pow 2).const_mul (1433/200))).sub
      ((hi.pow 3).const_mul 50)).const_mul A₀ using 1
    simp only [id_eq]
    ring
  have hfun : Continuous (fun s : ℝ => (1/10-s)*((67/100+150*s)*A₀)) := by fun_prop
  have hlinear : Continuous (fun s : ℝ => 1/10-s) := by fun_prop
  have hI := Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/10)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0:ℝ) ≤ 1/10)
    ((hI ▸ hlinear.continuousOn.mul hc).intervalIntegrable) (hfun.intervalIntegrable _ _)
    (fun s hs => mul_le_mul_of_nonneg_left (hg s hs) (sub_nonneg.mpr hs.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hp s) (hfun.intervalIntegrable _ _)] at hi
  norm_num [P] at hi
  constructor <;> linarith only [hi,ha]

/-- Construct the Volterra estimate for an active reaction row instead
    of postulating a Lipschitz bound for its whole nonlocal response.
    Both intensities use the same upstream endpoint b. -/
theorem common_endpoint_reaction_difference (u W a G : ℝ → ℝ) {x b L K M N : ℝ}
    (hx : x ≤ b) (hu : Continuous u) (hW : Continuous W) (ha : Continuous a)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : ∀ s ∈ Set.Icc x b, |a (u s)-a (W s)| ≤ L * |u s-W s|)
    (hA : |a (W x)| ≤ M)
    (hG : ∀ p q, |G p-G q| ≤ K * |p-q|)
    (hbound : |G (∫ s in x..b, a (u s))| ≤ N) :
    let I := ∫ s in x..b, a (u s)
    let J := ∫ s in x..b, a (W s)
    |a (u x)*G I-a (W x)*G J| ≤
      (N*L) * |u x-W x| + (M*K*L)*(∫ s in x..b, |u s-W s|) := by
  let I := ∫ s in x..b, a (u s)
  let J := ∫ s in x..b, a (W s)
  have hh : |I-J| ≤ L*(∫ s in x..b, |u s-W s|) := by
    change |(∫ s in x..b, a (u s))-(∫ s in x..b, a (W s))| ≤ _
    rw [← intervalIntegral.integral_sub (μ := MeasureTheory.volume) (f := fun v => a (u v))
      (g := fun v => a (W v)) ((ha.comp hu).intervalIntegrable x b)
      ((ha.comp hW).intervalIntegrable x b), ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs hx).trans
      (intervalIntegral.integral_mono_on hx (((ha.comp hu).sub (ha.comp hW)).abs.intervalIntegrable x b)
        ((continuous_const.mul ((hu.sub hW).abs)).intervalIntegrable x b) hL)
  have hb := (hG I J).trans (mul_le_mul_of_nonneg_left hh hK)
  have h₁ := mul_le_mul (hL x (Set.left_mem_Icc.mpr hx)) hbound (abs_nonneg _) (by
    exact (abs_nonneg _).trans (hL x (Set.left_mem_Icc.mpr hx)))
  have h₂ := mul_le_mul hA hb (abs_nonneg _) hM
  change |a (u x)*G I-a (W x)*G J| ≤ _
  rw [show a (u x)*G I-a (W x)*G J = (a (u x)-a (W x))*G I+a (W x)*(G I-G J) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  change _ ≤ _ at h₁
  dsimp [I] at h₁ ⊢
  nlinarith only [h₁,h₂]

/-- A smooth pinching graph realizing the exact transverse slope
    penalty. The admissible velocity bound is M before the tip time. -/
theorem pinching_cut_derivatives (a b M T t y : ℝ) (ht : t < T) :
    let r := fun s η => a+M*s+(η-b)^2/(4*(T-s))
    HasDerivAt (r t) ((y-b)/(2*(T-t))) y ∧
    HasDerivAt (fun s => r s y) (M+((y-b)/(2*(T-t)))^2) t := by
  have hden : 4*(T-t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr ht.ne')
  constructor
  · convert ((((hasDerivAt_id y).sub_const b).pow 2).div_const (4*(T-t))).const_add (a+M*t) using 1
    simp only [id_eq]
    field_simp [hden,sub_ne_zero.mpr ht.ne']
    all_goals ring
  · have hd := (((hasDerivAt_id t).const_sub T).const_mul 4).inv hden
    have h := (((hasDerivAt_id t).const_mul M).const_add a).add (hd.const_mul ((y-b)^2))
    simpa only [div_eq_mul_inv] using (by
      convert h using 1
      simp only [id_eq]
      field_simp [hden,sub_ne_zero.mpr ht.ne']
      all_goals ring :
      HasDerivAt (fun s => a+M*s+(y-b)^2*(4*(T-s))⁻¹) (M+((y-b)/(2*(T-t)))^2) t)

private theorem motion_increment {f v : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Set.Icc a b, HasDerivAt f (v s) s)
    (hc : ∀ s ∈ Set.Icc a b, v s ≤ C) : f b-f a ≤ C*(b-a) := by
  apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    _ _ (Set.left_mem_Icc.mpr hab) _ (Set.right_mem_Icc.mpr hab) hab
  intro s hs
  rw [(h s (interior_subset hs)).deriv]
  exact hc s (interior_subset hs)

/-- Integrating the actual logarithmic source equation along an ordered spatial row. -/
theorem shoulder_log_rate_bound (R u ux jR : ℝ → ℝ) {a b g : ℝ} (hab : a ≤ b)
    (hR : ∀ s ∈ Set.Icc a b, 0 < R s)
    (hdR : ∀ s ∈ Set.Icc a b, HasDerivAt R (R s*(g*ux s-jR s)) s)
    (hu : ∀ s ∈ Set.Icc a b, HasDerivAt u (ux s) s)
    (hj : ∀ s ∈ Set.Icc a b, -20 ≤ jR s) :
    g*(u a-u b)-20*(b-a) ≤ Real.log (R a)-Real.log (R b) := by
  have h (s : ℝ) (hs : s ∈ Set.Icc a b) :
      HasDerivAt (fun x => Real.log (R x)-g*u x) (-jR s) s := by
    convert ((hdR s hs).log (hR s hs).ne').sub ((hu s hs).const_mul g) using 1
    field_simp [(hR s hs).ne']
  have he := motion_increment hab h (fun s hs => (show -jR s ≤ 20 by linarith [hj s hs]))
  change Real.log (R b)-g*u b-(Real.log (R a)-g*u a) ≤ 20*(b-a) at he
  linarith

/-- Two-sided control of the spatial rate coefficient applies to either ordering of the labels. -/
theorem shoulder_unordered_log_rate_bound (R u ux jR : ℝ → ℝ) {a b g : ℝ}
    (hR : ∀ s ∈ Set.uIcc a b, 0 < R s)
    (hdR : ∀ s ∈ Set.uIcc a b, HasDerivAt R (R s*(g*ux s-jR s)) s)
    (hu : ∀ s ∈ Set.uIcc a b, HasDerivAt u (ux s) s)
    (hj : ∀ s ∈ Set.uIcc a b, |jR s| ≤ 20) :
    g*(u a-u b)-20*|b-a| ≤ Real.log (R a)-Real.log (R b) := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hR hdR hu hj
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact shoulder_log_rate_bound R u ux jR hab hR hdR hu (fun s hs => (abs_le.mp (hj s hs)).1)
  · rw [Set.uIcc_of_ge hba] at hR hdR hu hj
    rw [abs_of_nonpos (sub_nonpos.mpr hba)]
    have h (s : ℝ) (hs : s ∈ Set.Icc b a) :
        HasDerivAt (fun x => g*u x-Real.log (R x)) (jR s) s := by
      convert ((hu s hs).const_mul g).sub ((hdR s hs).log (hR s hs).ne') using 1
      field_simp [(hR s hs).ne']
    have he := motion_increment hba h (fun s hs => (abs_le.mp (hj s hs)).2)
    change (g*u a-Real.log (R a))-(g*u b-Real.log (R b)) ≤ 20*(a-b) at he
    linarith

/-- A cumulative acceleration error E is allowed. The row log estimate is
    required throughout the comparison interval. -/
theorem shoulder_comparison_with_impulse (d G E v e Rl Rr : ℝ → ℝ) {T g B : ℝ}
    (hg : 2 ≤ g) (hd₀ : 0 < d 0) (hG₀ : 14*d 0+B < G 0) (he₀ : E 0=0)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt d (-G s) s)
    (hG : ∀ s ∈ Set.Icc 0 T, HasDerivAt G (v s) s)
    (hE : ∀ s ∈ Set.Icc 0 T, HasDerivAt E (e s) s)
    (hB : ∀ s ∈ Set.Icc 0 T, E s ≤ B)
    (hr : ∀ s ∈ Set.Icc 0 T, 0 < Rl s ∧ 0 < Rr s)
    (hlog : ∀ s ∈ Set.Icc 0 T, g*G s-20*d s ≤ Real.log (Rl s)-Real.log (Rr s))
    (ha : ∀ s ∈ Set.Icc 0 T, (Rl s-Rr s)/2 ≤ v s+e s) :
    ∀ t ∈ Set.Icc 0 T, G 0 ≤ G t+E t ∧ d t ≤ d 0-(G 0-B)*t := by
  let Y := fun s => G s+E s
  have hY (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt Y (v s+e s) s :=
    (hG s hs).add (hE s hs)
  have step (t : ℝ) (ht : t ∈ Set.Icc 0 T)
      (hp : ∀ s ∈ Set.Icc 0 t, 14*d 0+B ≤ Y s) : G 0 ≤ Y t := by
    have sub := Set.Icc_subset_Icc_right (a := 0) ht.2
    have large (s : ℝ) (hs : s ∈ Set.Icc 0 t) : 14*d 0 ≤ G s := by
      have h := hp s hs
      dsimp [Y] at h
      linarith [hB s (sub hs)]
    have inc (s : ℝ) (hs : s ∈ Set.Icc 0 t) : v s+e s ≥ 0 := by
      have sm := Set.Icc_subset_Icc_right (a := 0) hs.2
      have dd := motion_increment hs.1 (fun x hx => hd x (sub (sm hx)))
        (fun x hx => (show -G x ≤ 0 by linarith [large x (sm hx)]))
      have hgG := mul_le_mul_of_nonneg_right hg (by linarith [large s hs] : 0 ≤ G s)
      have lr := hlog s (sub hs)
      have order : Real.log (Rr s) ≤ Real.log (Rl s) := by nlinarith [large s hs]
      have rr := (Real.log_le_log_iff (hr s (sub hs)).2 (hr s (sub hs)).1).mp order
      linarith [ha s (sub hs)]
    have yy := motion_increment ht.1 (fun s hs => (hY s (sub hs)).neg)
      (fun s hs => (neg_nonpos.mpr (inc s hs)))
    change -Y t- -Y 0 ≤ 0*(t-0) at yy
    dsimp [Y] at yy ⊢
    rw [he₀] at yy
    linarith
  have gate := below_of_strict_prefix (fun s => -Y s)
    (fun s hs => (hY s hs).neg.continuousAt.continuousWithinAt)
    (show -Y 0 < -(14*d 0+B) by dsimp [Y]; linarith) (by
      intro t ht hp
      have st := step t ht (fun s hs => neg_le_neg_iff.mp (hp s hs))
      change -Y t < -(14*d 0+B)
      linarith)
  have allG (t : ℝ) (ht : t ∈ Set.Icc 0 T) := step t ht (fun s hs =>
    (neg_lt_neg_iff.mp (gate s (Set.Icc_subset_Icc_right ht.2 hs))).le)
  intro t ht
  refine ⟨allG t ht,?_⟩
  have sub := Set.Icc_subset_Icc_right (a := 0) ht.2
  have dd := motion_increment ht.1 (fun s hs => hd s (sub hs)) (fun s hs => (show
    -G s ≤ -(G 0-B) by have h := allG s (sub hs); dsimp [Y] at h; linarith [hB s (sub hs)]))
  linarith

/-- Ordered-row data are only used until contact; no post-contact sign is assumed. -/
theorem shoulder_first_contact (d G E v e Rl Rr : ℝ → ℝ) {g B : ℝ}
    (hg : 2 ≤ g) (hd₀ : 0 < d 0) (hG₀ : 14*d 0+B < G 0) (he₀ : E 0=0)
    (hd : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), HasDerivAt d (-G s) s)
    (hG : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), HasDerivAt G (v s) s)
    (hE : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), HasDerivAt E (e s) s)
    (hB : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), E s ≤ B)
    (hr : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), 0 < Rl s ∧ 0 < Rr s)
    (hlog : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), 0 ≤ d s →
      g*G s-20*d s ≤ Real.log (Rl s)-Real.log (Rr s))
    (ha : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), (Rl s-Rr s)/2 ≤ v s+e s) :
    ∃ t ∈ Set.Ioc 0 (1/14 : ℝ), d t=0 := by
  by_contra no
  have positive (s : ℝ) (hs : s ∈ Set.Icc 0 (1/14 : ℝ)) : 0 < d s := by
    by_contra! h
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc' hs.1
      (fun x hx => (hd x (Set.Icc_subset_Icc_right hs.2 hx)).continuousAt.continuousWithinAt)
      (show (0:ℝ) ∈ Set.Icc (d s) (d 0) from ⟨h,hd₀.le⟩)
    exact no ⟨r,⟨lt_of_le_of_ne hr.1 (by intro eqr; subst r; linarith),
      hr.2.trans hs.2⟩,eq⟩
  have ht : (1/14 : ℝ) ∈ Set.Icc 0 (1/14 : ℝ) := ⟨by norm_num, le_rfl⟩
  have upper := (shoulder_comparison_with_impulse d G E v e Rl Rr hg hd₀ hG₀ he₀
    hd hG hE hB hr (fun s hs => hlog s hs (positive s hs).le) ha _ ht).2
  linarith [positive _ ht]

/-- The absolute spatial log estimate remains valid for reversed labels. A
    first-exit argument then preserves increasing velocity gap after contact. -/
theorem shoulder_reversed_gap (d G v Rl Rr : ℝ → ℝ) {g : ℝ}
    (hg : 2 ≤ g) (hd₀ : 0 < d 0) (hG₀ : 18*d 0 < G 0)
    (hd : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), HasDerivAt d (-G s) s)
    (hG : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), HasDerivAt G (v s) s)
    (hr : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), 0 < Rl s ∧ 0 < Rr s)
    (hlog : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), g*G s-20*|d s| ≤ Real.log (Rl s)-Real.log (Rr s))
    (ha : ∀ s ∈ Set.Icc 0 (1/14 : ℝ), (Rl s-Rr s)/2 ≤ v s) :
    MonotoneOn G (Set.Icc 0 (1/14 : ℝ)) ∧
    (∀ t ∈ Set.Icc 0 (1/14 : ℝ), d t ≤ d 0-G 0*t) ∧ d (1/16) < -d 0/16 := by
  let V := fun s => 20*|d s|-g*G s
  have start : V 0 < 0 := by
    dsimp [V]
    rw [abs_of_pos hd₀]
    nlinarith only [hG₀,hd₀,mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ G 0)]
  have mono (t : ℝ) (ht : t ∈ Set.Icc 0 (1/14 : ℝ))
      (guard : ∀ s ∈ Set.Icc 0 t, V s ≤ 0) : MonotoneOn G (Set.Icc 0 t) := by
    have sub := Set.Icc_subset_Icc_right (a := 0) ht.2
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hG s (sub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hG s (sub (interior_subset hs))).differentiableAt.differentiableWithinAt)
    intro s hs
    have si := interior_subset hs
    have j := guard s si
    dsimp [V] at j
    have rr := hr s (sub si)
    have lr : Real.log (Rr s) ≤ Real.log (Rl s) := by linarith [hlog s (sub si)]
    rw [(hG s (sub si)).deriv]
    linarith [(Real.log_le_log_iff rr.2 rr.1).mp lr,ha s (sub si)]
  have gate := below_of_strict_prefix V (fun s hs =>
    ((continuousWithinAt_const.mul ((hd s hs).continuousAt.continuousWithinAt.abs)).sub
     (continuousWithinAt_const.mul (hG s hs).continuousAt.continuousWithinAt))) start (by
    intro t ht hp
    have sub := Set.Icc_subset_Icc_right (a := 0) ht.2
    have mm := mono t ht hp
    have left := Set.left_mem_Icc.mpr ht.1
    have right := Set.right_mem_Icc.mpr ht.1
    have hi := mm left right ht.1
    have pos : 0 ≤ G t := by linarith
    have up := motion_increment ht.1 (fun s hs => hd s (sub hs))
      (fun s hs => neg_le_neg (mm left hs hs.1))
    have lo := motion_increment ht.1 (fun s hs => (hd s (sub hs)).neg)
      (fun s hs => (show - -G s ≤ G t by simpa using mm hs right hs.2))
    change -d t- -d 0 ≤ G t*(t-0) at lo
    have scale := mul_le_mul_of_nonneg_left ht.2 pos
    have lower := mul_le_mul_of_nonneg_right hg pos
    change 20*|d t|-g*G t < 0
    rcases le_or_gt 0 (d t) with nonneg | neg
    · rw [abs_of_nonneg nonneg]
      nlinarith only [up,hi,hG₀,hd₀,lower,mul_nonneg ht.1 (by linarith : 0 ≤ G 0)]
    · rw [abs_of_neg neg]
      nlinarith only [lo,scale,lower,hd₀,pos])
  have Tmem : (1/14 : ℝ) ∈ Set.Icc 0 (1/14 : ℝ) := ⟨by norm_num,le_rfl⟩
  have mm := mono _ Tmem (fun s hs => (gate s hs).le)
  have bound (t : ℝ) (ht : t ∈ Set.Icc 0 (1/14 : ℝ)) : d t ≤ d 0-G 0*t := by
    have sub := Set.Icc_subset_Icc_right (a := 0) ht.2
    have up := motion_increment ht.1 (fun s hs => hd s (sub hs))
      (fun s hs => neg_le_neg (mm (Set.left_mem_Icc.mpr Tmem.1) (sub hs) hs.1))
    linarith
  refine ⟨mm,bound,?_⟩
  linarith only [bound (1/16) ⟨by norm_num,by norm_num⟩,hG₀,hd₀]

private theorem motion_upper_taylor (x u a : ℝ → ℝ) {t H : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Set.Icc 0 t, HasDerivAt x (u s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (a s) s)
    (ha : ∀ s ∈ Set.Icc 0 t, a s ≤ H) :
    u t-u 0 ≤ H*t ∧ x t-x 0-t*u 0 ≤ H*t^2/2 := by
  have vel (s : ℝ) (hs : s ∈ Set.Icc 0 t) : u s-u 0 ≤ H*s := by
    have sub := Set.Icc_subset_Icc_right (a := 0) hs.2
    simpa using motion_increment hs.1 (fun q hq => hu q (sub hq)) (fun q hq => ha q (sub hq))
  have bar (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt (fun q => x q-q*u 0-H*q^2/2) (u s-u 0-H*s) s := by
    convert ((hx s hs).sub ((hasDerivAt_id s).mul_const (u 0))).sub
      ((((hasDerivAt_id s).pow 2).const_mul H).div_const 2) using 1
    simp
    ring
  have b := motion_increment ht bar (fun s hs =>
    (show u s-u 0-H*s ≤ 0 by linarith only [vel s hs]))
  change (x t-t*u 0-H*t^2/2)-(x 0-0*u 0-H*0^2/2) ≤ 0*(t-0) at b
  exact ⟨vel t (Set.right_mem_Icc.mpr ht),by linarith⟩

/-- Quantitative comparison of two phase trajectories using their actual
    acceleration discrepancy, including errors in both initial labels. -/
theorem phase_path_stability (x y u v a b : ℝ → ℝ) {t H : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Set.Icc 0 t, HasDerivAt x (u s) s)
    (hy : ∀ s ∈ Set.Icc 0 t, HasDerivAt y (v s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (a s) s)
    (hv : ∀ s ∈ Set.Icc 0 t, HasDerivAt v (b s) s)
    (hab : ∀ s ∈ Set.Icc 0 t, |a s-b s| ≤ H) :
    |(u t-v t)-(u 0-v 0)| ≤ H*t ∧
    |(x t-y t)-(x 0-y 0)-t*(u 0-v 0)| ≤ H*t^2/2 := by
  have upper := motion_upper_taylor _ _ _ ht
    (fun s hs => (hx s hs).sub (hy s hs)) (fun s hs => (hu s hs).sub (hv s hs))
    (fun s hs => (abs_le.mp (hab s hs)).2)
  have lower := motion_upper_taylor _ _ _ ht
    (fun s hs => (hy s hs).sub (hx s hs)) (fun s hs => (hv s hs).sub (hu s hs))
    (fun s hs => (show b s-a s ≤ H by linarith only [(abs_le.mp (hab s hs)).1]))
  exact ⟨abs_le.mpr ⟨by linarith only [lower.1],upper.1⟩,
         abs_le.mpr ⟨by linarith only [lower.2],upper.2⟩⟩

/-- Error radii of two phase trajectories subtract from the reference gap. -/
theorem two_phase_tube_separation {x₁ x₂ y₁ y₂ ε₁ ε₂ δ : ℝ}
    (h₁ : |x₁-y₁| ≤ ε₁) (h₂ : |x₂-y₂| ≤ ε₂) (hgap : δ ≤ y₂-y₁) :
    δ-ε₁-ε₂ ≤ x₂-x₁ := by
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,hgap]

/-- Relative entropy flux out of the right region minus the flux into the left
    region, using a separate comparison state on each side of the graph. -/
def graphRelativeFlux (s b : ℝ) (l r L R : State) : ℝ :=
  slopingCutFlux R.u (r.u-R.u) (r.v-R.v) s b -
    slopingCutFlux L.u (l.u-L.u) (l.v-L.v) s b

/-- Two-sided transverse compatibility is sufficient to identify every
    interface error, even when the graph speed is prescribed independently. -/
theorem graph_relative_flux_decomposition {s b a : ℝ} {l r L R : State}
    (ht : r.v-l.v = -b*(r.u-l.u)) (hT : R.v-L.v = -a*(R.u-L.u)) :
    let d := l.u-r.u
    let D := L.u-R.u
    let q := (l.u+r.u-L.u-R.u)/2
    let h := (l.v+r.v-L.v-R.v)/2+b*q
    graphRelativeFlux s b l r L R =
      -D*q^2/2-(D+2*d)*(d-D)^2/24-D*(b-a)*h+
      (s-(l.u+r.u)/2-b^2)*q*(d-D) := by
  dsimp [graphRelativeFlux,slopingCutFlux]
  rw [show r.v = l.v-b*(r.u-l.u) by linarith only [ht],
      show R.v = L.v-a*(R.u-L.u) by linarith only [hT]]
  ring

/-- The longitudinal Rankine–Hugoniot condition removes the speed error
    from the interface contribution of a genuine downward jump. -/
theorem compressive_graph_relative_flux {s b a : ℝ} {l r L R : State}
    (hjump : Jump s 0 b l r) (hdown : r.u < l.u)
    (hT : R.v-L.v = -a*(R.u-L.u)) :
    let d := l.u-r.u
    let D := L.u-R.u
    let q := (l.u+r.u-L.u-R.u)/2
    let h := (l.v+r.v-L.v-R.v)/2+b*q
    graphRelativeFlux s b l r L R = -D*q^2/2-(D+2*d)*(d-D)^2/24-D*(b-a)*h := by
  have hb := speed hjump hdown.ne
  have hs : s-(l.u+r.u)/2-b^2=0 := by linarith
  simpa only [hs,zero_mul,add_zero] using
    (graph_relative_flux_decomposition (s := s) hjump.transverse hT)

/-- With aligned slopes, two quadratic trace defects are absorbed by the
    interface, uniformly in the mean transverse trace. -/
theorem aligned_compressive_graph_dissipation {s b : ℝ} {l r L R : State}
    (hjump : Jump s 0 b l r) (hdown : r.u < l.u) (href : R.u ≤ L.u)
    (hT : R.v-L.v = -b*(R.u-L.u)) :
    let d := l.u-r.u
    let D := L.u-R.u
    let q := (l.u+r.u-L.u-R.u)/2
    graphRelativeFlux s b l r L R ≤ -D*(q^2/2+(d-D)^2/24) ∧
      graphRelativeFlux s b l r L R ≤ 0 := by
  dsimp only
  rw [compressive_graph_relative_flux hjump hdown hT]
  have hd := mul_nonneg (sub_nonneg.mpr hdown.le) (sq_nonneg ((l.u-r.u)-(L.u-R.u)))
  have hD := sub_nonneg.mpr href
  constructor
  · nlinarith only [hd]
  · nlinarith only [hd,mul_nonneg hD (sq_nonneg ((l.u+r.u-L.u-R.u)/2)),
      mul_nonneg hD (sq_nonneg ((l.u-r.u)-(L.u-R.u)))]

/-- Tilted and planar exact compressive shocks can produce positive relative
    flux for arbitrarily small slope mismatch and bounded states. -/
theorem tilted_compressive_flux_counterexample (b : ℝ) (hb : b ≠ 0) :
    let l : State := ⟨1,-2*b⟩
    let r : State := ⟨-1,0⟩
    let L : State := ⟨1,0⟩
    let R : State := ⟨-1,0⟩
    Jump (b^2) 0 b l r ∧ Jump 0 0 0 L R ∧ r.u < l.u ∧ R.u < L.u ∧
    graphRelativeFlux (b^2) b l r L R = 2*b^2 ∧ 0 < graphRelativeFlux (b^2) b l r L R := by
  dsimp only
  have flux : graphRelativeFlux (b^2) b ⟨1,-2*b⟩ ⟨-1,0⟩ ⟨1,0⟩ ⟨-1,0⟩ = 2*b^2 := by
    unfold graphRelativeFlux slopingCutFlux
    dsimp only
    ring
  refine ⟨⟨by dsimp; ring,by dsimp; ring⟩,⟨by norm_num,by norm_num⟩,
    by norm_num,by norm_num,flux,?_⟩
  rw [flux]
  positivity

/-- Slope-corrected reference traces preserve the mean transverse state.
    Their relative flux has the aligned-slope dissipation. -/
theorem corrected_graph_reference_dissipation {s b a : ℝ} {l r L R : State}
    (hjump : Jump s 0 b l r) (hdown : r.u < l.u) (href : R.u ≤ L.u)
    (hT : R.v-L.v = -a*(R.u-L.u)) :
    let m := (L.u+R.u)/2
    let fix := fun A : State => (⟨A.u,A.v-(b-a)*(A.u-m)⟩ : State)
    (fix L).v+(fix R).v = L.v+R.v ∧ graphRelativeFlux s b l r (fix L) (fix R) ≤ 0 := by
  dsimp only
  constructor
  · ring
  · apply (aligned_compressive_graph_dissipation
      (L := ⟨L.u,L.v-(b-a)*(L.u-(L.u+R.u)/2)⟩)
      (R := ⟨R.u,R.v-(b-a)*(R.u-(L.u+R.u)/2)⟩) hjump hdown href ?_).2
    dsimp only
    linear_combination hT

/-- A fixed one-dimensional profile pulled back by x-X(t,y), with transverse
    comparison field n-X_y*(W-m), satisfies the differential constraint.
    Its moving-frame longitudinal residual contains the speed and curvature
    errors explicitly. -/
theorem corrected_profile_bulk_residual (W : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (p n : ℝ → ℝ)
    {t x y m wt xt py ny : ℝ}
    (hw : HasDerivAt W wt (x-X t y))
    (hxt : HasDerivAt (fun τ => X τ y) xt t)
    (hxy : HasDerivAt (X t) (p y) y)
    (hp : HasDerivAt p py y) (hn : HasDerivAt n ny y) :
    let U := fun τ ξ η => W (ξ-X τ η)
    let V := fun ξ η => n η-p η*(U t ξ η-m)
    deriv (fun ξ => V ξ y) x = deriv (fun η => U t x η) y ∧
      deriv (fun τ => U τ x y) t+U t x y*deriv (fun ξ => U t ξ y) x+
        deriv (fun η => V x η) y-(U t x y-m)*wt =
        (m-xt+(p y)^2)*wt+ny-py*(U t x y-m) := by
  dsimp only
  have hUτ := hw.comp t (hxt.const_sub x)
  have hUx := hw.comp x ((hasDerivAt_id x).sub_const (X t y))
  have hUy := hw.comp y (hxy.const_sub x)
  have hx := ((hUx.sub_const m).const_mul (p y)).const_sub (n y)
  have hy := hn.sub (hp.mul (hUy.sub_const m))
  change deriv (fun ξ => n y-p y*(W (ξ-X t y)-m)) x =
    deriv (fun η => W (x-X t η)) y ∧ _
  rw [show deriv (fun ξ => n y-p y*(W (ξ-X t y)-m)) x = -(p y*(wt*(1-0))) by
    simpa using hx.deriv,show deriv (fun η => W (x-X t η)) y = wt*(-p y) from hUy.deriv]
  constructor
  · ring
  · change deriv (fun τ => W (x-X τ y)) t+W (x-X t y)*deriv (fun ξ => W (ξ-X t y)) x+
      deriv (fun η => n η-p η*(W (x-X t η)-m)) y-(W (x-X t y)-m)*wt = _
    rw [show deriv (fun τ => W (x-X τ y)) t = wt*(-xt) from hUτ.deriv,
        show deriv (fun ξ => W (ξ-X t y)) x = wt*1 from hUx.deriv,
        show deriv (fun η => n η-p η*(W (x-X t η)-m)) y =
          ny-(py*(W (x-X t y)-m)+p y*(wt*(-p y))) from hy.deriv]
    ring

open MeasureTheory in
/-- Pair a spatial primitive error with its trace on an arbitrary finite
    positive measure, including the atoms of the negative longitudinal
    variation. One eighth of the trace square absorbs the mixed term. -/
theorem primitive_variation_pairing {ι κ : Type*} [MeasurableSpace ι] [MeasurableSpace κ]
    (row : Measure ι) (μ : Measure κ) [IsFiniteMeasure row] [IsFiniteMeasure μ]
    (f : ι → ℝ) (h : κ → ℝ) (C : ℝ) (hL : 0 < row.real Set.univ)
    (hf : Integrable (fun x => |f x|) row) (hf₂ : Integrable (fun x => (f x)^2) row)
    (hh : Integrable (fun x => |h x|) μ) (hh₂ : Integrable (fun x => (h x)^2) μ) :
    C*(∫ x, |f x| ∂row)*(∫ x, |h x| ∂μ) ≤
      (∫ x, (h x)^2 ∂μ)/8+2*C^2*row.real Set.univ*μ.real Set.univ*(∫ x, (f x)^2 ∂row) := by
  let A := ∫ x, |f x| ∂row
  have j := flow_tube_production_bound row (fun x => |f x|) (fun x => (f x)^2)
    (c := 0) hL hf hf₂ (Filter.Eventually.of_forall (fun x => by simp))
  simp only [zero_mul,sub_zero] at j
  have rowBound : A^2 ≤ (∫ x, (f x)^2 ∂row)*row.real Set.univ := (div_le_iff₀ hL).mp j
  have point (x : κ) : (C*A)*|h x| ≤ (1/8:ℝ)*(h x)^2+2*C^2*A^2 := by
    nlinarith only [sq_nonneg (|h x|-4*C*A),sq_abs (h x)]
  have hi := integral_mono ((hh.const_mul (C*A))) ((hh₂.const_mul (1/8:ℝ)).add
    (integrable_const (2*C^2*A^2))) point
  change (∫ x, (C*A)*|h x| ∂μ) ≤ (∫ x, (1/8:ℝ)*(h x)^2+2*C^2*A^2 ∂μ) at hi
  rw [integral_add (hh₂.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul,integral_const,smul_eq_mul] at hi
  have weight : 0 ≤ 2*C^2*μ.real Set.univ := by positivity
  change C*A*(∫ x, |h x| ∂μ) ≤ _
  nlinarith only [hi,mul_le_mul_of_nonneg_left rowBound weight]

/-- Chain rules for the two-point increment in base point and separation. -/
theorem row_increment_derivatives (u : ℝ → ℝ) {x h p q : ℝ}
    (hl : HasDerivAt u p x) (hr : HasDerivAt u q (x+h)) :
    HasDerivAt (fun z => u (z+h)-u z) (q-p) x ∧
    HasDerivAt (fun k => u (x+k)-u x) q h := by
  constructor
  · simpa using (hr.comp x ((hasDerivAt_id x).add_const h)).sub hl
  · simpa using (hr.comp h ((hasDerivAt_id h).const_add x)).sub_const (u x)

/-- The transport in the separation variable supplies the Burgers quadratic
    damping when an increment touches a linear modulus. -/
theorem row_increment_contact {h K u ν qt qx qh qxx f : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hx : qx=0) (hk : qh=K) (hxx : qxx ≤ 0)
    (hpde : qt+u*qx+(K*h)*qh=ν*qxx+f) : qt/h ≤ -K^2+f/h := by
  rw [hx,hk] at hpde
  apply (div_le_iff₀ hh).mpr
  rw [add_mul,div_mul_cancel₀ _ hh.ne']
  nlinarith only [hpde,mul_nonpos_of_nonneg_of_nonpos hν hxx]

/-- A rightward switch-off never worsens an upper source-increment bound.
    The estimate includes a threshold attained at either endpoint. -/
theorem downward_switch_source_increment {left right A B L : ℝ}
    (ha : 0 ≤ A) (hL : 0 ≤ L) (hinc : B-A ≤ L)
    (hon : 0 ≤ right → 0 ≤ left) :
    (if 0 ≤ right then B else 0)-(if 0 ≤ left then A else 0) ≤ L := by
  by_cases hr : 0 ≤ right
  · simp [hr,hon hr,hinc]
  · by_cases hl : 0 ≤ left
    · simp [hr,hl]; linarith
    · simpa [hr,hl] using hL

/-- At an upward ignition crossing an arbitrarily small score increment
    can carry the entire jump in the active source. -/
theorem upward_switch_source_jump {ε A : ℝ} (he : 0 < ε) :
    (if 0 ≤ (0:ℝ) then A else 0)-(if 0 ≤ -ε then A else 0)=A := by
  simp [show ¬ 0 ≤ -ε by linarith]

/-- A lower bound on transverse curvature controls the adverse increment
    of transverse divergence by integration of the constraint. -/
theorem transverse_curvature_increment (vy uyy : ℝ → ℝ) {x h C : ℝ} (hh : 0 ≤ h)
    (hd : ∀ s ∈ Set.Icc x (x+h), HasDerivAt vy (uyy s) s)
    (hc : ∀ s ∈ Set.Icc x (x+h), -C ≤ uyy s) : vy x-vy (x+h) ≤ C*h := by
  have hi := motion_increment (show x ≤ x+h by linarith) (fun s hs => (hd s hs).neg)
    (fun s hs => (show -uyy s ≤ C by linarith only [hc s hs]))
  change -vy (x+h)- -vy x ≤ C*((x+h)-x) at hi
  linarith

/-- A differentiable scalar quantity cannot cross a level above which its
    derivative is nonpositive. The proof uses the last preceding contact. -/
private theorem row_level_barrier (F v : ℝ → ℝ) {T K : ℝ} (hi : F 0 ≤ K)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt F (v s) s)
    (hsg : ∀ s ∈ Set.Icc 0 T, K ≤ F s → v s ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, F t ≤ K := by
  intro t ht
  by_contra! bad
  have sub := Set.Icc_subset_Icc_right (a := 0) ht.2
  have hc : ContinuousOn F (Set.Icc 0 t) := fun s hs => (hd s (sub hs)).continuousAt.continuousWithinAt
  let Z := Set.Icc 0 t ∩ F ⁻¹' {K}
  have closed : IsClosed Z := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton)
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset closed (fun _ h => h.1)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc ht.1 hc (show K ∈ Set.Icc (F 0) (F t) from ⟨hi,bad.le⟩)
  obtain ⟨z,hz⟩ := compact.exists_isGreatest ⟨r,hr,er⟩
  obtain ⟨zi,ze⟩ := hz.1
  change F z=K at ze
  have subz : Set.Icc z t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left zi.1
  have sg (s : ℝ) (hs : s ∈ Set.Icc z t) : K ≤ F s := by
    by_contra! small
    have subs : Set.Icc s t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left (subz hs).1
    obtain ⟨q,hq,eq⟩ := intermediate_value_Icc hs.2 (hc.mono subs)
      (show K ∈ Set.Icc (F s) (F t) from ⟨small.le,bad.le⟩)
    have qz := hz.2 (show q ∈ Z from ⟨subs hq,eq⟩)
    have sz := le_antisymm (hq.1.trans qz) hs.1
    exact small.ne (sz ▸ ze)
  have est := motion_increment zi.2 (fun s hs => hd s (sub (subz hs)))
    (fun s hs => hsg s (sub (subz hs)) (sg s hs))
  linarith

/-- A nonnegative accumulated adverse input A is allowed to grow without
    a pointwise bound on its time derivative. -/
theorem row_positive_riccati_budget (P A dp da : ℝ → ℝ) {T K a b : ℝ}
    (h0 : P 0-A 0 ≤ K) (hk : 0 ≤ K) (hka : a ≤ K) (hroot : b ≤ K*(K-a))
    (hp : ∀ s ∈ Set.Icc 0 T, HasDerivAt P (dp s) s)
    (hA : ∀ s ∈ Set.Icc 0 T, HasDerivAt A (da s) s)
    (hpos : ∀ s ∈ Set.Icc 0 T, 0 ≤ A s)
    (he : ∀ s ∈ Set.Icc 0 T, K ≤ P s → dp s ≤ -(P s)^2+a*P s+b+da s) :
    ∀ s ∈ Set.Icc 0 T, P s ≤ K+A s := by
  have result := row_level_barrier (fun s => P s-A s) (fun s => dp s-da s) h0
    (fun s hs => (hp s hs).sub (hA s hs)) (by
      intro s hs h
      change K ≤ P s-A s at h
      have big : K ≤ P s := by linarith [hpos s hs]
      change dp s-da s ≤ 0
      nlinarith only [he s hs big,hroot,mul_nonneg (sub_nonneg.mpr big)
        (show 0 ≤ P s+K-a by linarith)])
  intro s hs
  have hs' := result s hs
  change P s-A s ≤ K at hs'
  linarith

/-- A square-root upward cusp has the correct continuous quadratic flux
    on both sides of a hard step with constant background divergence. -/
theorem ignition_cusp_flux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    let w := if x < 0 then -Real.sqrt (-2*a*x) else Real.sqrt (2*b*x)
    w^2/2 = if x < 0 then -a*x else b*x := by
  by_cases hx : x < 0
  · simp only [hx,if_true,neg_sq]
    rw [Real.sq_sqrt (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha hx.le])]
    ring
  · simp only [hx,if_false]
    rw [Real.sq_sqrt (by nlinarith only [mul_nonneg hb (le_of_not_gt hx)])]
    ring

open MeasureTheory in
/-- For a locally integrable row, the bulk signed increment cancels down
    to two endpoint integrals. A one-sided bound thus gives the full
    absolute translation modulus with an explicit boundary cost. -/
theorem net_increment_translation_bound (f : ℝ → ℝ) {a b h M K : ℝ}
    (hab : a ≤ b) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hi : ∀ c d, IntervalIntegrable f volume c d)
    (hM : ∀ x ∈ Set.Icc a (b+h), |f x| ≤ M)
    (hinc : ∀ x ∈ Set.Icc a b, f (x+h)-f x ≤ K) :
    (∫ x in a..b, f (x+h)-f x) = (∫ x in b..b+h, f x)-(∫ x in a..a+h, f x) ∧
    (∫ x in a..b, |f (x+h)-f x|) ≤ 2*(b-a)*K+2*M*h := by
  have hs : IntervalIntegrable (fun x => f (x+h)) volume a b := by
    simpa using (hi (a+h) (b+h)).comp_add_right h
  have eq : (∫ x in a..b, f (x+h)-f x) = (∫ x in b..b+h, f x)-(∫ x in a..a+h, f x) := by
    rw [intervalIntegral.integral_sub hs (hi a b),intervalIntegral.integral_comp_add_right]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (b+h)),
      intervalIntegral.integral_add_adjacent_intervals (hi a (a+h)) (hi (a+h) (b+h))]
  refine ⟨eq,?_⟩
  have hd := hs.sub (hi a b)
  have absInt : IntervalIntegrable (fun x => |f (x+h)-f x|) volume a b := by
    simpa only [Real.norm_eq_abs] using hd.norm
  have cmp := intervalIntegral.integral_mono_on hab absInt
    ((intervalIntegrable_const (μ := volume) (c := 2*K)).sub hd) (fun x hx =>
    (show |f (x+h)-f x| ≤ 2*K-(f (x+h)-f x) by
      apply abs_le.mpr
      constructor <;> linarith [hinc x hx]))
  change (∫ x in a..b, |f (x+h)-f x|) ≤ (∫ x in a..b, 2*K-(f (x+h)-f x)) at cmp
  rw [intervalIntegral.integral_sub intervalIntegrable_const hd,intervalIntegral.integral_const,
    smul_eq_mul,eq] at cmp
  have left := intervalIntegral.integral_mono_on (show a ≤ a+h by linarith)
    (hi a (a+h)) (intervalIntegrable_const (c := M)) (fun x hx =>
      (abs_le.mp (hM x ⟨hx.1,by linarith [hx.2]⟩)).2)
  have right := intervalIntegral.integral_mono_on (show b ≤ b+h by linarith)
    (intervalIntegrable_const (c := -M)) (hi b (b+h)) (fun x hx =>
      (abs_le.mp (hM x ⟨hab.trans hx.1,hx.2⟩)).1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at left right
  linarith

/-- Local relative-energy balance for equal longitudinal viscosities.
    The transverse differential constraint identifies v_x with e_y. -/
theorem equal_viscosity_energy_balance (U e v et ex exx ey Ux vx vy ν F : ℝ)
    (hcon : vx=ey) (hpde : et+(U+e)*ex+e*Ux+vy=ν*exx+F) :
    e*et+(Ux*e^2/2+U*e*ex+e^2*ex-v*vx-ν*(ex^2+e*exx))+
      (ey*v+e*vy)+ν*ex^2+Ux*e^2/2=e*F := by
  rw [hcon]
  linear_combination e*hpde

/-- Completed square with the exact relative-flux speed; valid also when
    the two longitudinal velocities coincide. -/
theorem equal_viscosity_cut_square (u U v c ry : ℝ) :
    let e := u-U
    U*e^2/2+e^3/3-v^2/2+ry*e*v-c*e^2/2 =
      ((2*u+U)/3+ry^2-c)*e^2/2-(v-ry*e)^2/2 := by
  dsimp only
  ring

/-- Increasing test weights retain their negative transverse square after
    the second derivative of the weight is charged to the cone speed. -/
theorem equal_viscosity_weighted_cone {u U v c ry ν α φx φxx : ℝ}
    (hx : 0 ≤ φx) (hxx : ν*φxx ≤ α*φx) (hc : (2*u+U)/3+ry^2+α ≤ c) :
    let e := u-U
    φx*(U*e^2/2+e^3/3-v^2/2+ry*e*v-c*e^2/2)+ν*φxx*e^2/2 ≤
      -φx*(v-ry*e)^2/2 := by
  dsimp only
  rw [equal_viscosity_cut_square]
  have coef := mul_le_mul_of_nonneg_right hc hx
  have comb : φx*((2*u+U)/3+ry^2-c)+ν*φxx ≤ 0 := by linarith only [coef,hxx]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg comb (sq_nonneg (u-U))]

/-- Absorb the square-root mixed source into half the chosen dissipation
    coefficient, retaining its dependence on viscosity and energy. -/
theorem equal_viscosity_mixed_absorption {C ν E D η : ℝ}
    (hν : 0 ≤ ν) (hE : 0 ≤ E) (hD : 0 ≤ D) (hη : 0 < η) :
    C*Real.sqrt ν*Real.sqrt (E*D) ≤ η*D/2+C^2*ν*E/(2*η) := by
  rw [Real.sqrt_mul hE]
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2*η by linarith)).mp
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  have q := sq_nonneg (η*Real.sqrt D-C*Real.sqrt ν*Real.sqrt E)
  nlinarith only [q,show (η*Real.sqrt D)^2=η^2*D by rw [mul_pow,Real.sq_sqrt hD],
    show (C*Real.sqrt ν*Real.sqrt E)^2=C^2*ν*E by rw [mul_pow,mul_pow,Real.sq_sqrt hν,Real.sq_sqrt hE]]

/-- Exact rational margin at the entire prescribed time horizon. -/
theorem protected_cone_exponential_margin {t ν : ℝ} (ht : t ≤ 1/14) (hν : 0 < ν) :
    (146/10000 : ℝ) < (1/4)*(497/1000)-(1/4)^2-(66/100)*t ∧
    Real.exp (((66/100)*t+(1/4)^2-(1/4)*(497/1000))/ν) ≤ Real.exp (-(146/10000)/ν) := by
  have bound : (146/10000 : ℝ) < (1/4)*(497/1000)-(1/4)^2-(66/100)*t := by linarith
  exact ⟨bound,Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hν.le)⟩

open MeasureTheory in
/-- Hard inclusive thresholds can disagree outside the reference band only
    at quadratic cost. The bound integrates with any nonnegative weight. -/
theorem weighted_ignition_band_mismatch {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (S U w : ι → ℝ) {η : ℝ} (he : 0 < η) (hw : ∀ i, 0 ≤ w i)
    (hm : Integrable (fun i => if (0 ≤ S i ↔ 0 ≤ U i) then 0 else w i) μ)
    (hb : Integrable (fun i => if |U i| ≤ η then w i else 0) μ)
    (hq : Integrable (fun i => w i*(S i-U i)^2) μ) :
    (∫ i, (if (0 ≤ S i ↔ 0 ≤ U i) then 0 else w i) ∂μ) ≤
      (∫ i, (if |U i| ≤ η then w i else 0) ∂μ)+(∫ i, w i*(S i-U i)^2 ∂μ)/η^2 := by
  have pos : 0 < η^2 := sq_pos_of_pos he
  have pt (i : ι) : (if (0 ≤ S i ↔ 0 ≤ U i) then 0 else w i) ≤
      (if |U i| ≤ η then w i else 0)+(1/η^2)*(w i*(S i-U i)^2) := by
    have extra := mul_nonneg (one_div_nonneg.mpr pos.le)
      (mul_nonneg (hw i) (sq_nonneg (S i-U i)))
    by_cases b : |U i| ≤ η
    · simp only [b,if_true]; split <;> linarith [hw i]
    simp only [b,if_false,zero_add]
    split
    · exact extra
    next ne =>
      have gap : η ≤ |S i-U i| := by
        by_cases u : 0 ≤ U i
        · have s : S i < 0 := lt_of_not_ge (fun s => ne ⟨fun _ => u,fun _ => s⟩)
          rw [abs_of_nonneg u] at b
          rw [abs_of_nonpos (by linarith : S i-U i ≤ 0)]
          linarith
        · have s : 0 ≤ S i := by by_contra bad; exact ne ⟨fun h => (bad h).elim,fun h => (u h).elim⟩
          rw [abs_of_neg (lt_of_not_ge u)] at b
          rw [abs_of_nonneg (by linarith : 0 ≤ S i-U i)]
          linarith
      have sq := mul_self_le_mul_self he.le gap
      have square : η^2 ≤ (S i-U i)^2 := by
        simpa only [← pow_two,sq_abs] using sq
      calc
        w i ≤ (w i*(S i-U i)^2)/η^2 :=
          (le_div_iff₀ pos).mpr (mul_le_mul_of_nonneg_left square (hw i))
        _ = (1/η^2)*(w i*(S i-U i)^2) := by ring
  have z := integral_mono hm (hb.add (hq.const_mul (1/η^2))) pt
  change _ ≤ (∫ i, (if |U i| ≤ η then w i else 0)+(1/η^2)*(w i*(S i-U i)^2) ∂μ) at z
  rw [integral_add hb (hq.const_mul _),integral_const_mul] at z
  simpa only [div_eq_mul_inv,one_mul,mul_comm (η^2)⁻¹] using z

/-- Integrating-factor estimate with an inhomogeneous energy input on the
    whole interval. Both the initial and accumulated errors are propagated. -/
theorem protected_cone_energy_propagation (E dE : ℝ → ℝ) {t γ B : ℝ}
    (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt E (dE s) s)
    (hbal : ∀ s ∈ Set.Icc 0 t, dE s ≤ γ*E s+B) :
    E t ≤ (E 0+B*t)*Real.exp (γ*t) := by
  have hf (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt (fun q => Real.exp (-(γ*q))*E q)
        (Real.exp (-(γ*s))*(dE s-γ*E s)) s := by
    convert ((((hasDerivAt_id s).const_mul γ).neg.exp).mul (hd s hs)) using 1
    simp only [id_eq]
    ring
  have hb (s : ℝ) (hs : s ∈ Set.Icc 0 t) : Real.exp (-(γ*s))*(dE s-γ*E s) ≤ B := by
    have e : Real.exp (-(γ*s)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ hs.1))
    calc
      _ ≤ Real.exp (-(γ*s))*B := mul_le_mul_of_nonneg_left (by linarith [hbal s hs]) (Real.exp_pos _).le
      _ ≤ B := by simpa using mul_le_mul_of_nonneg_right e hB
  have endpt := motion_increment ht hf hb
  change Real.exp (-(γ*t))*E t-Real.exp (-(γ*0))*E 0 ≤ B*(t-0) at endpt
  simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,sub_zero] at endpt
  apply (div_le_iff₀ (Real.exp_pos (γ*t))).mp
  rw [div_eq_inv_mul,← Real.exp_neg]
  linarith

/-- A translated faster left boundary stays inside the previously available
    comparison domain, and leaves a strictly positive exponential margin. -/
theorem translated_cone_constants {u U t r₀ : ℝ}
    (hu : u ≤ 5) (hU : U ≤ 21/10) (ht : t ≤ 1/14) :
    (2*u+U)/3+(1/2)^2+1/4 < 91/20 ∧
    r₀-1/25+(91/20)*t ≤ r₀+4*t ∧
    (46/10000 : ℝ) < (1/4)*(497/1000-1/25)-(1/4)^2-(66/100)*t := by
  constructor
  · linarith
  constructor <;> linarith

/-- Inclusive threshold convention for a nonnegative full rate. -/
def closedIgnition (θ A : ℝ) : ℝ := if 0 ≤ θ then A else 0

open Filter in
theorem closed_ignition_limit_off_zero (θ A : ℕ → ℝ) {s a : ℝ}
    (hs : s ≠ 0) (hθ : Tendsto θ atTop (nhds s)) (hA : Tendsto A atTop (nhds a)) :
    Tendsto (fun n => closedIgnition (θ n) (A n)) atTop (nhds (closedIgnition s a)) := by
  rcases lt_or_gt_of_ne hs with neg | pos
  · simp only [closedIgnition,if_neg (not_le.mpr neg)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hθ.eventually_lt_const neg] with n hn
    simp [not_le.mpr hn]
  · simp only [closedIgnition,if_pos pos.le]
    apply hA.congr'
    filter_upwards [hθ.eventually_const_lt pos] with n hn
    simp [hn.le]

open MeasureTheory in
private theorem local_integral_comparison {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) {f g : ι → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hc : ∀ I, MeasurableSet I → (∫ i in I, f i ∂μ) ≤ ∫ i in I, g i ∂μ) :
    f ≤ᵐ[μ] g := by
  let J := {i | g i < f i}
  have hJ : MeasurableSet J := measurableSet_lt hg hf
  have hp : 0 ≤ᵐ[μ.restrict J] (fun i => f i-g i) :=
    (ae_restrict_mem (μ := μ) hJ).mono (fun i hi => sub_nonneg.mpr hi.le)
  have heq : (∫ i in J, f i-g i ∂μ)=0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hp)
    rw [integral_sub hfi.restrict hgi.restrict]
    exact sub_nonpos.mpr (hc J hJ)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp (hfi.sub hgi).restrict).mp heq
  have lifted := (ae_restrict_iff' hJ).mp hz
  filter_upwards [lifted] with i hi
  by_contra! h
  have eq := hi h
  change f i-g i=0 at eq
  linarith

open MeasureTheory Filter in
/-- Setwise weak convergence of the rates identifies them on the entire
    noncritical region, including where the limiting score is negative.
    The bounds on the critical region follow by weak order closure. -/
theorem weak_ignition_identification {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (S A R B : ι → ℝ) (An Rn : ℕ → ι → ℝ)
    (hmS : Measurable S) (hmA : Measurable A) (hmR : Measurable R) (hb : Integrable B μ)
    (ha : Integrable A μ) (hr : Integrable R μ)
    (hg : Integrable (fun i => closedIgnition (S i) (A i)) μ)
    (han : ∀ n, Integrable (An n) μ) (hrn : ∀ n, Integrable (Rn n) μ)
    (hbd : ∀ n, ∀ᵐ i ∂μ, 0 ≤ Rn n i ∧ Rn n i ≤ An n i ∧ An n i ≤ B i)
    (hA : ∀ᵐ i ∂μ, Tendsto (fun n => An n i) atTop (nhds (A i)))
    (hoff : ∀ᵐ i ∂μ, S i ≠ 0 → Tendsto (fun n => Rn n i) atTop (nhds (closedIgnition (S i) (A i))))
    (hweak : ∀ I, MeasurableSet I → Tendsto (fun n => ∫ i in I, Rn n i ∂μ) atTop
      (nhds (∫ i in I, R i ∂μ))) :
    (∀ᵐ i ∂μ, 0 ≤ R i ∧ R i ≤ A i) ∧
    (∀ᵐ i ∂μ, S i ≠ 0 → R i = closedIgnition (S i) (A i)) := by
  have hs : MeasurableSet {i | S i ≠ 0} := (measurableSet_eq_fun hmS measurable_const).compl
  have hmg : Measurable (fun i => closedIgnition (S i) (A i)) :=
    hmA.piecewise (measurableSet_le measurable_const hmS) measurable_const
  have h0 : (fun _ : ι => (0:ℝ)) ≤ᵐ[μ] R := by
    apply local_integral_comparison μ measurable_const hmR (integrable_zero _ _ _) hr
    intro I hI
    simp only [integral_zero]
    apply ge_of_tendsto (hweak I hI)
    exact Eventually.of_forall (fun n => integral_nonneg_of_ae
      (ae_restrict_of_ae ((hbd n).mono (fun i h => h.1))))
  have h1 : R ≤ᵐ[μ] A := by
    apply local_integral_comparison μ hmR hmA hr ha
    intro I hI
    have limA := tendsto_integral_of_dominated_convergence (μ := μ.restrict I) B
      (fun n => (han n).aestronglyMeasurable.restrict) hb.restrict
      (fun n => ae_restrict_of_ae ((hbd n).mono (fun i h => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (h.1.trans h.2.1)] using h.2.2)))
      (ae_restrict_of_ae hA)
    exact le_of_tendsto_of_tendsto' (hweak I hI) limA (fun n =>
      integral_mono_ae (hrn n).restrict (han n).restrict
        (ae_restrict_of_ae ((hbd n).mono (fun i h => h.2.1))))
  refine ⟨h0.and h1,?_⟩
  apply (ae_restrict_iff' hs).mp
  let m := μ.restrict {i | S i ≠ 0}
  have eqI (I : Set ι) (hI : MeasurableSet I) :
      (∫ i in I, R i ∂m) = ∫ i in I, closedIgnition (S i) (A i) ∂m := by
    simp only [m,Measure.restrict_restrict hI]
    let J := I ∩ {i | S i ≠ 0}
    have hJ : MeasurableSet J := hI.inter hs
    apply tendsto_nhds_unique (hweak J hJ)
    apply tendsto_integral_of_dominated_convergence (μ := μ.restrict J) B
      (fun n => (hrn n).aestronglyMeasurable.restrict) hb.restrict
    · intro n
      apply ae_restrict_of_ae
      filter_upwards [hbd n] with i hi
      simpa only [Real.norm_eq_abs,abs_of_nonneg hi.1] using hi.2.1.trans hi.2.2
    · filter_upwards [ae_restrict_mem (μ := μ) hJ,ae_restrict_of_ae (s := J) hoff] with i hi h
      exact h hi.2
  exact (local_integral_comparison m hmR hmg hr.restrict hg.restrict (fun I hI => (eqI I hI).le)).antisymm
    (local_integral_comparison m hmg hmR hg.restrict hr.restrict (fun I hI => (eqI I hI).ge))

open MeasureTheory in
/-- The missing rate has an exact local mass on the equality set, with no
    loss from the noncritical part of any measurable subregion. -/
theorem critical_rate_defect_mass {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (S A R : ι → ℝ) (hcrit : MeasurableSet {i | S i=0})
    (horder : ∀ᵐ i ∂μ, R i ≤ A i)
    (hoff : ∀ᵐ i ∂μ, S i ≠ 0 → R i = closedIgnition (S i) (A i)) :
    (∀ᵐ i ∂μ, 0 ≤ closedIgnition (S i) (A i)-R i) ∧
    ∀ I : Set ι, (∫ i in I, closedIgnition (S i) (A i)-R i ∂μ) =
      ∫ i in {j | S j=0} ∩ I, A i-R i ∂μ := by
  have eq : (fun i => closedIgnition (S i) (A i)-R i) =ᵐ[μ]
      {i | S i=0}.indicator (fun i => A i-R i) := by
    filter_upwards [hoff] with i hi
    by_cases hc : S i=0
    · simp [hc,closedIgnition]
    · simp [hc,hi hc]
  constructor
  · filter_upwards [hoff,horder] with i hi q
    by_cases hc : S i=0
    · simpa [hc,closedIgnition] using q
    · simp [hi hc]
  · intro I
    rw [integral_congr_ae (ae_restrict_of_ae eq),integral_indicator hcrit,Measure.restrict_restrict hcrit]

/-- At an accumulation point of the critical set, differentiability forces
    the rate to equal the longitudinal speed derivative divided by sqrt q. -/
theorem critical_accumulation_rate (u progress : ℝ → ℝ) {q x ux R A : ℝ} (hq : 0 < q)
    (hu : HasDerivAt u ux x) (hl : HasDerivAt progress (-R) x)
    (hx : Real.sqrt q*u x+q*progress x-1=0)
    (hacc : AccPt x (Filter.principal {z | Real.sqrt q*u z+q*progress z-1=0})) :
    ux=Real.sqrt q*R ∧ A-R=A-ux/Real.sqrt q := by
  let K := {z | Real.sqrt q*u z+q*progress z-1=0}
  have h := (((hu.const_mul (Real.sqrt q)).add (hl.const_mul q)).sub_const 1).hasDerivWithinAt (s := K)
  have hc : HasDerivWithinAt (fun z => Real.sqrt q*u z+q*progress z-1) 0 K x := by
    apply (hasDerivWithinAt_const x K (0:ℝ)).congr
    · exact fun z hz => hz
    · exact hx
  have eq := (h.derivWithin hacc.uniqueDiffWithinAt).symm.trans (hc.derivWithin hacc.uniqueDiffWithinAt)
  have root := Real.sqrt_pos.mpr hq
  have prod : Real.sqrt q*(ux-Real.sqrt q*R)=0 := by
    nlinarith only [eq,congrArg (fun s => s*R) (Real.sq_sqrt hq.le)]
  have res := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left root.ne')
  exact ⟨res,by rw [res]; field_simp⟩

open MeasureTheory in
/-- Isolated points of a real level set are countable. Thus the critical
    derivative identity holds for almost every point of the whole level set. -/
theorem critical_rate_almost_everywhere (u progress ux R A : ℝ → ℝ) {q : ℝ} (hq : 0 < q)
    (hu : ∀ᵐ x ∂volume, HasDerivAt u (ux x) x)
    (hr : ∀ᵐ x ∂volume, HasDerivAt progress (-R x) x) :
    ∀ᵐ x ∂volume, Real.sqrt q*u x+q*progress x-1=0 →
      ux x=Real.sqrt q*R x ∧ A x-R x=A x-ux x/Real.sqrt q := by
  let K := {x | Real.sqrt q*u x+q*progress x-1=0}
  let isolated := {x | x ∈ K ∧ ¬ AccPt x (Filter.principal K)}
  haveI : DiscreteTopology isolated := discreteTopology_subtype_iff.mpr (by
    intro x hx
    by_contra bad
    have acc : AccPt x (Filter.principal isolated) := ⟨bad⟩
    exact hx.2 (acc.mono (Filter.principal_mono.mpr (fun _ h => h.1))))
  have count : isolated.Countable := Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  have outside : ∀ᵐ x ∂volume, x ∉ isolated := by
    rw [ae_iff]
    simpa using count.measure_zero volume
  filter_upwards [hu,hr,outside] with x hu' hr' out
  intro hx
  exact critical_accumulation_rate u progress hq hu' hr' hx (by
    by_contra bad
    exact out ⟨hx,bad⟩)

open MeasureTheory in
/-- On a genuine plateau a symmetric logistic gate retains exactly half
    the full-rate mass, at every regularization scale. -/
theorem centered_gate_plateau_mass {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (A : ι → ℝ) (I : Set ι) (ε : ℝ) :
    (∫ i in I, closedIgnition 0 (A i)-A i/(1+Real.exp (-(0:ℝ)/ε)) ∂μ) =
      (∫ i in I, A i ∂μ)/2 := by
  have h (i : ι) : closedIgnition 0 (A i)-A i/(1+Real.exp (-(0:ℝ)/ε)) =
      (1/2:ℝ)*A i := by simp [closedIgnition]; ring
  simp_rw [h]
  rw [integral_const_mul]
  ring

/-- Progress acquired at the upstream endpoint protects all later row
    points where the longitudinal speed stays above the specified floor. -/
theorem tail_ignition_margin {q p₀ px η u : ℝ} (hq : 0 < q) (hc : p₀ ≤ px)
    (hmargin : (1+Real.sqrt q*η)/q < p₀) (hu : -η ≤ u) :
    0 < Real.sqrt q*u+q*px-1 := by
  have h := (div_lt_iff₀ hq).mp hmargin
  nlinarith only [h,mul_le_mul_of_nonneg_left hc hq.le,
    mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg q)]

/-- The true gated Arrhenius activity has a pointwise lower bound on the
    good set; inactive points need only have nonnegative activity. -/
theorem tail_active_coefficient {q px ell g k u : ℝ}
    (hg : 0 ≤ g) (hk : 0 ≤ k) (hs : 0 ≤ Real.sqrt q*ell+q*px-1) :
    (if ell ≤ u then k*Real.exp (g*ell) else 0) ≤
      closedIgnition (Real.sqrt q*u+q*px-1) (k*Real.exp (g*u)) := by
  by_cases h : ell ≤ u
  · have good : 0 ≤ Real.sqrt q*u+q*px-1 := by
      linarith only [hs,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg q)]
    simp only [closedIgnition,if_pos good,if_pos h]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hg)) hk
  · simp only [if_neg h,closedIgnition]
    split <;> positivity

open MeasureTheory in
/-- On any finite row measure, the mass of the sublevel set is bounded by
    the squared error divided by the square of the reference margin. -/
theorem tail_bad_set_mass {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsFiniteMeasure μ]
    (u W : ι → ℝ) {ell m : ℝ} (hm : ell < m) (hu : Measurable u)
    (hW : ∀ᵐ i ∂μ, m ≤ W i) (hE : Integrable (fun i => (u i-W i)^2) μ) :
    μ.real {i | u i < ell} ≤ (∫ i, (u i-W i)^2 ∂μ)/(m-ell)^2 := by
  let J := {i | u i < ell}
  have hj : MeasurableSet J := measurableSet_lt hu measurable_const
  have hc : Integrable (J.indicator (fun _ : ι => (m-ell)^2)) μ :=
    (integrable_const _).indicator hj
  have hle : J.indicator (fun _ : ι => (m-ell)^2) ≤ᵐ[μ] fun i => (u i-W i)^2 := by
    filter_upwards [hW] with i hw
    by_cases hi : i ∈ J
    · rw [Set.indicator_of_mem hi]
      change u i < ell at hi
      have h := mul_self_le_mul_self (sub_nonneg.mpr hm.le) (show m-ell ≤ W i-u i by linarith)
      nlinarith only [h]
    · rw [Set.indicator_of_not_mem hi]
      exact sq_nonneg _
  have intg := integral_mono_ae hc hE hle
  rw [integral_indicator hj, setIntegral_const, smul_eq_mul] at intg
  exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hm))).mpr intg

open MeasureTheory in
/-- Integrated lower activity along a genuine row interval. No pointwise
    lower bound on the candidate speed is needed outside the good set. -/
theorem tail_row_activity_lower (u W a : ℝ → ℝ) {x X ell m a₀ S : ℝ}
    (hx : x ≤ X) (hm : ell < m) (ha₀ : 0 ≤ a₀)
    (hW : ∀ᵐ z ∂volume.restrict (Set.Ioc x X), m ≤ W z)
    (hcoef : ∀ᵐ z ∂volume.restrict (Set.Ioc x X), (if ell ≤ u z then a₀ else 0) ≤ a z)
    (ha : IntervalIntegrable a volume x X)
    (he : IntervalIntegrable (fun z => (u z-W z)^2) volume x X)
    (hS : (∫ z in x..X, (u z-W z)^2) ≤ S) :
    a₀*((X-x)-S/(m-ell)^2) ≤ ∫ z in x..X, a z := by
  let c := a₀/(m-ell)^2
  have gap : 0 < (m-ell)^2 := sq_pos_of_pos (sub_pos.mpr hm)
  have hc : 0 ≤ c := div_nonneg ha₀ gap.le
  have cancel : c*(m-ell)^2=a₀ := div_mul_cancel₀ _ gap.ne'
  have pt : ∀ᵐ z ∂volume.restrict (Set.Ioc x X), a₀-c*(u z-W z)^2 ≤ a z := by
    filter_upwards [hW,hcoef] with z hw ha'
    by_cases h : ell ≤ u z
    · rw [if_pos h] at ha'
      linarith only [ha',mul_nonneg hc (sq_nonneg (u z-W z))]
    · rw [if_neg h] at ha'
      have sq := mul_self_le_mul_self (sub_nonneg.mpr hm.le) (show m-ell ≤ W z-u z by linarith)
      have hsq : (m-ell)^2 ≤ (u z-W z)^2 := by nlinarith only [sq]
      linarith only [ha',cancel,mul_le_mul_of_nonneg_left hsq hc]
  have hint : IntervalIntegrable (fun z => a₀-c*(u z-W z)^2) volume x X :=
    intervalIntegrable_const.sub (he.const_mul c)
  have intg : (∫ z in x..X, a₀-c*(u z-W z)^2) ≤ ∫ z in x..X, a z := by
    rw [intervalIntegral.integral_of_le hx,intervalIntegral.integral_of_le hx]
    exact integral_mono_ae (hint.1) (ha.1) pt
  rw [intervalIntegral.integral_sub intervalIntegrable_const (he.const_mul c),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at intg
  calc
    _ = (X-x)*a₀-c*S := by dsimp [c]; ring
    _ ≤ _ := by linarith only [intg,mul_le_mul_of_nonneg_left hS hc]

/-- The progress comparison acts on the accumulated activity variable.
    It does not differentiate a discontinuous spatial ignition switch. -/
theorem tail_progress_exponential (D dD : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Set.Icc a b, HasDerivAt D (dD s) s)
    (hD : ∀ s ∈ Set.Icc a b, 1-D s ≤ dD s) :
    1-D b ≤ (1-D a)*Real.exp (-(b-a)) := by
  have diff (s : ℝ) (hs : s ∈ Set.Icc a b) :
      HasDerivAt (fun z => Real.exp z*(1-D z)) (Real.exp s*(1-D s-dD s)) s := by
    convert (Real.hasDerivAt_exp s).mul ((hd s hs).const_sub 1) using 1
    ring
  have inc := motion_increment hab diff (fun s hs =>
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hD s hs)))
  change Real.exp b*(1-D b)-Real.exp a*(1-D a) ≤ 0*(b-a) at inc
  rw [neg_sub,Real.exp_sub,mul_div_assoc']
  apply (le_div_iff₀ (Real.exp_pos b)).mpr
  linarith

open MeasureTheory in
/-- Composed downstream estimate with an arbitrary upstream progress
    value, applicable whenever accumulated activity reconstructs progress. -/
theorem tail_row_progress_saturation (u W a D dD : ℝ → ℝ) {x X ell m a₀ S p : ℝ}
    (hx : x ≤ X) (hm : ell < m) (ha₀ : 0 ≤ a₀) (hcap : D p ≤ 1)
    (hW : ∀ᵐ z ∂volume.restrict (Set.Ioc x X), m ≤ W z)
    (hcoef : ∀ᵐ z ∂volume.restrict (Set.Ioc x X), (if ell ≤ u z then a₀ else 0) ≤ a z)
    (ha : IntervalIntegrable a volume x X)
    (he : IntervalIntegrable (fun z => (u z-W z)^2) volume x X)
    (hS : (∫ z in x..X, (u z-W z)^2) ≤ S)
    (hd : ∀ s ∈ Set.Icc p (p+∫ z in x..X, a z), HasDerivAt D (dD s) s)
    (hD : ∀ s ∈ Set.Icc p (p+∫ z in x..X, a z), 1-D s ≤ dD s) :
    1-D (p+∫ z in x..X, a z) ≤ (1-D p)*Real.exp (-a₀*((X-x)-S/(m-ell)^2)) := by
  have mass := tail_row_activity_lower u W a hx hm ha₀ hW hcoef ha he hS
  have nonneg : 0 ≤ ∫ z in x..X, a z := by
    rw [intervalIntegral.integral_of_le hx]
    apply integral_nonneg_of_ae
    filter_upwards [hcoef] with z hz
    change 0 ≤ a z
    split at hz <;> linarith
  have bound := tail_progress_exponential D dD (show p ≤ p+∫ z in x..X, a z by linarith) hd hD
  exact bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mass]))
    (sub_nonneg.mpr hcap))

/-- Constants for the specified downstream region and its strict ignition
    margin, using exact rational comparisons. -/
theorem specified_tail_ignition_constants {t u p : ℝ} (ht : t ≤ 1/14)
    (hu : -(37/100) ≤ u) (hp : 66/100 ≤ p) :
    -(147/100)+(305/100)*t < t-130/100 ∧
    (1/100 : ℝ)*(27/1000)-(1/100)^2=17/100000 ∧
    1 < Real.sqrt (12/5)*u+(12/5)*p := by
  have root : Real.sqrt (12/5) ≤ 31/20 := by
    by_contra! bad
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 12/5 by norm_num),
      mul_self_lt_mul_self (show (0:ℝ) ≤ 31/20 by norm_num) bad]
  refine ⟨by linarith,by norm_num,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (12/5)),root,hp]

/-- Every point, including a wall, belongs to a subinterval of prescribed
    width. Every point of that subinterval is within that width of the label. -/
theorem section_neighborhood {a b y h : ℝ} (hy : y ∈ Set.Icc a b) (hh : 0 ≤ h)
    (hlen : h ≤ b-a) : ∃ c : ℝ, a ≤ c ∧ c+h ≤ b ∧ y ∈ Set.Icc c (c+h) ∧
    ∀ z ∈ Set.Icc c (c+h), |z-y| ≤ h := by
  refine ⟨max a (y-h),le_max_left _ _,?_,?_,?_⟩
  · rcases le_total a (y-h) with H | H
    · rw [max_eq_right H]; linarith [hy.2]
    · rw [max_eq_left H]; linarith
  · exact ⟨max_le hy.1 (by linarith),by linarith only [le_max_right a (y-h)]⟩
  · intro z hz
    have base : max a (y-h) ≤ y := max_le hy.1 (by linarith)
    exact abs_le.mpr ⟨by linarith [hz.1,le_max_right a (y-h)],by linarith [hz.2]⟩

open MeasureTheory in
/-- A local oscillation estimate yields a pointwise-to-integral inequality
    on the full cross section. The positive part also covers small peaks. -/
theorem section_peak_energy (w : ℝ → ℝ) {a b y h Ω : ℝ}
    (hy : y ∈ Set.Icc a b) (hh : 0 < h) (hlen : h ≤ b-a)
    (hi : IntervalIntegrable (fun z => (w z)^2) volume a b)
    (hosc : ∀ z ∈ Set.Icc a b, |z-y| ≤ h → |w y-w z| ≤ Ω) :
    h*(max 0 (|w y|-Ω))^2 ≤ ∫ z in a..b, (w z)^2 := by
  obtain ⟨c,ha,hb,_,near⟩ := section_neighborhood hy hh.le hlen
  have ch : c ≤ c+h := by linarith
  have ab : a ≤ b := hy.1.trans hy.2
  have sub : Set.Icc c (c+h) ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  have hic := hi.mono_set (show Set.uIcc c (c+h) ⊆ Set.uIcc a b by
    simpa only [Set.uIcc_of_le ch,Set.uIcc_of_le ab] using sub)
  let P := max 0 (|w y|-Ω)
  have lower (z : ℝ) (hz : z ∈ Set.Icc c (c+h)) : P^2 ≤ (w z)^2 := by
    have tri := abs_add_le (w y-w z) (w z)
    rw [sub_add_cancel] at tri
    have small : P ≤ |w z| := max_le (abs_nonneg _) (by linarith [hosc z (sub hz) (near z hz)])
    simpa only [← pow_two,sq_abs] using mul_self_le_mul_self (le_max_left _ _) small
  have first := intervalIntegral.integral_mono_on ch (intervalIntegrable_const (μ := volume) (c := P^2)) hic lower
  rw [intervalIntegral.integral_const,smul_eq_mul] at first
  have rest := intervalIntegral.integral_mono_interval ha ch hb
    (Filter.Eventually.of_forall (fun z => (show 0 ≤ (w z)^2 from sq_nonneg _))) hi
  change h*P^2 ≤ _
  linarith only [first,rest]

open MeasureTheory in
/-- For a modulus ω one takes Ω=ω(h); this includes all Hölder exponents. -/
theorem section_pointwise_bound (w : ℝ → ℝ) {a b y h Ω E : ℝ}
    (hy : y ∈ Set.Icc a b) (hh : 0 < h) (hlen : h ≤ b-a)
    (hi : IntervalIntegrable (fun z => (w z)^2) volume a b)
    (hosc : ∀ z ∈ Set.Icc a b, |z-y| ≤ h → |w y-w z| ≤ Ω)
    (hE : (∫ z in a..b, (w z)^2) ≤ E) :
    |w y| ≤ Real.sqrt (E/h)+Ω := by
  let P := max 0 (|w y|-Ω)
  have sq : P^2 ≤ E/h := (le_div_iff₀ hh).mpr (by
    simpa only [mul_comm h] using (section_peak_energy w hy hh hlen hi hosc).trans hE)
  have bound := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq (le_max_left _ _)] at bound
  linarith only [bound,show |w y|-Ω ≤ P from le_max_right _ _]

open MeasureTheory in
/-- Energy threshold for excluding the specified adverse excursion 0.37
    relative to a nonnegative reference velocity. -/
theorem section_tail_speed_floor (u W : ℝ → ℝ) {a b y h : ℝ}
    (hy : y ∈ Set.Icc a b) (hh : 0 < h) (hlen : h ≤ b-a) (hW : 0 ≤ W y)
    (hi : IntervalIntegrable (fun z => (u z-W z)^2) volume a b)
    (hosc : ∀ z ∈ Set.Icc a b, |z-y| ≤ h → |(u y-W y)-(u z-W z)| ≤ 37/200)
    (hE : (∫ z in a..b, (u z-W z)^2) < (1369/40000)*h) :
    -(37/100) < u y := by
  by_contra! low
  have pk := section_peak_energy (fun z => u z-W z) hy hh hlen hi hosc
  change h*(max 0 (|u y-W y|-37/200))^2 ≤ _ at pk
  have size : 37/200 ≤ max 0 (|u y-W y|-37/200) := by
    linarith only [le_max_right 0 (|u y-W y|-37/200),neg_le_abs (u y-W y),hW,low]
  have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 37/200) size
  nlinarith only [pk,hE,mul_le_mul_of_nonneg_left sq hh.le]

/-- A differentiable low-frequency part and a uniformly bounded remainder
    give the oscillation bound used by the integral estimates. -/
theorem section_low_high_oscillation (w L dL : ℝ → ℝ) {a b K H : ℝ}
    (hL : ∀ z ∈ Set.Icc a b, HasDerivAt L (dL z) z)
    (hK : ∀ z ∈ Set.Icc a b, |dL z| ≤ K)
    (hH : ∀ z ∈ Set.Icc a b, |w z-L z| ≤ H)
    {y z : ℝ} (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    |w y-w z| ≤ K*|z-y|+2*H := by
  have diff (i j : ℝ) (hi : i ∈ Set.Icc a b) (hj : j ∈ Set.Icc a b) (ord : i ≤ j) :
      |L j-L i| ≤ K*(j-i) := by
    have sub : Set.Icc i j ⊆ Set.Icc a b := Set.Icc_subset_Icc hi.1 hj.2
    have up := motion_increment ord (fun q hq => hL q (sub hq))
      (fun q hq => (abs_le.mp (hK q (sub hq))).2)
    have lo := motion_increment ord (fun q hq => (hL q (sub hq)).neg)
      (fun q hq => neg_le.mpr (abs_le.mp (hK q (sub hq))).1)
    change -L j- -L i ≤ K*(j-i) at lo
    exact abs_le.mpr ⟨by linarith only [lo],up⟩
  have small : |L y-L z| ≤ K*|z-y| := by
    rcases le_total y z with ord | ord
    · rw [abs_of_nonneg (sub_nonneg.mpr ord),abs_sub_comm (L y) (L z)]
      exact diff y z hy hz ord
    · rw [abs_of_nonpos (sub_nonpos.mpr ord),neg_sub]
      exact diff z y hz hy ord
  obtain ⟨sy,sy'⟩ := abs_le.mp (hH y hy)
  obtain ⟨sz,sz'⟩ := abs_le.mp (hH z hz)
  obtain ⟨sl,sl'⟩ := abs_le.mp small
  exact abs_le.mpr ⟨by linarith,by linarith⟩

open MeasureTheory in
/-- A square-integrable transverse derivative provides the local modulus
    directly, without a pointwise bound on that derivative. -/
theorem section_gradient_energy_pointwise (w dw : ℝ → ℝ) {a b y h E D : ℝ}
    (hy : y ∈ Set.Icc a b) (hh : 0 < h) (hlen : h ≤ b-a)
    (hd : ∀ q, HasDerivAt w (dw q) q) (hc : Continuous dw)
    (hE : (∫ z in a..b, (w z)^2) ≤ E)
    (hD : (∫ z in a..b, (dw z)^2) ≤ D) :
    |w y| ≤ Real.sqrt (E/h)+Real.sqrt (h*D) := by
  have ab := hy.1.trans hy.2
  have hdi := (hc.pow 2).intervalIntegrable (μ := volume) a b
  have pos : 0 ≤ D := (intervalIntegral.integral_nonneg ab (fun z _ => sq_nonneg (dw z))).trans hD
  have diff (i j : ℝ) (hi : i ∈ Set.Icc a b) (hj : j ∈ Set.Icc a b)
      (ord : i < j) (dist : j-i ≤ h) : |w j-w i| ≤ Real.sqrt (h*D) := by
    have sq := squared_increment_from_derivative w dw i (sub_pos.mpr ord) hd hc
    rw [show i+(j-i)=j by ring] at sq
    have part := intervalIntegral.integral_mono_interval hi.1 ord.le hj.2
      (Filter.Eventually.of_forall (fun z => (show 0 ≤ (dw z)^2 from sq_nonneg _))) hdi
    have total := sq.trans ((mul_le_mul_of_nonneg_left (part.trans hD) (sub_nonneg.mpr ord.le)).trans
      (mul_le_mul_of_nonneg_right dist pos))
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt total
  have cw : Continuous w := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  apply section_pointwise_bound w hy hh hlen ((cw.pow 2).intervalIntegrable a b) _ hE
  intro z hz dist
  rcases lt_trichotomy y z with yz | eq | zy
  · rw [abs_sub_comm]
    exact diff y z hy hz yz ((le_abs_self _).trans dist)
  · subst z
    simp [Real.sqrt_nonneg]
  · exact diff z y hz hy zy (by linarith only [neg_le_abs (z-y),dist])

/-- Along a straight transverse path the quadratic slope cost bounds any
    differentiable right-facing comparison graph. -/
theorem comparison_graph_path_cost (r : ℝ × ℝ → ℝ) (D : ℝ → (ℝ × ℝ) →L[ℝ] ℝ)
    {T V z v : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasFDerivAt r (D t) (t,z+v*t))
    (hp : ∀ t ∈ Set.Icc 0 T, V+(D t (0,1))^2 ≤ D t (1,0)) :
    r (0,z)+(V-v^2/4)*T ≤ r (T,z+v*T) := by
  have diff (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt (fun t => r (t,z+v*t)) (D s (1,0)+v*D s (0,1)) s := by
    have hv : HasDerivAt (fun t : ℝ => z+v*t) v s := by
      simpa using (((hasDerivAt_id s).const_mul v).const_add z)
    have path : HasDerivAt (fun t : ℝ => (t,z+v*t)) (1,v) s := by
      simpa using ((hasDerivAt_id s).hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt
    have eq : ((1,v) : ℝ × ℝ) = (1,0)+v • (0,1) := by ext <;> simp
    convert (hd s hs).comp_hasDerivAt s path using 1
    rw [eq,map_add,map_smul]
    rfl
  have est := motion_increment hT (fun s hs => (diff s hs).neg)
    (fun s hs => (show -(D s (1,0)+v*D s (0,1)) ≤ -(V-v^2/4) by
      nlinarith only [hp s hs,sq_nonneg (D s (0,1)+v/2)]))
  change -r (T,z+v*T)- -r (0,z+v*0) ≤ -(V-v^2/4)*(T-0) at est
  simp only [mul_zero,add_zero,sub_zero] at est
  linarith

/-- The transverse penalty is sharp: the affine equality graph with slope
    minus one half the path speed attains the endpoint bound. -/
theorem affine_graph_sharp_penalty (x z y V : ℝ) {T : ℝ} (hT : 0 < T) :
    let p := -(y-z)/(2*T)
    x+(V+p^2)*T+p*(y-z)=x+V*T-(y-z)^2/(4*T) := by
  dsimp only
  field_simp [hT.ne']
  ring

/-- The exact Gaussian/logistic cost above separation α is attained at
    longitudinal shift α. -/
theorem comparison_gaussian_cost {α δ : ℝ} (ha : 0 ≤ α) (hδ : α ≤ δ) :
    (∀ s : ℝ, α*δ-α^2/2 ≤ s^2/2+α*max 0 (δ-s)) ∧
    α^2/2+α*max 0 (δ-α)=α*δ-α^2/2 := by
  constructor
  · intro s
    nlinarith only [sq_nonneg (s-α),mul_le_mul_of_nonneg_left (le_max_right 0 (δ-s)) ha]
  · rw [max_eq_right (sub_nonneg.mpr hδ)]
    ring

/-- Minimal total longitudinal displacement paying exponential energy
    growth γT, including both the initial Gaussian and drift αT. -/
theorem optimized_comparison_displacement {γ T : ℝ} (hg : 0 < γ) (hT : 0 < T) :
    let c := (1/2 : ℝ)+T
    let loss := 2*Real.sqrt (γ*T*c)
    (∀ α δ : ℝ, 0 < α → γ*T ≤ α*δ-α^2/2 → loss ≤ δ+α*T) ∧
    ∃ α δ : ℝ, 0 < α ∧ α ≤ δ ∧ γ*T=α*δ-α^2/2 ∧ loss=δ+α*T := by
  let c := (1/2 : ℝ)+T
  let b := Real.sqrt (γ*T*c)
  have hc : 0 < c := by dsimp [c]; linarith
  have hb : 0 < b := Real.sqrt_pos.mpr (mul_pos (mul_pos hg hT) hc)
  have bs : b^2=γ*T*c := Real.sq_sqrt (mul_nonneg (mul_nonneg hg.le hT.le) hc.le)
  change (∀ α δ : ℝ, 0 < α → γ*T ≤ α*δ-α^2/2 → 2*b ≤ δ+α*T) ∧ _
  constructor
  · intro α δ ha cost
    have hcst := mul_le_mul_of_nonneg_right cost hc.le
    have pos := mul_pos ha hc
    apply (mul_le_mul_iff_of_pos_right pos).mp
    dsimp [c] at hcst bs ⊢
    nlinarith only [sq_nonneg (α*((1/2:ℝ)+T)-b),bs,hcst]
  · let α := b/c
    have ha : 0 < α := div_pos hb hc
    have prod : α*c=b := div_mul_cancel₀ _ hc.ne'
    have ax : α^2*c=γ*T := by
      apply (mul_right_cancel₀ hc.ne')
      calc
        α^2*c*c = (α*c)^2 := by ring
        _ = γ*T*c := by rw [prod,bs]
    refine ⟨α,α*(1+T),ha,?_,?_,?_⟩
    · nlinarith only [mul_nonneg ha.le hT.le]
    · dsimp [c] at ax
      linarith
    · change 2*b=α*(1+T)+α*T
      dsimp [c] at prod
      linarith

/-- First contact may meet the candidate's upper bootstrap value exactly. -/
theorem first_contact_comparison_speed {u U : ℝ} (hu : u ≤ 22/10) (hU : U ≤ 21/10) :
    (2*u+U)/3 ≤ 13/6 := by linarith

/-- Distance inside the flat central region, and distance inside either
    flat wall region, for the specified profile. -/
def centralFlatDistance (y : ℝ) := max 0 (min (y-6) (14-y))
def wallFlatDistance (y : ℝ) := max 0 (max (4-y) (y-16))

/-- Algebraic boundary charging the optimized heat loss of the central
    reference; this is also a conservative bound for a planar comparison. -/
def comparisonBoundary (t V d : ℝ) :=
  -(3/2)+3/1024+V*t+2*Real.sqrt ((66/100)*t*((1/2)+t))-d^2/(4*t)

/-- When charging the same conservative heat loss to both comparisons,
    the union takes the larger mismatch distance. -/
theorem comparison_union_coverage {t V x y : ℝ} (ht : 0 < t) :
    (comparisonBoundary t V (centralFlatDistance y) < x ∨
     comparisonBoundary t V (wallFlatDistance y) < x) ↔
    comparisonBoundary t V (max (centralFlatDistance y) (wallFlatDistance y)) < x := by
  have anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      comparisonBoundary t V b ≤ comparisonBoundary t V a := by
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [← pow_two] using mul_self_le_mul_self ha hab
  rcases le_total (centralFlatDistance y) (wallFlatDistance y) with h | h
  · rw [max_eq_right h]
    exact ⟨fun alt => alt.elim (fun l => (anti (le_max_left _ _) h).trans_lt l) id,Or.inr⟩
  · rw [max_eq_left h]
    exact ⟨fun alt => alt.elim id (fun l => (anti (le_max_left _ _) h).trans_lt l),Or.inl⟩

/-- Both initial mismatch sets accumulate on the transition strips. -/
theorem transition_overlap_distance {y : ℝ} (hy : y ∈ Set.Icc 4 6 ∨ y ∈ Set.Icc 14 16) :
    centralFlatDistance y=0 ∧ wallFlatDistance y=0 := by
  rcases hy with h | h
  · exact ⟨max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h.2)),
      max_eq_left (max_le (sub_nonpos.mpr h.1) (by linarith [h.2]))⟩
  · exact ⟨max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h.1)),
      max_eq_left (max_le (by linarith [h.1]) (sub_nonpos.mpr h.2))⟩

/-- Concrete sufficient distance for either reference to reach the
    specified finite-strip boundary through the entire comparison time. -/
theorem comparison_interior_reach {t V d : ℝ} (ht : 0 < t) (hT : t ≤ 1/14)
    (hV : V ≤ 3) (hd : 3/10 ≤ d) :
    comparisonBoundary t V d < -(147/100)+(305/100)*t := by
  have prod := mul_le_mul hT (show (1/2:ℝ)+t ≤ 1/2+1/14 by linarith)
    (by linarith : 0 ≤ (1/2:ℝ)+t) (by norm_num : (0:ℝ) ≤ 1/14)
  have rad : (66/100)*t*((1/2)+t) ≤ (33/200 : ℝ)^2 := by linarith
  have root := Real.sqrt_le_sqrt rad
  rw [Real.sqrt_sq (by norm_num)] at root
  have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3/10) hd
  have penalty : (63/200 : ℝ) ≤ d^2/(4*t) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  unfold comparisonBoundary
  linarith only [root,penalty,mul_le_mul_of_nonneg_right hV ht.le,ht]

/-- The central-reference heat cost alone puts its boundary to the right
    of the target. The planar boundary has a separate zero-loss estimate. -/
theorem comparison_transition_gap :
    (1/14:ℝ)-130/100 < comparisonBoundary (1/14) (13/6) 0 := by
  have bound : ((3/20:ℝ)^2) ≤ (66/100)*(1/14)*((1/2)+(1/14)) := by norm_num
  have root := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_sq (by norm_num)] at root
  unfold comparisonBoundary
  linarith

/-- With zero planar-reference loss the union on the transition strips is
    exactly the drift boundary. Its terminal value is bracketed rationally. -/
theorem comparison_transition_planar_union {t V y : ℝ}
    (hy : y ∈ Set.Icc 4 6 ∨ y ∈ Set.Icc 14 16) :
    let b : ℝ := -(3/2)+3/1024
    min (comparisonBoundary t V (centralFlatDistance y))
      (b+V*t-(wallFlatDistance y)^2/(4*t)) = b+V*t ∧
    -(135/100) < b+(13/6)*(1/14) ∧ b+(13/6)*(1/14) < -(134/100) ∧
      -(134/100:ℝ) < 1/14-130/100 := by
  obtain ⟨hc,hw⟩ := transition_overlap_distance hy
  dsimp only
  rw [hc,hw]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,comparisonBoundary]
  constructor
  · apply min_eq_right
    nlinarith only [Real.sqrt_nonneg ((66/100)*t*((1/2)+t))]
  · norm_num

/-- The fixed affine slope 27 and the rational initial displacement pay
    the heat budget and reach x=-54 throughout both wall strips and the
    specified central strip. A smaller observing graph inherits the bound. -/
theorem fixed_slope_strip_certificate {t V : ℝ} (ht : 0 ≤ t) (hT : t ≤ 1/14) (hV : V ≤ 3) :
    let b : ℝ := -(3/2)+3/1024
    let bound := fun d : ℝ => b+8/25+(V+2/7)*t+27^2*t-27*d
    (2/7:ℝ)*(8/25)-(2/7)^2/2 > (66/100)/14 ∧
    (∀ d r : ℝ, 39/10 ≤ d → r ≤ bound d → r < -54) ∧
    (∀ y ∈ Set.Icc (99/10:ℝ) (101/10), bound (centralFlatDistance y) < -54) ∧
    (∀ y : ℝ, y ∈ Set.Icc 0 (1/10) ∨ y ∈ Set.Icc (199/10) 20 →
      bound (wallFlatDistance y) < -54) := by
  dsimp only
  have cert {d : ℝ} (hd : 39/10 ≤ d) :
      -(3/2)+3/1024+8/25+(V+2/7)*t+27^2*t-27*d < -54 := by
    nlinarith only [mul_le_mul_of_nonneg_right hV ht,hT,hd]
  refine ⟨by norm_num,fun d r hd hr => hr.trans_lt (cert hd),?_,?_⟩
  · intro y hy
    apply cert
    apply le_max_of_le_right
    exact le_min (by linarith [hy.1]) (by linarith [hy.2])
  · intro y hy
    apply cert
    apply le_max_of_le_right
    rcases hy with left | right
    · exact le_max_of_le_left (by linarith [left.2])
    · exact le_max_of_le_right (by linarith [right.1])

private theorem two_variable_curve_derivative (F : ℝ × ℝ → ℝ) (f g : ℝ → ℝ)
    {s df dg : ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (hF : HasFDerivAt F D (f s,g s)) (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
    HasDerivAt (fun z => F (f z,g z)) (df*D (1,0)+dg*D (0,1)) s := by
  have path : HasDerivAt (fun z => (f z,g z)) (df,dg) s := by
    simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt
  have decomp : ((df,dg) : ℝ × ℝ)=df • (1,0)+dg • (0,1) := by ext <;> simp
  convert hF.comp_hasDerivAt s path using 1
  rw [decomp,map_add,map_smul,map_smul]
  rfl

/-- Differentiating the upstream primitive through both amplitude and
    phase yields the transverse velocity field with its fixed gauge. -/
theorem varying_row_potential_derivative (P : ℝ × ℝ → ℝ) (a s : ℝ → ℝ)
    {x y ap sp u pa : ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (hP : HasFDerivAt P D (x-s y,a y)) (hPx : D (1,0) = -u) (hPa : D (0,1)=pa)
    (ha : HasDerivAt a ap y) (hs : HasDerivAt s sp y) :
    HasDerivAt (fun z => -P (x-s z,a z)) (-sp*u-ap*pa) y := by
  have h := (two_variable_curve_derivative P _ a hP (hs.const_sub x) ha).neg
  convert h using 1
  rw [hPx,hPa]
  ring

/-- Spatial differential constraint and transverse divergence for the
    actual composed functions. B is the amplitude derivative of the
    row primitive, so B_x=-U_a is the stated mixed-derivative input. -/
theorem varying_row_transverse_divergence (U B : ℝ × ℝ → ℝ) (a s p b : ℝ → ℝ)
    {x y pp bp : ℝ} {DU DB : (ℝ × ℝ) →L[ℝ] ℝ}
    (hU : HasFDerivAt U DU (x-s y,a y)) (hB : HasFDerivAt B DB (x-s y,a y))
    (hcross : DB (1,0) = -DU (0,1)) (ha : HasDerivAt a (b y) y)
    (hs : HasDerivAt s (p y) y) (hp : HasDerivAt p pp y) (hb : HasDerivAt b bp y) :
    let row := fun ξ z => U (ξ-s z,a z)
    let amp := fun ξ z => B (ξ-s z,a z)
    let v := fun ξ z => -p z*row ξ z-b z*amp ξ z
    deriv (fun ξ => v ξ y) x = deriv (fun z => row x z) y ∧
    deriv (fun z => v x z) y = (p y)^2*DU (1,0)-pp*row x y-
      2*b y*p y*DU (0,1)-bp*amp x y-(b y)^2*DB (0,1) := by
  dsimp only
  have uy := two_variable_curve_derivative U _ a hU (hs.const_sub x) ha
  have byy := two_variable_curve_derivative B _ a hB (hs.const_sub x) ha
  have ux := two_variable_curve_derivative U (fun ξ : ℝ => ξ-s y) (fun _ => a y) hU
    ((hasDerivAt_id x).sub_const (s y)) (hasDerivAt_const x (a y))
  have bx := two_variable_curve_derivative B (fun ξ : ℝ => ξ-s y) (fun _ => a y) hB
    ((hasDerivAt_id x).sub_const (s y)) (hasDerivAt_const x (a y))
  constructor
  · rw [((ux.const_mul (-p y)).sub (bx.const_mul (b y))).deriv,uy.deriv,hcross]
    ring
  · rw [((hp.neg.mul uy).sub (hb.mul byy)).deriv,hcross]
    ring

/-- Continuity of the two primitive traces along a moving shock gives
    the precise jump of their partial amplitude derivatives. -/
theorem potential_amplitude_trace_jump (Pₗ Pᵣ : ℝ × ℝ → ℝ) (S : ℝ → ℝ)
    {a sa ul ur : ℝ} {Dl Dr : (ℝ × ℝ) →L[ℝ] ℝ}
    (hl : HasFDerivAt Pₗ Dl (S a,a)) (hr : HasFDerivAt Pᵣ Dr (S a,a))
    (hs : HasDerivAt S sa a) (hxl : Dl (1,0) = -ul) (hxr : Dr (1,0) = -ur)
    (matchTrace : (fun z => Pₗ (S z,z))=(fun z => Pᵣ (S z,z))) :
    Dr (0,1)-Dl (0,1)=sa*(ur-ul) := by
  have L := two_variable_curve_derivative Pₗ S id hl hs (hasDerivAt_id a)
  have R := two_variable_curve_derivative Pᵣ S id hr hs (hasDerivAt_id a)
  change HasDerivAt (fun z => Pₗ (S z,z)) _ a at L
  rw [matchTrace] at L
  have eq := L.unique R
  rw [hxl,hxr] at eq
  linarith

/-- For each true jump the residual from the one-dimensional row speed
    vanishes exactly when the added phase speed pays the squared slope. -/
theorem varying_row_jump_iff {ul ur pl pr amp sy sa at_y shift_t : ℝ}
    (hjump : ur ≠ ul) (htrace : pr-pl=sa*(ur-ul)) :
    let slope := sy+sa*at_y
    let l : State := ⟨ul,-sy*ul-at_y*pl+amp⟩
    let r : State := ⟨ur,-sy*ur-at_y*pr+amp⟩
    Jump ((ul+ur)/2+shift_t) 0 slope l r ↔ shift_t=slope^2 := by
  dsimp only
  have trans : (-sy*ur-at_y*pr+amp)-(-sy*ul-at_y*pl+amp)=
      -(sy+sa*at_y)*(ur-ul) := by linear_combination -at_y*htrace
  constructor
  · intro H
    have eq := H.balance
    dsimp only at eq
    rw [trans] at eq
    have zero : (shift_t-(sy+sa*at_y)^2)*(ur-ul)=0 := by linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr hjump))
  · intro h
    refine ⟨trans,?_⟩
    dsimp only
    rw [trans,h]
    ring

/-- Two distinct row slopes force the phase slope and its speed uniquely
    wherever both longitudinal jump laws are satisfied. -/
theorem two_interface_phase_rigidity {p q₁ q₂ st : ℝ} (hne : q₁ ≠ q₂)
    (h₁ : st=(p+q₁)^2) (h₂ : st=(p+q₂)^2) :
    p=-(q₁+q₂)/2 ∧ st=(q₁-q₂)^2/4 := by
  have prod : (q₁-q₂)*(2*p+q₁+q₂)=0 := by linarith only [h₁,h₂]
  have sum := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hne)
  have sol : p=-(q₁+q₂)/2 := by linarith
  refine ⟨sol,?_⟩
  rw [h₁,sol]
  ring

open Filter in
/-- Compatibility of mixed derivatives gives a necessary differential
    condition for a common phase, using only the two local RH laws. -/
theorem common_phase_mixed_compatibility (A B p v : ℝ × ℝ → ℝ)
    {t y At Bt Ay By : ℝ}
    (htA : HasDerivAt (fun s => A (s,y)) At t) (htB : HasDerivAt (fun s => B (s,y)) Bt t)
    (hyA : HasDerivAt (fun z => A (t,z)) Ay y) (hyB : HasDerivAt (fun z => B (t,z)) By y)
    (timeLaws : ∀ᶠ s in nhds t, A (s,y) ≠ B (s,y) ∧
      v (s,y)=(p (s,y)+A (s,y))^2 ∧ v (s,y)=(p (s,y)+B (s,y))^2)
    (rowLaws : ∀ᶠ z in nhds y, A (t,z) ≠ B (t,z) ∧
      v (t,z)=(p (t,z)+A (t,z))^2 ∧ v (t,z)=(p (t,z)+B (t,z))^2)
    (hcomm : deriv (fun s => p (s,y)) t=deriv (fun z => v (t,z)) y) :
    At+Bt+(A (t,y)-B (t,y))*(Ay-By)=0 := by
  have hp : HasDerivAt (fun s => p (s,y)) (-(At+Bt)/2) t := by
    apply (((htA.add htB).neg).div_const 2).congr_of_eventuallyEq
    filter_upwards [timeLaws] with s h
    exact (two_interface_phase_rigidity h.1 h.2.1 h.2.2).1
  have hv : HasDerivAt (fun z => v (t,z)) (2*(A (t,y)-B (t,y))*(Ay-By)/4) y := by
    have hh := (((hyA.sub hyB).pow 2).div_const 4).congr_of_eventuallyEq
      (show (fun z => v (t,z)) =ᶠ[nhds y] (fun z => (A (t,z)-B (t,z))^2/4) by
        filter_upwards [rowLaws] with z h
        exact (two_interface_phase_rigidity h.1 h.2.1 h.2.2).2)
    convert hh using 1
    ring
  rw [hp.deriv,hv.deriv] at hcomm
  linarith

/-- A downstream primitive normalized at a common upstream endpoint
    reproduces the transverse derivative of the prescribed perturbation
    potential, provided that its endpoint value is constant in the row. -/
theorem normalized_initial_row_potential (ψ dψ : ℝ → ℝ → ℝ) {x b y gradient : ℝ}
    (hx : ∀ z ξ, HasDerivAt (fun s => ψ s z) (dψ ξ z) ξ)
    (hi : ∀ z, IntervalIntegrable (fun s => dψ s z) MeasureTheory.volume x b)
    (hend : ∀ z, ψ b z=0) (hy : HasDerivAt (ψ x) gradient y) :
    (∫ ξ in x..b, dψ ξ y) = -ψ x y ∧
      HasDerivAt (fun z => -(∫ ξ in x..b, dψ ξ z)) gradient y := by
  have prim (z : ℝ) : (∫ ξ in x..b, dψ ξ z) = -ψ x z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hx z ξ) (hi z),hend]
    ring
  refine ⟨prim y,?_⟩
  simpa only [prim,neg_neg] using hy

/-- Time differentiation of the shifted row and the already determined
    transverse divergence give the exact extra longitudinal forcing.
    Here F is the time/space profile at fixed amplitude. -/
theorem varying_row_bulk_correction (F : ℝ × ℝ → ℝ) (s : ℝ → ℝ)
    {t x st u p pp b bp ua pa paa vy : ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (hF : HasFDerivAt F D (t,x-s t)) (hs : HasDerivAt s st t)
    (hvy : vy=p^2*D (0,1)-pp*u-2*b*p*ua-bp*pa-b^2*paa) :
    deriv (fun τ => F (τ,x-s τ)) t+vy-D (1,0) =
      (p^2-st)*D (0,1)-pp*u-2*b*p*ua-bp*pa-b^2*paa := by
  have h := two_variable_curve_derivative F id _ hF (hasDerivAt_id t) (hs.const_sub x)
  change HasDerivAt (fun τ => F (τ,x-s τ)) _ t at h
  rw [h.deriv,hvy]
  ring

open MeasureTheory in
/-- Any measurable part of a signed zero-mass row, in particular every
    suffix, contributes at most half the total absolute mass. -/
theorem zero_mass_suffix_bound {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (f : ι → ℝ) (hf : Integrable f μ) (hzero : (∫ z, f z ∂μ)=0)
    {I : Set ι} (hI : MeasurableSet I) :
    |∫ z in I, f z ∂μ| ≤ (∫ z, |f z| ∂μ)/2 := by
  have sum := integral_add_compl hI hf
  have total := integral_add_compl hI hf.abs
  have opp : (∫ z in Iᶜ, f z ∂μ) = -(∫ z in I, f z ∂μ) := by linarith
  have h₁ := abs_integral_le_integral_abs (f := f) (μ := μ.restrict I)
  have h₂ := abs_integral_le_integral_abs (f := f) (μ := μ.restrict Iᶜ)
  rw [opp,abs_neg] at h₂
  linarith

open MeasureTheory in
/-- The initial compression budget survives the specified horizon.
    No lower bound on the compression or its derivative is used. -/
theorem row_compression_upper_budget (m dm : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ 1/14)
    (hi : m 0 ≤ 10) (hc : Continuous m)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt m (dm s) s)
    (hr : ∀ s ∈ Set.Icc 0 t, dm s ≤ (m s+3)^2) :
    m t ≤ 13/(1-13*t)-3 ∧ m t ≤ 179 := by
  let P := fun s : ℝ => ∫ z in (0:ℝ)..s, m z+3
  let H := fun s : ℝ => (1-13*s)*(m s+3)-13
  have cc : Continuous (fun z => m z+3) := hc.add continuous_const
  have hP (s : ℝ) : HasDerivAt P (m s+3) s := intervalIntegral.integral_hasDerivAt_right
    (cc.intervalIntegrable _ _) cc.stronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt
  have hH (s : ℝ) (hs : s ∈ Set.Icc 0 t) : HasDerivAt H
      (-13*(m s+3)+(1-13*s)*dm s) s := by
    convert ((((hasDerivAt_id s).const_mul 13).const_sub 1).mul ((hd s hs).add_const 3)).sub_const 13 using 1
    simp
  have hG (s : ℝ) (hs : s ∈ Set.Icc 0 t) : HasDerivAt
      (fun z => Real.exp (-P z)*H z)
      (Real.exp (-P s)*((1-13*s)*dm s-13*(m s+3)-(m s+3)*H s)) s := by
    convert ((hP s).neg.exp.mul (hH s hs)) using 1
    ring
  have hinc := motion_increment ht hG (fun s hs => (show
    Real.exp (-P s)*((1-13*s)*dm s-13*(m s+3)-(m s+3)*H s) ≤ 0 by
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      dsimp [H]
      nlinarith only [mul_le_mul_of_nonneg_left (hr s hs) (show 0 ≤ 1-13*s by linarith [hs.2])]))
  change Real.exp (-P t)*H t-Real.exp (-P 0)*H 0 ≤ 0*(t-0) at hinc
  have H0 : H 0 ≤ 0 := by dsimp [H]; linarith
  have Ht := nonpos_of_mul_nonpos_right (show Real.exp (-P t)*H t ≤ 0 by
    linarith only [hinc,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-P 0)).le H0]) (Real.exp_pos _)
  dsimp [H] at Ht
  have denom : 0 < 1-13*t := by linarith
  have upper : m t+3 ≤ 13/(1-13*t) := (le_div_iff₀ denom).mpr (by linarith only [Ht])
  have numeric : 13/(1-13*t) ≤ 182 := (div_le_iff₀ denom).mpr (by linarith)
  exact ⟨by linarith,by linarith⟩

/-- Increasing unit-scale moving weight. -/
def movingLogistic (s : ℝ) : ℝ := (1+Real.exp (-s))⁻¹
def movingLogisticSlope (s : ℝ) : ℝ := movingLogistic s*(1-movingLogistic s)

/-- Actual two derivatives and the absolute curvature estimate, on the
    entire real line. -/
theorem moving_logistic_derivatives (s : ℝ) :
    HasDerivAt movingLogistic (movingLogisticSlope s) s ∧
    HasDerivAt movingLogisticSlope (movingLogisticSlope s*(1-2*movingLogistic s)) s ∧
    0 < movingLogisticSlope s ∧
    |movingLogisticSlope s*(1-2*movingLogistic s)| ≤ movingLogisticSlope s := by
  have den : 0 < 1+Real.exp (-s) := by positivity
  have first : HasDerivAt movingLogistic (movingLogisticSlope s) s := by
    unfold movingLogisticSlope movingLogistic
    convert ((((hasDerivAt_id s).neg.exp).const_add 1).inv den.ne') using 1
    simp only [id_eq]
    field_simp
    ring
  have gpos : 0 < movingLogistic s := inv_pos.mpr den
  have gsmall : movingLogistic s < 1 := by
    unfold movingLogistic
    rw [← one_div]
    apply (div_lt_iff₀ den).mpr
    linarith [Real.exp_pos (-s)]
  have slope : 0 < movingLogisticSlope s := mul_pos gpos (sub_pos.mpr gsmall)
  refine ⟨first,?_,slope,?_⟩
  · unfold movingLogisticSlope at *
    convert first.mul (first.const_sub 1) using 1
    ring
  · rw [abs_mul,abs_of_pos slope]
    calc
      _ ≤ movingLogisticSlope s*1 := mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith,by linarith⟩) slope.le
      _ = _ := mul_one _

/-- Unit-scale slope is bounded below throughout a moving observation
    window. The bound is explicit and independent of the center. -/
theorem moving_logistic_window_floor {s : ℝ} (hs : |s| ≤ 1) :
    1/(2+2*Real.exp 1) ≤ movingLogisticSlope s := by
  have den : 0 < 2+Real.exp s+Real.exp (-s) := by positivity
  have eq : movingLogisticSlope s=1/(2+Real.exp s+Real.exp (-s)) := by
    unfold movingLogisticSlope movingLogistic
    rw [Real.exp_neg]
    have ep := (Real.exp_pos s).ne'
    field_simp
    ring
  rw [eq]
  apply one_div_le_one_div_of_le den
  linarith only [Real.exp_le_exp.mpr (abs_le.mp hs).2,
    Real.exp_le_exp.mpr (show -s ≤ 1 by linarith only [(abs_le.mp hs).1])]

/-- The scaled moving weight at speed three pays its viscous curvature,
    leaving simultaneous longitudinal and transverse dissipation. -/
theorem flat_logistic_window_dissipation {ν h V e v : ℝ} (s : ℝ) (hν : 0 ≤ ν)
    (hh : 0 < h) (hscale : 3*ν ≤ h) (hV : V ≤ 13/6) :
    let w := movingLogisticSlope s/h
    let curvature := movingLogisticSlope s*(1-2*movingLogistic s)/h^2
    w*((V-3)*e^2/2-v^2/2)+ν*curvature*e^2/2 ≤ -w*(e^2+v^2)/4 := by
  let d := movingLogisticSlope s
  let c := d*(1-2*movingLogistic s)
  have facts := moving_logistic_derivatives s
  have cd : c ≤ d := (le_abs_self c).trans facts.2.2.2
  have dpos : 0 ≤ d := facts.2.2.1.le
  have wpos : 0 ≤ d/h := div_nonneg dpos hh.le
  have cap : ν*c/h^2 ≤ (d/h)/3 := by
    apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
    have cancel : (d/h)/3*h^2 = (h/3)*d := by field_simp; ring
    rw [cancel]
    exact (mul_le_mul_of_nonneg_left cd hν).trans (mul_le_mul_of_nonneg_right (by linarith) dpos)
  have cf : (d/h)*(V-3)+ν*c/h^2 ≤ -(d/h)/2 := by
    linarith only [cap,mul_le_mul_of_nonneg_right hV wpos]
  change d/h*((V-3)*e^2/2-v^2/2)+ν*(c/h^2)*e^2/2 ≤ -(d/h)*(e^2+v^2)/4
  have finish (W Q : ℝ) (hw : 0 ≤ W) (hq : W*(V-3)+Q ≤ -W/2) :
      W*((V-3)*e^2/2-v^2/2)+Q*e^2/2 ≤ -W*(e^2+v^2)/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg e),mul_nonneg hw (sq_nonneg v)]
  simpa only [mul_div_assoc] using finish _ _ wpos cf

open MeasureTheory in
/-- On a finite spacetime measure, accumulated weighted transverse
    dissipation bounds the measure of every closed-threshold excursion
    observed where the moving weight exceeds its window floor. -/
theorem window_excursion_measure {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsFiniteMeasure μ]
    (v w : ι → ℝ) (I : Set ι) (hI : MeasurableSet I) {κ a : ℝ} (hk : 0 < κ) (ha : 0 < a)
    (hfloor : ∀ i ∈ I, κ ≤ w i ∧ a ≤ |v i|) (hw : ∀ᵐ i ∂μ, 0 ≤ w i)
    (hi : Integrable (fun i => w i*(v i)^2) μ) :
    μ.real I ≤ (∫ i, w i*(v i)^2 ∂μ)/(κ*a^2) := by
  have pt : I.indicator (fun _ : ι => κ*a^2) ≤ᵐ[μ] fun i => w i*(v i)^2 := by
    filter_upwards [hw] with i hp
    by_cases hm : i ∈ I
    · rw [Set.indicator_of_mem hm]
      obtain ⟨hk',ha'⟩ := hfloor i hm
      have vs : a^2 ≤ (v i)^2 := by
        simpa only [← pow_two,sq_abs] using mul_self_le_mul_self ha.le ha'
      exact mul_le_mul hk' vs (sq_nonneg _) hp
    · rw [Set.indicator_of_not_mem hm]
      exact mul_nonneg hp (sq_nonneg _)
  have bound := integral_mono_ae ((integrable_const _).indicator hI) hi pt
  rw [integral_indicator hI,setIntegral_const,smul_eq_mul] at bound
  exact (le_div_iff₀ (mul_pos hk (sq_pos_of_pos ha))).mpr bound

/-- The prescribed mollifier is exponentially flat at its left support
    endpoint. The estimate holds on the entire closed edge interval. -/
theorem seed_transition_edge_bound {s r : ℝ} (_hr : 0 < r) (hs : s ∈ Set.Icc 0 r) :
    0 ≤ seedBump (s-1) ∧ seedBump (s-1) ≤ Real.exp (-(1/(2*r))) := by
  unfold seedBump
  split
  next inside =>
    refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
    unfold seedCoord
    have sq : (s-1)^2 < 1 := by
      have h := mul_self_lt_mul_self (abs_nonneg (s-1)) inside
      simpa only [← pow_two,sq_abs,one_pow] using h
    have small : 1-(s-1)^2 ≤ 2*r := by nlinarith only [hs.2,sq_nonneg s]
    rw [← one_div]
    exact neg_le_neg (one_div_le_one_div_of_le (sub_pos.mpr sq) small)
  next => exact ⟨le_rfl,(Real.exp_pos _).le⟩

open MeasureTheory in
/-- The actual row amplitude obtained by integrating the unit bump from
    its support endpoint is small on the nonflat matching collar. -/
theorem integrated_transition_edge {Z r : ℝ} (hZ : 0 < Z) (hr : 0 < r)
    (hi : IntervalIntegrable (fun s => seedBump (s-1)) volume 0 r) :
    let A := (∫ s in (0:ℝ)..r, seedBump (s-1))/Z
    0 ≤ A ∧ A ≤ r*Real.exp (-(1/(2*r)))/Z := by
  have lower := intervalIntegral.integral_nonneg (μ := volume) hr.le
    (fun s hs => (seed_transition_edge_bound hr hs).1)
  have upper := intervalIntegral.integral_mono_on hr.le hi intervalIntegrable_const
    (fun s hs => (seed_transition_edge_bound hr hs).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at upper
  exact ⟨div_nonneg lower hZ.le,div_le_div_of_nonneg_right upper hZ.le⟩

/-- The exact two derivatives of a smooth amplitude cap expose every
    term carrying a negative power of the cap width. -/
theorem smooth_transition_cap_derivatives (A dA χ dχ : ℝ → ℝ)
    {y y₀ h A₂ χ₂ : ℝ} (hh : 0 < h)
    (ha : HasDerivAt A (dA y) y) (hda : HasDerivAt dA A₂ y)
    (hc : HasDerivAt χ (dχ ((y-y₀)/h)) ((y-y₀)/h))
    (hdc : HasDerivAt dχ χ₂ ((y-y₀)/h)) :
    let q := fun z => (z-y₀)/h
    let d := fun z => dA z*χ (q z)+A z*dχ (q z)/h
    HasDerivAt (fun z => A z*χ (q z)) (d y) y ∧
    HasDerivAt d (A₂*χ (q y)+2*dA y*dχ (q y)/h+A y*χ₂/h^2) y := by
  dsimp only
  have hq := ((hasDerivAt_id y).sub_const y₀).div_const h
  have c := hc.comp y hq
  have dc := hdc.comp y hq
  constructor
  · convert ha.mul c using 1
    simp only [Function.comp_apply,id_eq]
    ring
  · convert (hda.mul c).add ((ha.mul dc).div_const h) using 1
    simp only [Function.comp_apply,id_eq]
    field_simp [hh.ne']
    ring

/-- Extending the strip of exact initial agreement by Δ moves an affine
    comparison boundary left by mΔ, at every time including first contact. -/
theorem extended_collar_affine_gain {m Δ : ℝ} (hm : 0 < m) (hΔ : 0 < Δ) (b v t d : ℝ) :
    b+v*t-m*(d+Δ) = b+v*t-m*d-m*Δ ∧
      b+v*t-m*(d+Δ) < b+v*t-m*d := by
  exact ⟨by ring,by nlinarith only [mul_pos hm hΔ]⟩

/-- The gain for the optimal quadratic transverse cost includes the
    strictly positive Δ² contribution even at an old transition edge. -/
theorem extended_collar_quadratic_gain {t Δ d : ℝ} (ht : 0 < t) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (b : ℝ) :
    b-(d+Δ)^2/(4*t) = b-d^2/(4*t)-(2*d*Δ+Δ^2)/(4*t) ∧
      b-(d+Δ)^2/(4*t) < b-d^2/(4*t) := by
  have pos : 0 < (2*d*Δ+Δ^2)/(4*t) := by positivity
  have eq : b-(d+Δ)^2/(4*t) = b-d^2/(4*t)-(2*d*Δ+Δ^2)/(4*t) := by ring
  exact ⟨eq,by linarith⟩

open MeasureTheory in
/-- Squared row output of a positive kernel. This estimate permits signed
    row data and does not divide by the actual (possibly zero) row mass. -/
theorem source_kernel_row_square {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (k e : ι → ℝ) {R : ℝ} (hR : 0 < R) (hk : Integrable k μ)
    (hke : Integrable (fun x => k x*e x) μ) (hke₂ : Integrable (fun x => k x*(e x)^2) μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ k x) (hrow : (∫ x, k x ∂μ) ≤ R) :
    (∫ x, k x*e x ∂μ)^2 ≤ R*(∫ x, k x*(e x)^2 ∂μ) := by
  let m := (∫ x, k x*e x ∂μ)/R
  have pt : ∀ᵐ x ∂μ, (2*m)*(k x*e x)-m^2*k x ≤ k x*(e x)^2 := by
    filter_upwards [hpos] with x hx
    nlinarith only [mul_nonneg hx (sq_nonneg (e x-m))]
  have cmp := integral_mono_ae ((hke.const_mul (2*m)).sub (hk.const_mul (m^2))) hke₂ pt
  change (∫ x, (2*m)*(k x*e x)-m^2*k x ∂μ) ≤ _ at cmp
  rw [integral_sub (hke.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul] at cmp
  have eq : m*R=∫ x, k x*e x ∂μ := div_mul_cancel₀ _ hR.ne'
  have est : m^2*R ≤ ∫ x, k x*(e x)^2 ∂μ := by
    nlinarith only [cmp,mul_le_mul_of_nonneg_left hrow (sq_nonneg m),congrArg (fun z => m*z) eq]
  rw [← eq]
  nlinarith only [mul_le_mul_of_nonneg_left est hR.le]

open MeasureTheory in
private theorem nonnegative_iterated_integral_comm {ι κ : Type*} [MeasurableSpace ι]
    [MeasurableSpace κ] (μ : Measure ι) (ν : Measure κ) [SFinite μ] [SFinite ν]
    (f : ι → κ → ℝ) (hf : Measurable (Function.uncurry f)) (hp : ∀ i j, 0 ≤ f i j)
    (hx : ∀ i, Integrable (f i) ν) (hy : ∀ j, Integrable (fun i => f i j) μ)
    (hxy : Integrable (fun i => ∫ j, f i j ∂ν) μ)
    (hyx : Integrable (fun j => ∫ i, f i j ∂μ) ν) :
    (∫ i, ∫ j, f i j ∂ν ∂μ) = ∫ j, ∫ i, f i j ∂μ ∂ν := by
  have p₁ (i : ι) : 0 ≤ ∫ j, f i j ∂ν := integral_nonneg (hp i)
  have p₂ (j : κ) : 0 ≤ ∫ i, f i j ∂μ := integral_nonneg (fun i => hp i j)
  have xeq (i : ι) := ofReal_integral_eq_lintegral_ofReal (hx i) (Filter.Eventually.of_forall (hp i))
  have yeq (j : κ) := ofReal_integral_eq_lintegral_ofReal (hy j) (Filter.Eventually.of_forall (fun i => hp i j))
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg p₁) (integral_nonneg p₂)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hxy (Filter.Eventually.of_forall p₁),
      ofReal_integral_eq_lintegral_ofReal hyx (Filter.Eventually.of_forall p₂)]
  simp_rw [xeq,yeq]
  exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hf).aemeasurable

open MeasureTheory in
/-- The row and column masses control the squared L² error by RC. The
    interchange of the actual nonnegative energy integrals uses Tonelli. -/
theorem row_source_schur_energy {ι κ : Type*} [MeasurableSpace ι] [MeasurableSpace κ]
    (μ : Measure ι) (ν : Measure κ) [SFinite μ] [SFinite ν] (K : ι → κ → ℝ) (e : κ → ℝ)
    {R C : ℝ} (hR : 0 < R) (hpos : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, (∫ j, K i j ∂ν) ≤ R) (hcol : ∀ j, (∫ i, K i j ∂μ) ≤ C)
    (hi₀ : ∀ i, Integrable (K i) ν) (hi₁ : ∀ i, Integrable (fun j => K i j*e j) ν)
    (hi₂ : ∀ i, Integrable (fun j => K i j*(e j)^2) ν)
    (hj₂ : ∀ j, Integrable (fun i => K i j*(e j)^2) μ)
    (hjoint : Measurable (fun p : ι × κ => K p.1 p.2*(e p.2)^2))
    (hxy : Integrable (fun i => ∫ j, K i j*(e j)^2 ∂ν) μ)
    (hyx : Integrable (fun j => ∫ i, K i j*(e j)^2 ∂μ) ν)
    (het : Integrable (fun j => (e j)^2) ν)
    (hout : Integrable (fun i => (∫ j, K i j*e j ∂ν)^2) μ) :
    (∫ i, (∫ j, K i j*e j ∂ν)^2 ∂μ) ≤ R*C*(∫ j, (e j)^2 ∂ν) := by
  have row (i : ι) := source_kernel_row_square ν (K i) e hR (hi₀ i) (hi₁ i) (hi₂ i)
    (Filter.Eventually.of_forall (hpos i)) (hrow i)
  have bound := integral_mono hout (hxy.const_mul R) row
  change _ ≤ (∫ i, R*(∫ j, K i j*(e j)^2 ∂ν) ∂μ) at bound
  rw [integral_const_mul,nonnegative_iterated_integral_comm μ ν (fun i j => K i j*(e j)^2)
    hjoint (fun i j => mul_nonneg (hpos i j) (sq_nonneg _)) hi₂ hj₂ hxy hyx] at bound
  have col (j : κ) : (∫ i, K i j*(e j)^2 ∂μ) ≤ C*(e j)^2 := by
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  have b := integral_mono hyx (het.const_mul C) col
  change _ ≤ (∫ j, C*(e j)^2 ∂ν) at b
  rw [integral_const_mul] at b
  rw [mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left b hR.le)

/-- On a genuinely nonflat strip next to y=4, moving the edge of agreement
    to y=4+δ leaves a time-uniform strict spatial margin even after
    reserving half the endpoint penalty. -/
theorem transition_half_collar_gain {δ T t y : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hT : t ≤ T)
    (hy : y ∈ Set.Icc 4 (4+δ/2)) :
    let d := 4+δ-y
    δ/2 ≤ d ∧ 0 < δ^2/(32*T) ∧ δ^2/(32*T)+δ^2/(32*T) ≤ d^2/(4*t) := by
  dsimp only
  have d : δ/2 ≤ 4+δ-y := by linarith [hy.2]
  have posT := ht.trans_le hT
  have sq := mul_self_le_mul_self (show 0 ≤ δ/2 by linarith) d
  have mono : δ^2/(16*T) ≤ δ^2/(16*t) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (show 16*t ≤ 16*T by linarith)
  refine ⟨d,by positivity,?_⟩
  calc
    _ = δ^2/(16*T) := by ring
    _ ≤ _ := mono
    _ ≤ (4+δ-y)^2/(4*t) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 16*t) (by positivity : 0 < 4*t)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right sq ht.le]

/-- The comoving phase and its first derivative on each half of the frequency axis. -/
theorem deep_tail_phase_derivatives (X t k ξ : ℝ) (hξ : ξ ≠ 0) :
    HasDerivAt (fun s : ℝ => X*s - t*k^2/s) (X+t*k^2/ξ^2) ξ ∧
    HasDerivAt (fun s : ℝ => X + t*k^2/s^2) (-2*t*k^2/ξ^3) ξ := by
  constructor
  · convert (((hasDerivAt_id ξ).const_mul X).sub
      ((hasDerivAt_const ξ (t*k^2)).div (hasDerivAt_id ξ) hξ)) using 1
    simp only [id_eq]
    field_simp [hξ]
  · convert ((hasDerivAt_const ξ X).add
      ((hasDerivAt_const ξ (t*k^2)).div ((hasDerivAt_id ξ).pow 2) (pow_ne_zero 2 hξ))) using 1
    simp only [id_eq]
    field_simp [hξ]
    ring

/-- Outside the stationary ray cone the denominator in an integration by parts is uniform. -/
theorem deep_tail_nonstationary_cone {X L t k σ ξ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hx : X ≤ -L) (hband : σ ≤ |ξ|)
    (hcone : 2*t*k^2 ≤ L*σ^2) : X+t*k^2/ξ^2 ≤ -L/2 := by
  have hpos : 0 < |ξ| := lt_of_lt_of_le hσ hband
  have hξ : ξ ≠ 0 := abs_pos.mp hpos
  have hsq := mul_self_le_mul_self hσ.le hband
  rw [← sq, ← sq, sq_abs] at hsq
  have hratio : t*k^2/ξ^2 ≤ L/2 := (div_le_iff₀ (sq_pos_of_ne_zero hξ)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hsq hL.le])
  linarith

/-- Quotient differentiation for the amplitude divided by the phase derivative. -/
theorem deep_tail_quotient_derivative {A D : ℝ → ℝ} {A' D' ξ δ : ℝ}
    (hA : HasDerivAt A A' ξ) (hD : HasDerivAt D D' ξ)
    (hδ : 0 < δ) (hgap : δ ≤ |D ξ|) :
    HasDerivAt (fun s => A s/D s) ((A'*D ξ-A ξ*D')/(D ξ)^2) ξ ∧
    |(A'*D ξ-A ξ*D')/(D ξ)^2| ≤ |A'|/δ + |A ξ| * |D'|/δ^2 := by
  have hp := lt_of_lt_of_le hδ hgap
  have hn := abs_pos.mp hp
  constructor
  · exact hA.div hD hn
  · have eq : (A'*D ξ-A ξ*D')/(D ξ)^2 = A'/D ξ-(A ξ*D')/(D ξ)^2 := by
      field_simp [hn]
      ring
    rw [eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_pow]
    exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hδ hgap)
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hgap 2))

open MeasureTheory Set in
/-- Interval integration by parts with a bounded primitive. For a phase φ take
    P = sin ∘ φ, B = (cos ∘ φ) φ' and w = A / φ'. -/
theorem deep_tail_oscillatory_interval {a b : ℝ} (hab : a ≤ b)
    {w dw P B : ℝ → ℝ} (hw : ∀ x ∈ uIcc a b, HasDerivAt w (dw x) x)
    (hP : ∀ x ∈ uIcc a b, HasDerivAt P (B x) x)
    (hcap : ∀ x ∈ Icc a b, |P x| ≤ 1)
    (hi : IntervalIntegrable (fun x => dw x*P x) volume a b)
    (hj : IntervalIntegrable (fun x => w x*B x) volume a b)
    (hd : IntervalIntegrable (fun x => |dw x|) volume a b) :
    |∫ x in a..b, w x*B x| ≤ |w a|+|w b|+∫ x in a..b, |dw x| := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (hw x hx).mul (hP x hx)) (hi.add hj)
  rw [intervalIntegral.integral_add hi hj] at h
  have hprod (x : ℝ) (hx : x ∈ Icc a b) : |w x*P x| ≤ |w x| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hcap x hx) (abs_nonneg (w x))
  have hrem : |∫ x in a..b, dw x*P x| ≤ ∫ x in a..b, |dw x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_on hab hi.norm hd ?_)
    intro x hx
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hcap x hx) (abs_nonneg (dw x))
  have heq : (∫ x in a..b, w x*B x) =
      w b*P b - w a*P a - ∫ x in a..b, dw x*P x := by linarith
  rw [heq]
  have ha := hprod a ⟨le_rfl,hab⟩
  have hb := hprod b ⟨hab,le_rfl⟩
  have hend := abs_sub (w b*P b) (w a*P a)
  exact (abs_sub _ _).trans (by linarith)

open MeasureTheory Set in
/-- A heat multiplier on one frequency half-axis has total variation at most
    one, uniformly down to zero viscosity and up to an arbitrary cutoff. -/
theorem deep_tail_heat_variation {a b q : ℝ} (hab : a ≤ b) (hq : 0 ≤ q)
    (hside : 0 ≤ a ∨ b ≤ 0) :
    (∫ x in a..b, |(-2*q*x)*Real.exp (-q*x^2)|) ≤ 1 := by
  let H := fun x : ℝ => Real.exp (-q*x^2)
  let D := fun x : ℝ => (-2*q*x)*H x
  have hd (x : ℝ) : HasDerivAt H (D x) x := by
    dsimp [H,D]
    convert (((hasDerivAt_id x).pow 2).const_mul (-q)).exp using 1
    simp only [id_eq]
    ring
  have hc : Continuous D := by dsimp [D,H]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun x _ => hd x) (hc.intervalIntegrable a b)
  have hbox (x : ℝ) : 0 ≤ H x ∧ H x ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sq_nonneg x)
  change (∫ x in a..b, |D x|) ≤ 1
  rcases hside with ha | hb
  · have hsign : ∀ x ∈ uIcc a b, |D x| = -D x := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith : -2*q ≤ 0) (ha.trans hx.1)) (hbox x).1)
    rw [intervalIntegral.integral_congr hsign, intervalIntegral.integral_neg, h]
    linarith [(hbox b).1,(hbox a).2]
  · have hsign : ∀ x ∈ uIcc a b, |D x| = D x := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact abs_of_nonneg (mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (by linarith : -2*q ≤ 0) (hx.2.trans hb)) (hbox x).1)
    rw [intervalIntegral.integral_congr hsign, h]
    linarith [(hbox a).1,(hbox b).2]

/-- Quadratic interaction phase for longitudinal frequencies a,b and transverse
    frequencies k,l, expressed through the output and first-input slopes. -/
theorem duhamel_phase_factorization (a b k l : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a+b ≠ 0) :
    b*(k^2/a+l^2/b-(k+l)^2/(a+b)) =
      a*(a+b)*((k+l)/(a+b)-k/a)^2 := by
  field_simp [ha,hb,hs]
  ring

/-- The longitudinal derivative divided by the phase difference gains two
    powers of the slope gap, including interactions of opposite signs. -/
theorem duhamel_slope_gap {a b k l A B : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a+b ≠ 0) (horder : |b| ≤ |a|) (hgap : A < B)
    (hin : |k/a| ≤ A) (hout : B ≤ |(k+l)/(a+b)|) :
    |a+b| ≤ |k^2/a+l^2/b-(k+l)^2/(a+b)| / (B-A)^2 := by
  let Δ := k^2/a+l^2/b-(k+l)^2/(a+b)
  let d := (k+l)/(a+b)-k/a
  have htri : |(k+l)/(a+b)| ≤ |d| + |k/a| := by
    convert abs_add_le d (k/a) using 1
    simp [d]
  have hd : B-A ≤ |d| := by linarith
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hgap.le) hd 2
  rw [sq_abs] at hpow
  have hid := congrArg abs (duhamel_phase_factorization a b k l ha hb hs)
  simp only [abs_mul,abs_pow,sq_abs] at hid
  change |b| * |Δ| = |a| * |a+b| * d^2 at hid
  have h1 := mul_le_mul_of_nonneg_right horder (abs_nonneg Δ)
  have h2 := mul_le_mul_of_nonneg_left hpow (abs_nonneg (a+b))
  have h3 : |a+b| * d^2 ≤ |Δ| := (le_of_mul_le_mul_left
    (show |a| * (|a+b| * d^2) ≤ |a| * |Δ| by rw [← mul_assoc, ← hid]; exact h1)
    (abs_pos.mpr ha))
  exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hgap))).mpr (h2.trans h3)

/-- Damped interaction kernel with arbitrary imaginary offset. The real
    endpoints suffice to control its norm throughout the time interval. -/
theorem duhamel_exponential_kernel {C z : ℂ} {T : ℝ} (h₀ : C.re ≤ 0)
    (hT : C.re + T*z.re ≤ 0) (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    HasDerivAt (fun r : ℝ => Complex.exp (C + (r : ℂ)*z))
      (Complex.exp (C+(s : ℂ)*z)*z) s ∧ ‖Complex.exp (C+(s : ℂ)*z)‖ ≤ 1 := by
  constructor
  · simpa only [id_eq,one_mul,zero_add] using
      ((hasDerivAt_const (s : ℂ) C).add ((hasDerivAt_id (s : ℂ)).mul_const z)).cexp.comp_ofReal
  · rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    by_cases hz : 0 ≤ z.re
    · linarith [mul_le_mul_of_nonneg_right hs.2 hz]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_ge hz)]

open MeasureTheory Set in
/-- A complex, time-dependent amplitude in a dissipative Duhamel integral.
    The cost is the endpoint amplitudes and their time variation; the gap is
    the imaginary part of the logarithmic derivative of the kernel. -/
theorem duhamel_time_variation {T : ℝ} (hT : 0 ≤ T) {z : ℂ}
    {K F dF : ℝ → ℂ} (hK : ∀ s ∈ uIcc 0 T, HasDerivAt K (K s*z) s)
    (hF : ∀ s ∈ uIcc 0 T, HasDerivAt F (dF s) s)
    (hcap : ∀ s ∈ Icc 0 T, ‖K s‖ ≤ 1)
    (hFK : IntervalIntegrable (fun s => F s*K s) volume 0 T)
    (hdK : IntervalIntegrable (fun s => dF s*K s) volume 0 T)
    (hd : IntervalIntegrable (fun s => ‖dF s‖) volume 0 T) :
    |z.im| * ‖∫ s in (0:ℝ)..T, F s*K s‖ ≤ ‖F 0‖+‖F T‖+∫ s in (0:ℝ)..T, ‖dF s‖ := by
  have hder s (hs : s ∈ uIcc 0 T) :
      HasDerivAt (fun r => F r*K r) (dF s*K s+(F s*K s)*z) s := by
    simpa only [mul_assoc] using (hF s hs).mul (hK s hs)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hdK.add (hFK.mul_const z))
  rw [intervalIntegral.integral_add hdK (hFK.mul_const z), intervalIntegral.integral_mul_const] at h
  have he : (∫ s in (0:ℝ)..T, F s*K s)*z =
      F T*K T-F 0*K 0-∫ s in (0:ℝ)..T, dF s*K s := by rw [← h]; abel
  have hpair (s : ℝ) (hs : s ∈ Icc 0 T) : ‖F s*K s‖ ≤ ‖F s‖ := by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hcap s hs) (norm_nonneg (F s))
  have hrem : ‖∫ s in (0:ℝ)..T, dF s*K s‖ ≤ ∫ s in (0:ℝ)..T, ‖dF s‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT).trans
      (intervalIntegral.integral_mono_on hT hdK.norm hd ?_)
    intro s hs
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hcap s hs) (norm_nonneg (dF s))
  have hleft := hpair 0 ⟨le_rfl,hT⟩
  have hright := hpair T ⟨hT,le_rfl⟩
  have hends := norm_sub_le (F T*K T) (F 0*K 0)
  have hsplit := norm_sub_le (F T*K T-F 0*K 0) (∫ s in (0:ℝ)..T, dF s*K s)
  rw [← he, norm_mul] at hsplit
  have hfreq := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z)
    (norm_nonneg (∫ s in (0:ℝ)..T, F s*K s))
  linarith only [hleft,hright,hends,hsplit,hrem,hfreq,mul_comm ‖z‖ ‖∫ s in (0:ℝ)..T, F s*K s‖]

/-- An output strictly steeper than both inputs forces cancellation between
    longitudinal frequencies. This conclusion uses no phase gap assumption. -/
theorem duhamel_opposite_frequencies {a b k l A : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a+b ≠ 0) (h₁ : |k/a| ≤ A) (h₂ : |l/b| ≤ A)
    (hout : A < |(k+l)/(a+b)|) : a*b < 0 := by
  rw [abs_div,div_le_iff₀ (abs_pos.mpr ha)] at h₁
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hb)] at h₂
  rw [abs_div,lt_div_iff₀ (abs_pos.mpr hs)] at hout
  by_contra! h
  have hab : |a+b| = |a|+|b| := by
    rcases mul_nonneg_iff.mp h with hpos | hneg
    · rw [abs_of_nonneg (add_nonneg hpos.1 hpos.2),abs_of_nonneg hpos.1,abs_of_nonneg hpos.2]
    · rw [abs_of_nonpos (add_nonpos hneg.1 hneg.2),abs_of_nonpos hneg.1,abs_of_nonpos hneg.2,neg_add]
  rw [hab,mul_add] at hout
  linarith [abs_add_le k l]

/-- Combining the geometric phase gap with the complex integration-by-parts
    budget retains the derivative gain for time-dependent inputs. -/
theorem duhamel_derivative_gain {a b k l A B V J : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a+b ≠ 0) (horder : |b| ≤ |a|) (hgap : A < B)
    (hin : |k/a| ≤ A) (hout : B ≤ |(k+l)/(a+b)|) (hJ : 0 ≤ J)
    (htime : |k^2/a+l^2/b-(k+l)^2/(a+b)| * J ≤ V) :
    |a+b| * J ≤ V / (B-A)^2 := by
  have h := duhamel_slope_gap ha hb hs horder hgap hin hout
  have hp := sq_pos_of_pos (sub_pos.mpr hgap)
  have h₁ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp h) hJ
  apply (le_div_iff₀ hp).mpr
  rw [mul_right_comm (abs (a+b)) J]
  exact h₁.trans htime

/-- Three-input variance equals the total longitudinal frequency times the
    mismatch, with the output slope determined by frequency addition. -/
theorem three_tree_phase_variance (a b c p q r : ℝ) (h : a+b+c ≠ 0) :
    (a+b+c)*(a*p^2+b*q^2+c*r^2-(a*p+b*q+c*r)^2/(a+b+c)) =
      a*b*(p-q)^2+a*c*(p-r)^2+b*c*(q-r)^2 := by
  field_simp [h]
  ring

/-- The three inviscid pairings have an exact common factor even away
    from resonance. Write x and y for successive input slope differences. -/
theorem three_tree_factorization {a b c x y : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : x+y ≠ 0) :
    (a+b)^2/(a*b*x^2) + (a+c)^2/(a*c*(x+y)^2) + (b+c)^2/(b*c*y^2) =
    (a*b*x^2+a*c*(x+y)^2+b*c*y^2)*(a*y^2+b*(x+y)^2+c*x^2) /
      (a*b*c*x^2*(x+y)^2*y^2) := by
  field_simp [ha,hb,hc,hx,hy,hd]
  ring

/-- Exact cancellation of the three secular coefficients for a resonant
    triple, without excluding an input slope equal to the output slope. -/
theorem three_tree_resonant_cancellation {a b c p q r : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : a+b+c ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hres : a*p^2+b*q^2+c*r^2 = (a*p+b*q+c*r)^2/(a+b+c)) :
    (a+b)^2/(a*b*(p-q)^2)+(a+c)^2/(a*c*(p-r)^2)+(b+c)^2/(b*c*(q-r)^2) = 0 := by
  have hd : (p-q)+(q-r) = p-r := by ring
  have hgap : (p-q)+(q-r) ≠ 0 := hd ▸ sub_ne_zero.mpr hpr
  have h := three_tree_factorization ha hb hc (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hqr) hgap
  rw [hd] at h
  have hv := three_tree_phase_variance a b c p q r hs
  rw [hres,sub_self,mul_zero] at hv
  rw [h,← hv,zero_mul,zero_div]

/-- A real viscous shift of the imaginary phase denominator changes its
    complex inverse by at most |ρ|/|δ|², for either sign of the shift. -/
theorem three_tree_viscous_inverse {ρ δ : ℝ} (hδ : δ ≠ 0) :
    ‖((ρ : ℂ)+(δ : ℂ)*Complex.I)⁻¹-((δ : ℂ)*Complex.I)⁻¹‖ ≤ |ρ| / δ^2 := by
  let u : ℂ := (ρ : ℂ)+(δ : ℂ)*Complex.I
  let v : ℂ := (δ : ℂ)*Complex.I
  have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ) Complex.I_ne_zero
  have hi : u.im = δ := by simp [u]
  have hu : u ≠ 0 := by intro he; exact hδ (by rw [← hi,he]; rfl)
  have hnorm : ‖v‖ = |δ| := by simp [v]
  have hl : |δ| ≤ ‖u‖ := hi ▸ Complex.abs_im_le_norm u
  have he : u⁻¹-v⁻¹ = -(ρ : ℂ)/(u*v) := by
    field_simp [hu,hv]
    dsimp [u,v]
    ring
  change ‖u⁻¹-v⁻¹‖ ≤ _
  rw [he,norm_div,norm_neg,norm_mul,hnorm,Complex.norm_real,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_left (abs_nonneg ρ) (sq_pos_of_ne_zero hδ)
  simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_right hl (abs_nonneg δ)

open MeasureTheory Set in
/-- Tail energy from a true moment: on S the nonnegative weight is at least L. -/
theorem far_tail_moment_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w f : α → ℝ} {S : Set α} {L : ℝ} (hL : 0 < L) (hS : MeasurableSet S)
    (hw : ∀ z, 0 ≤ w z) (hdeep : ∀ z ∈ S, L ≤ w z)
    (hf : IntegrableOn (fun z => (f z)^2) S μ)
    (hm : Integrable (fun z => w z*(f z)^2) μ) :
    (∫ z in S, (f z)^2 ∂μ) ≤ (∫ z, w z*(f z)^2 ∂μ)/L := by
  have cmp := setIntegral_mono_on (hf.const_mul L) hm.integrableOn hS
    (fun z hz => mul_le_mul_of_nonneg_right (hdeep z hz) (sq_nonneg (f z)))
  rw [integral_const_mul] at cmp
  have bound := setIntegral_le_integral (s := S) hm
    (Filter.Eventually.of_forall (fun z => mul_nonneg (hw z) (sq_nonneg (f z))))
  exact (le_div_iff₀ hL).mpr (by rw [mul_comm]; exact cmp.trans bound)

open MeasureTheory in
/-- A transition-weighted flux costs 1/L times the global energy when
    the transition weight itself is bounded by 1/L. -/
theorem far_tail_transition_flux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} {L : ℝ} (_hL : 0 < L)
    (hg : ∀ z, |g z| ≤ 1/L) (hf : Integrable (fun z => (f z)^2) μ)
    (hi : Integrable (fun z => g z*(f z)^2) μ) :
    |∫ z, g z*(f z)^2 ∂μ| ≤ (∫ z, (f z)^2 ∂μ)/L := by
  have upper := integral_mono hi.norm (hf.const_mul (1/L)) (fun z => by
    change |g z*(f z)^2| ≤ (1/L)*(f z)^2
    rw [abs_mul,abs_of_nonneg (sq_nonneg (f z))]
    exact mul_le_mul_of_nonneg_right (hg z) (sq_nonneg _))
  rw [integral_const_mul] at upper
  calc
    _ ≤ ∫ z, ‖g z*(f z)^2‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ (1/L)*(∫ z, (f z)^2 ∂μ) := upper
    _ = _ := by ring

open MeasureTheory Set in
/-- The area cost of a peak in two dimensions, on any one-sided rectangle
    contained in S.  Ω can be the sum of independent directional moduli. -/
theorem far_tail_rectangle_peak (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    {x y h k Ω : ℝ} {S : Set (ℝ × ℝ)} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hsub : Icc x (x+h) ×ˢ Icc y (y+k) ⊆ S)
    (hi : IntegrableOn (fun z => (f z)^2) S volume)
    (hosc : ∀ z ∈ Icc x (x+h) ×ˢ Icc y (y+k), |f p-f z| ≤ Ω) :
    h*k*(max 0 (|f p|-Ω))^2 ≤ ∫ z in S, (f z)^2 := by
  let D := Icc x (x+h) ×ˢ Icc y (y+k)
  let P := max 0 (|f p|-Ω)
  have hx : x ≤ x+h := by linarith
  have hy : y ≤ y+k := by linarith
  have hd : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hm : volume D < ⊤ := by
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have harea : volume.real D = h*k := by
    dsimp [D]
    rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc_of_le hx,
      Real.volume_real_Icc_of_le hy]
    ring
  have lower (z : ℝ × ℝ) (hz : z ∈ D) : P^2 ≤ (f z)^2 := by
    have tri := abs_add_le (f p-f z) (f z)
    rw [sub_add_cancel] at tri
    have hp : P ≤ |f z| := max_le (abs_nonneg _) (by linarith [hosc z hz])
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left 0 _) hp 2
  have hrect := setIntegral_mono_on (integrableOn_const.2 (Or.inr hm))
    (hi.mono_set hsub) hd lower
  rw [setIntegral_const,smul_eq_mul,harea] at hrect
  exact hrect.trans (setIntegral_mono_set hi
    (Filter.Eventually.of_forall (fun z => sq_nonneg (f z))) (Filter.Eventually.of_forall hsub))

open MeasureTheory Set in
/-- If the peak-to-rectangle oscillation is at most Ω, a tail budget C/L
    excludes a peak τ at every depth L with C < L h k (τ-Ω)². -/
theorem far_tail_rectangle_exclusion (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    {x y h k Ω τ L C : ℝ} {S : Set (ℝ × ℝ)} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hL : 0 < L) (hτ : Ω ≤ τ) (hsub : Icc x (x+h) ×ˢ Icc y (y+k) ⊆ S)
    (hi : IntegrableOn (fun z => (f z)^2) S volume)
    (hosc : ∀ z ∈ Icc x (x+h) ×ˢ Icc y (y+k), |f p-f z| ≤ Ω)
    (hbudget : (∫ z in S, (f z)^2) ≤ C/L) (hdepth : C < L*(h*k*(τ-Ω)^2)) :
    |f p| < τ := by
  by_contra! hp
  have he := (far_tail_rectangle_peak f p hh hk hsub hi hosc).trans hbudget
  have hs : τ-Ω ≤ max 0 (|f p|-Ω) := (sub_le_sub_right hp Ω).trans (le_max_right _ _)
  have hmin := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hτ) hs 2)
    (mul_nonneg hh hk)
  have hh' := (le_div_iff₀ hL).mp (hmin.trans he)
  linarith only [hdepth,hh',mul_comm L (h*k*(τ-Ω)^2)]

open MeasureTheory Set in
/-- Transfer the longitudinal derivative off v in a row of the source. -/
theorem row_source_derivative_transfer {A₁ A₂ u uₓ v vₓ : ℝ → ℝ} {X b : ℝ}
    (hu : ∀ x ∈ uIcc X b, HasDerivAt u (uₓ x) x)
    (hA : ∀ x ∈ uIcc X b, HasDerivAt A₁ (A₂ (u x)) (u x))
    (hv : ∀ x ∈ uIcc X b, HasDerivAt v (vₓ x) x)
    (hcurv : IntervalIntegrable (fun x => A₂ (u x)*uₓ x*v x) volume X b)
    (hflux : IntervalIntegrable (fun x => A₁ (u x)*vₓ x) volume X b) :
    (∫ x in X..b, A₁ (u x)*vₓ x) =
      A₁ (u b)*v b-A₁ (u X)*v X-∫ x in X..b, A₂ (u x)*uₓ x*v x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => ((hA x hx).comp x (hu x hx)).mul (hv x hx)) (hcurv.add hflux)
  simp only [Function.comp_apply] at h
  rw [intervalIntegral.integral_add hcurv hflux] at h
  linarith

open MeasureTheory Set in
/-- Leibniz rule for an actual moving row integral. The two components of
    the gradient of a row primitive P are F and Y. Only Y_x is integrated. -/
theorem row_source_moving_integral {P F Y : ℝ × ℝ → ℝ} {dY b : ℝ → ℝ}
    {X y b' : ℝ} (hb : HasDerivAt b b' y)
    (hP : ∀ q, HasFDerivAt P
      (F q • ContinuousLinearMap.fst ℝ ℝ ℝ + Y q • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hF : ∀ t, IntervalIntegrable (fun x => F (x,t)) volume X (b t))
    (hY : ∀ x ∈ uIcc X (b y), HasDerivAt (fun r => Y (r,y)) (dY x) x)
    (hd : IntervalIntegrable dY volume X (b y)) :
    HasDerivAt (fun t => ∫ x in X..b t, F (x,t))
      (F (b y,y)*b'+ ∫ x in X..b y, dY x) y := by
  have pair {f g : ℝ → ℝ} {s df dg : ℝ} (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
      HasDerivAt (fun t => (f t,g t)) (df,dg) s := by
    simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt
  have eqn (t : ℝ) : (∫ x in X..b t, F (x,t)) = P (b t,t)-P (X,t) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => P (z,t)) _ (hF t)
    intro x _
    simpa [Function.comp_def] using (hP (x,t)).comp_hasDerivAt
      (f := fun r : ℝ => (r,t)) x (pair (hasDerivAt_id x) (hasDerivAt_const x t))
  have hr := (hP (b y,y)).comp_hasDerivAt (f := fun t => (b t,t)) y (pair hb (hasDerivAt_id y))
  have hl := (hP (X,y)).comp_hasDerivAt (f := fun t => (X,t)) y
    (pair (hasDerivAt_const y X) (hasDerivAt_id y))
  have hy := intervalIntegral.integral_eq_sub_of_hasDerivAt hY hd
  rw [show (fun t => ∫ x in X..b t, F (x,t)) = (fun t => P (b t,t)-P (X,t)) from funext eqn,hy]
  convert hr.sub hl using 1
  simp [Function.comp_def]
  ring

open MeasureTheory Set in
/-- Weighted chemical work after its endpoint term is removed. Strictly
    positive χ' allows division on the integration interval. -/
theorem row_source_weighted_work {χ dχ l dl z dz : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hχ : ∀ x ∈ uIcc a b, HasDerivAt χ (dχ x) x)
    (hl : ∀ x ∈ uIcc a b, HasDerivAt l (dl x) x)
    (hz : ∀ x ∈ uIcc a b, HasDerivAt z (dz x) x)
    (hp : ∀ x ∈ Icc a b, 0 < dχ x)
    (hJ : IntervalIntegrable (fun x => χ x*l x*dz x) volume a b)
    (hK : IntervalIntegrable (fun x => (dχ x*l x+χ x*dl x)*z x) volume a b)
    (hD : IntervalIntegrable (fun x => dχ x*(z x)^2) volume a b)
    (hS : IntervalIntegrable (fun x => (dχ x*l x+χ x*dl x)^2/dχ x) volume a b) :
    |(∫ x in a..b, χ x*l x*dz x) - (χ b*l b*z b-χ a*l a*z a)| ≤
      (1/4:ℝ)*(∫ x in a..b, dχ x*(z x)^2)+∫ x in a..b, (dχ x*l x+χ x*dl x)^2/dχ x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => ((hχ x hx).mul (hl x hx)).mul (hz x hx)) (hK.add hJ)
  rw [intervalIntegral.integral_add hK hJ] at he
  rw [← he,sub_add_eq_sub_sub_swap,sub_self,zero_sub,abs_neg]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (hD.const_mul (1/4:ℝ)) hS]
  apply intervalIntegral.integral_mono_on hab hK.norm ((hD.const_mul (1/4:ℝ)).add hS)
  intro x hx
  let S := dχ x*l x+χ x*dl x
  change |S*z x| ≤ 1/4*(dχ x*(z x)^2)+S^2/dχ x
  have h := hp x hx
  rw [abs_mul]
  have sq := sq_nonneg (dχ x*|z x|-2*|S|)
  simp only [sub_sq,mul_pow,sq_abs] at sq
  calc
    _ ≤ ((dχ x)^2*(z x)^2+4*S^2)/(4*dχ x) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq])
    _ = _ := by field_simp [h.ne']; ring

open MeasureTheory Set in
/-- The transverse derivative of the smooth active progress row. The mixed
    derivative assumption is the smooth compatibility u_y = v_x written
    for a primitive whose x derivative is A(u). -/
theorem row_source_progress_derivative {P Y U : ℝ × ℝ → ℝ}
    {A A₁ A₂ uₓ v vₓ b D : ℝ → ℝ} {X y b' D' : ℝ} (hb : HasDerivAt b b' y)
    (hP : ∀ q, HasFDerivAt P
      (A (U q) • ContinuousLinearMap.fst ℝ ℝ ℝ + Y q • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hF : ∀ t, IntervalIntegrable (fun x => A (U (x,t))) volume X (b t))
    (hY : ∀ x ∈ uIcc X (b y), HasDerivAt (fun r => Y (r,y)) (A₁ (U (x,y))*vₓ x) x)
    (hu : ∀ x ∈ uIcc X (b y), HasDerivAt (fun r => U (r,y)) (uₓ x) x)
    (hA : ∀ x ∈ uIcc X (b y), HasDerivAt A₁ (A₂ (U (x,y))) (U (x,y)))
    (hv : ∀ x ∈ uIcc X (b y), HasDerivAt v (vₓ x) x)
    (hcurv : IntervalIntegrable (fun x => A₂ (U (x,y))*uₓ x*v x) volume X (b y))
    (hflux : IntervalIntegrable (fun x => A₁ (U (x,y))*vₓ x) volume X (b y))
    (hD : HasDerivAt D D' (∫ x in X..b y, A (U (x,y)))) :
    HasDerivAt (fun t => D (∫ x in X..b t, A (U (x,t))))
      (D'*(A (U (b y,y))*b'+A₁ (U (b y,y))*v (b y)-A₁ (U (X,y))*v X-
        ∫ x in X..b y, A₂ (U (x,y))*uₓ x*v x)) y := by
  have hrow := row_source_moving_integral (F := fun q => A (U q)) hb hP hF hY hflux
  have htransfer := row_source_derivative_transfer (u := fun x => U (x,y)) hu hA hv hcurv hflux
  rw [htransfer] at hrow
  convert hD.comp y hrow using 1
  ring

open MeasureTheory Set in
/-- Exact rectangle flux for the localized determinant. The two product
    derivatives are integrated in their own coordinates by Fubini and FTC. -/
theorem longitudinal_rectangle_flux {F G dF dG J : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ∀ x y, HasDerivAt (fun t => F (x,t)) (dF (x,y)) y)
    (hG : ∀ x y, HasDerivAt (fun t => G (t,y)) (dG (x,y)) x)
    (hiF : ∀ x, IntervalIntegrable (fun y => dF (x,y)) volume c d)
    (hiG : ∀ y, IntervalIntegrable (fun x => dG (x,y)) volume a b)
    (hF₂ : Integrable dF ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hG₂ : Integrable dG ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hJ : ∀ z, J z = dF z-dG z) :
    (∫ z, J z ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) =
      (∫ x in a..b, F (x,d)-F (x,c)) - ∫ y in c..d, G (b,y)-G (a,y) := by
  rw [show J = fun z => dF z-dG z from funext hJ, integral_sub hF₂ hG₂,
    integral_prod dF hF₂,integral_prod_symm dG hG₂,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hcd]
  have hrow (x : ℝ) : (∫ y in Ioc c d, dF (x,y)) = F (x,d)-F (x,c) := by
    rw [← intervalIntegral.integral_of_le hcd]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF x y) (hiF x)
  have hcol (y : ℝ) : (∫ x in Ioc a b, dG (x,y)) = G (b,y)-G (a,y) := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x y) (hiG y)
  simp_rw [hrow,hcol]

/-- The cutoff terms for a weighted longitudinal increment determinant.
    The common transverse derivative r cancels before any estimates. -/
theorem longitudinal_weighted_determinant {χ φ e k : ℝ × ℝ → ℝ} {x y d r χx χy : ℝ}
    (hχx : HasDerivAt (fun s => χ (s,y)) χx x)
    (hχy : HasDerivAt (fun s => χ (x,s)) χy y)
    (hφx : HasDerivAt (fun s => φ (s,y)) d x)
    (hφy : HasDerivAt (fun s => φ (x,s)) (e (x,y)) y)
    (hkx : HasDerivAt (fun s => k (s,y)) r x)
    (hey : HasDerivAt (fun s => e (x,s)) r y) :
    deriv (fun s => χ (x,s)*φ (x,s)*e (x,s)) y -
      deriv (fun s => χ (s,y)*φ (s,y)*k (s,y)) x =
    χ (x,y)*((e (x,y))^2-d*k (x,y))+φ (x,y)*(χy*e (x,y)-χx*k (x,y)) := by
  rw [((hχy.mul hφy).mul hey).deriv,((hχx.mul hφx).mul hkx).deriv]
  ring

/-- The signed longitudinal two-point identity for any differentiable flux
    with primitive F, with r the separation of the two endpoints. -/
theorem longitudinal_signed_flux_derivative {u a F : ℝ → ℝ} {x r p' q' ap aq : ℝ}
    (hp : HasDerivAt u p' x) (hq : HasDerivAt u q' (x+r))
    (hap : HasDerivAt a ap (u x)) (haq : HasDerivAt a aq (u (x+r)))
    (hFp : HasDerivAt F (a (u x)) (u x)) (hFq : HasDerivAt F (a (u (x+r))) (u (x+r))) :
    (u (x+r)-u x)*deriv (fun z => a (u (z+r))-a (u z)) x =
      deriv (fun z => F (u (z+r))-F (u z)-(u (z+r)-u z)*a (u z)) x +
      deriv (fun h => (u (x+h)-u x)*(a (u (x+h))+a (u x))-2*(F (u (x+h))-F (u x))) r := by
  have hx := hq.comp x ((hasDerivAt_id x).add_const r)
  have hr := hq.comp r ((hasDerivAt_id r).const_add x)
  have ha₀ := hap.comp x hp
  have ha₁ := haq.comp x hx
  have hxB := ((hFq.comp x hx).sub (hFp.comp x hp)).sub ((hx.sub hp).mul ha₀)
  have hrS := ((hr.sub_const (u x)).mul ((haq.comp r hr).add_const (a (u x)))).sub
    (((hFq.comp r hr).sub_const (F (u x))).const_mul 2)
  have hinc := (ha₁.sub ha₀).deriv
  simp only [Function.comp_apply,id_eq,mul_one] at hinc hxB hrS
  rw [hinc,hxB.deriv,hrS.deriv]
  ring

open MeasureTheory in
/-- Transfer of longitudinal translations from u to v on a weighted
    rectangle. The input flux is given by the four rectangle faces. The
    free positive ε permits k bounded in L² with only d tending to zero. -/
theorem longitudinal_translation_transfer {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {χ d e k φ g : α → ℝ} {ε H B : ℝ} (hε : 0 < ε)
    (hχ : ∀ x, 0 ≤ χ x) (hφ : ∀ x, |φ x| ≤ H)
    (he : Integrable (fun x => χ x*(e x)^2) μ)
    (hd : Integrable (fun x => χ x*(d x)^2) μ) (hk : Integrable (fun x => χ x*(k x)^2) μ)
    (hc : Integrable (fun x => χ x*d x*k x) μ) (hφg : Integrable (fun x => φ x*g x) μ)
    (hg : Integrable (fun x => |g x|) μ)
    (hflux : (∫ x, χ x*((e x)^2-d x*k x)+φ x*g x ∂μ) ≤ B) :
    (∫ x, χ x*(e x)^2 ∂μ) ≤ B+(1/(2*ε))*(∫ x, χ x*(d x)^2 ∂μ)+
      (ε/2)*(∫ x, χ x*(k x)^2 ∂μ)+H*(∫ x, |g x| ∂μ) := by
  have hp (x : α) : χ x*d x*k x ≤ (1/(2*ε))*(χ x*(d x)^2)+(ε/2)*(χ x*(k x)^2) := by
    have hsym : d x*k x ≤ ((d x)^2+ε^2*(k x)^2)/(2*ε) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg (d x-ε*k x)])
    have h := mul_le_mul_of_nonneg_left hsym (hχ x)
    convert h using 1
    · ring
    · field_simp [hε.ne']
      ring
  have hcross := integral_mono hc ((hd.const_mul (1/(2*ε))).add (hk.const_mul (ε/2))) hp
  simp only [Pi.add_apply] at hcross
  rw [integral_add (hd.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul] at hcross
  have herr := integral_mono hφg.neg (hg.const_mul H) (fun x => by
    change -(φ x*g x) ≤ H*|g x|
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hφ x) (abs_nonneg _)))
  simp only [Pi.neg_apply] at herr
  rw [integral_neg,integral_const_mul] at herr
  simp_rw [mul_sub,← mul_assoc] at hflux
  have hdiff : Integrable (fun x => χ x*(e x)^2-χ x*d x*k x) μ := he.sub hc
  rw [integral_add hdiff hφg,integral_sub he hc] at hflux
  linarith

/-- Burgers specializes the signed two-point flux to a cubic increment. -/
theorem longitudinal_burgers_signed_cost (p q : ℝ) :
    (q-p)*(q^2/2+p^2/2)-2*(q^3/6-p^3/6)=(q-p)^3/6 := by ring

/-- The exact transverse product rule for the increment d and transverse
    increment e, using the common derivative d_y = e_X at the base point. -/
theorem transverse_contact_chain {m m₁ dX dY eX eY : ℝ → ℝ} {x y d e dx ey r m₂ : ℝ}
    (hx : HasDerivAt dX dx x) (hy : HasDerivAt dY r y)
    (hxe : HasDerivAt eX r x) (hye : HasDerivAt eY ey y)
    (hdx : dX x = d) (hdy : dY y = d) (hex : eX x = e) (hey : eY y = e)
    (hm : HasDerivAt m (m₁ d) d) (hm₁ : HasDerivAt m₁ m₂ d) :
    m d*ey = deriv (fun z => m (dY z)*eY z) y -
      deriv (fun z => m₁ (dX z)*(eX z)^2/2) x + m₂*dx*e^2/2 := by
  have h₁ := ((hdy ▸ hm).comp y hy).mul hye
  have h₂ := (((hdx ▸ hm₁).comp x hx).mul (hxe.pow 2)).div_const 2
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁.deriv,h₂.deriv,hdy,hdx,hex,hey]
  ring

/-- The smooth absolute value and its slope for positive regularization.
    The logarithmic expression differentiates the strictly positive square root. -/
theorem contact_smooth_abs_derivatives {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (s^2+ε^2)-ε) (x/Real.sqrt (x^2+ε^2)) x ∧
    HasDerivAt (fun s : ℝ => s/Real.sqrt (s^2+ε^2))
      (ε^2/(Real.sqrt (x^2+ε^2))^3) x := by
  have hp (s : ℝ) : 0 < s^2+ε^2 := by positivity
  have he (s : ℝ) : Real.exp (Real.log (s^2+ε^2)/2) = Real.sqrt (s^2+ε^2) := by
    have hs : (Real.exp (Real.log (s^2+ε^2)/2))^2 = s^2+ε^2 := by
      rw [sq,← Real.exp_add,show Real.log (s^2+ε^2)/2+Real.log (s^2+ε^2)/2 =
        Real.log (s^2+ε^2) by ring,Real.exp_log (hp s)]
    nlinarith only [hs,Real.sq_sqrt (hp s).le,Real.sqrt_nonneg (s^2+ε^2),
      Real.exp_pos (Real.log (s^2+ε^2)/2)]
  have hd := (((((hasDerivAt_id x).pow 2).add_const (ε^2)).log (hp x).ne').div_const 2).exp
  simp only [id_eq,he] at hd
  have hr := Real.sq_sqrt (hp x).le
  have hn := (Real.sqrt_pos.mpr (hp x)).ne'
  have hs : HasDerivAt (fun s : ℝ => Real.sqrt (s^2+ε^2)) (x/Real.sqrt (x^2+ε^2)) x := by
    convert hd using 1
    field_simp [(hp x).ne',hn]
    nlinarith only [congrArg (fun z : ℝ => x*z) hr]
  constructor
  · exact hs.sub_const ε
  · convert (hasDerivAt_id x).div hs hn using 1
    let s := Real.sqrt (x^2+ε^2)
    change ε^2/s^3 = (1*s-x*(x/s))/s^2
    have eq : ε^2 = s^2-x^2 := by dsimp [s]; linarith only [hr]
    rw [eq]
    field_simp [show s ≠ 0 from hn]
    ring

open MeasureTheory in
/-- Exact curvature mass on a symmetric contact band, prior to taking
    the regularization limit. -/
theorem contact_band_mass {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    (∫ s in (-a)..a, ε^2/(Real.sqrt (s^2+ε^2))^3) = 2*a/Real.sqrt (a^2+ε^2) := by
  have hc : Continuous (fun s : ℝ => ε^2/(Real.sqrt (s^2+ε^2))^3) := by
    apply Continuous.div continuous_const ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).pow 3)
    intro s
    exact pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (contact_smooth_abs_derivatives hε s).2) (hc.intervalIntegrable _ _),neg_sq]
  ring

open MeasureTheory in
/-- Only negative crossings enter the upper bound for the cubic increment.
    The signed balance is the input from the PDE, tested at a finite scale. -/
theorem negative_contact_translation {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w slope : α → ℝ} {A C h : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : Integrable (fun x => w x*slope x) μ)
    (hn : Integrable (fun x => w x*max 0 (-slope x)) μ)
    (hbalance : A/6 + (∫ x, w x*slope x ∂μ)/2 ≤ C*h) :
    A ≤ 6*C*h+3*(∫ x, w x*max 0 (-slope x) ∂μ) := by
  have hsign := integral_mono hs.neg hn (fun x => by
    change -(w x*slope x) ≤ w x*max 0 (-slope x)
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw x))
  simp only [Pi.neg_apply] at hsign
  rw [integral_neg] at hsign
  linarith

open MeasureTheory Set in
/-- The exact mass of a decreasing contact branch uses only its endpoints.
    No lower bound on the magnitude of the derivative is needed. -/
theorem decreasing_contact_branch {ε a b : ℝ} (hε : 0 < ε) (d dX : ℝ → ℝ)
    (hd : ∀ x ∈ uIcc a b, HasDerivAt d (dX x) x)
    (hdec : ∀ x ∈ uIcc a b, dX x ≤ 0)
    (hi : IntervalIntegrable (fun x => ε^2/(Real.sqrt ((d x)^2+ε^2))^3*dX x) volume a b) :
    (∫ x in a..b, ε^2/(Real.sqrt ((d x)^2+ε^2))^3*max 0 (-dX x)) =
      d a/Real.sqrt ((d a)^2+ε^2) - d b/Real.sqrt ((d b)^2+ε^2) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (contact_smooth_abs_derivatives hε (d x)).2.comp x (hd x hx)) hi
  simp only [Function.comp_apply] at he
  have hs (x : ℝ) (hx : x ∈ uIcc a b) :
      ε^2/(Real.sqrt ((d x)^2+ε^2))^3*max 0 (-dX x) =
      -(ε^2/(Real.sqrt ((d x)^2+ε^2))^3*dX x) := by
    rw [max_eq_right (neg_nonneg.mpr (hdec x hx)),mul_neg]
  rw [intervalIntegral.integral_congr hs,intervalIntegral.integral_neg,he]
  ring

#print axioms decreasing_contact_branch
#print axioms transverse_contact_chain
#print axioms contact_smooth_abs_derivatives
#print axioms contact_band_mass
#print axioms negative_contact_translation
#print axioms longitudinal_translation_transfer
#print axioms longitudinal_burgers_signed_cost
#print axioms longitudinal_rectangle_flux
#print axioms longitudinal_weighted_determinant
#print axioms longitudinal_signed_flux_derivative
#print axioms row_source_progress_derivative
#print axioms row_source_derivative_transfer
#print axioms row_source_moving_integral
#print axioms row_source_weighted_work
#print axioms far_tail_rectangle_exclusion
#print axioms far_tail_moment_bound
#print axioms far_tail_transition_flux
#print axioms far_tail_rectangle_peak
#print axioms three_tree_phase_variance
#print axioms three_tree_factorization
#print axioms three_tree_resonant_cancellation
#print axioms three_tree_viscous_inverse
#print axioms duhamel_opposite_frequencies
#print axioms duhamel_derivative_gain
#print axioms duhamel_phase_factorization
#print axioms duhamel_slope_gap
#print axioms duhamel_exponential_kernel
#print axioms duhamel_time_variation
#print axioms deep_tail_phase_derivatives
#print axioms deep_tail_nonstationary_cone
#print axioms deep_tail_quotient_derivative
#print axioms deep_tail_oscillatory_interval
#print axioms deep_tail_heat_variation
#print axioms transition_half_collar_gain
#print axioms source_kernel_row_square
#print axioms row_source_schur_energy
#print axioms seed_transition_edge_bound
#print axioms integrated_transition_edge
#print axioms smooth_transition_cap_derivatives
#print axioms extended_collar_affine_gain
#print axioms extended_collar_quadratic_gain
#print axioms moving_logistic_derivatives
#print axioms moving_logistic_window_floor
#print axioms flat_logistic_window_dissipation
#print axioms window_excursion_measure
#print axioms zero_mass_suffix_bound
#print axioms row_compression_upper_budget
#print axioms varying_row_bulk_correction
#print axioms common_phase_mixed_compatibility
#print axioms normalized_initial_row_potential
#print axioms varying_row_potential_derivative
#print axioms varying_row_transverse_divergence
#print axioms potential_amplitude_trace_jump
#print axioms varying_row_jump_iff
#print axioms two_interface_phase_rigidity
#print axioms comparison_transition_planar_union
#print axioms fixed_slope_strip_certificate
#print axioms comparison_union_coverage
#print axioms transition_overlap_distance
#print axioms comparison_interior_reach
#print axioms comparison_transition_gap
#print axioms comparison_graph_path_cost
#print axioms affine_graph_sharp_penalty
#print axioms comparison_gaussian_cost
#print axioms optimized_comparison_displacement
#print axioms first_contact_comparison_speed
#print axioms section_gradient_energy_pointwise
#print axioms section_neighborhood
#print axioms section_peak_energy
#print axioms section_pointwise_bound
#print axioms section_tail_speed_floor
#print axioms section_low_high_oscillation
#print axioms specified_tail_ignition_constants
#print axioms tail_row_progress_saturation
#print axioms tail_ignition_margin
#print axioms tail_active_coefficient
#print axioms tail_bad_set_mass
#print axioms tail_row_activity_lower
#print axioms tail_progress_exponential
#print axioms centered_gate_plateau_mass
#print axioms critical_rate_almost_everywhere
#print axioms closed_ignition_limit_off_zero
#print axioms weak_ignition_identification
#print axioms critical_rate_defect_mass
#print axioms critical_accumulation_rate
#print axioms translated_cone_constants
#print axioms protected_cone_energy_propagation
#print axioms equal_viscosity_energy_balance
#print axioms equal_viscosity_cut_square
#print axioms equal_viscosity_weighted_cone
#print axioms equal_viscosity_mixed_absorption
#print axioms protected_cone_exponential_margin
#print axioms weighted_ignition_band_mismatch
#print axioms net_increment_translation_bound
#print axioms row_increment_derivatives
#print axioms row_increment_contact
#print axioms downward_switch_source_increment
#print axioms upward_switch_source_jump
#print axioms transverse_curvature_increment
#print axioms row_positive_riccati_budget
#print axioms ignition_cusp_flux
#print axioms primitive_variation_pairing
#print axioms graph_relative_flux_decomposition
#print axioms corrected_profile_bulk_residual
#print axioms corrected_graph_reference_dissipation
#print axioms compressive_graph_relative_flux
#print axioms aligned_compressive_graph_dissipation
#print axioms tilted_compressive_flux_counterexample
#print axioms phase_path_stability
#print axioms shoulder_unordered_log_rate_bound
#print axioms two_phase_tube_separation
#print axioms shoulder_reversed_gap
#print axioms shoulder_log_rate_bound
#print axioms shoulder_comparison_with_impulse
#print axioms shoulder_first_contact
#print axioms common_endpoint_reaction_difference
#print axioms pinching_cut_derivatives
#print axioms transverse_gradient_cut
#print axioms flat_active_compression_lifespan
#print axioms tenth_weighted_circulation_budget
#print axioms sloping_cut_flux_square
#print axioms sloping_cut_flux_dissipation
#print axioms protected_row_reaction_energy
#print axioms sloping_cut_energy_rigidity
#print axioms flow_tube_production_bound
#print axioms flow_tube_tenth_obstruction
#print axioms fixed_row_width_balance
#print axioms flow_compression_density
#print axioms flow_tube_mass_budget
#print axioms corrected_flow_determinant
#print axioms corrected_flow_area_identities
#print axioms regular_ray_area_cost
#print axioms fixed_row_endpoint_derivative
#print axioms inverse_slope_budget_lifespan
#print axioms curvature_source_bootstrap
#print axioms curvature_kernel_derivatives
#print axioms transverse_momentum_rows
#print axioms transverse_jacobian_products
#print axioms paired_center_transverse_curvature
#print axioms remaining_budget_riccati_lifespan
#print axioms paired_seed_initial_approach
#print axioms paired_seed_global_amplitude
#print axioms seed_slope_amplitude
#print axioms paired_seed_velocity_derivative
#print axioms paired_seed_centers_compress
#print axioms paired_seed_gap
#print axioms regular_compression_weighted_budget
#print axioms characteristic_spacing_weighted_zero
#print axioms characteristic_spacing_equation
#print axioms compression_crosses_zero
#print axioms characteristic_spacing_velocity_drop
#print axioms characteristic_spacing_vanishes
#print axioms initial_seed_slice_increasing
#print axioms transverse_seed_signs
#print axioms seed_normalization_gt_half
#print axioms normalized_seed_curvature_lower
#print axioms seed_bump_hasDerivAt
#print axioms seed_slope_hasDerivAt
#print axioms seed_bump_second_derivative
#print axioms seed_curvature_sample
#print axioms seed_curvature_lower
#print axioms logarithmic_encounter_cost_tendsto_zero
#print axioms transverse_encounter_volume
#print axioms power_contact_encounter_volume
#print axioms finite_encounter_dual_cost
#print axioms adjoint_budget_tendsto_zero
#print axioms adjoint_budget_critical_not_summable
#print axioms budget_radius_power_hasSum
#print axioms adjoint_budget_subcritical
#print axioms adjoint_budget_bound_tendsto_zero
#print axioms moving_layer_drift_diffusion
#print axioms corrected_layer_transverse_source
#print axioms progress_rate_weak_cancellation
#print axioms forced_gradient_flux_identity
#print axioms progress_corrected_flux_identity
#print axioms balanced_curvature_pair_cost
#print axioms curved_layer_comoving_derivative
#print axioms overlapping_comoving_flux_upper
#print axioms compensated_potential_row_cap
#print axioms bounded_row_riccati_cap
#print axioms all_scales_of_dyadic_errors
#print axioms weighted_profile_overlap
#print axioms squared_increment_from_derivative
#print axioms longitudinal_entropy_increment
#print axioms tilted_increment_bound
#print axioms two_layer_increment_determinant
#print axioms cubic_transverse_balance
#print axioms transverse_source_absorption
#print axioms row_variation_from_increases
#print axioms fan_row_increase
#print axioms transverse_square_divergence
#print axioms cubic_cutoff_slope
#print axioms time_excess_at_scale
#print axioms coarse_inverse_length_sum
#print axioms first_crossing_exponential_budget
#print axioms temporal_excess_gap
#print axioms stationary_slope_contact
#print axioms transformed_progress_derivative
#print axioms progress_deficit_drift
#print axioms deficit_below_budget
#print axioms clipped_progress_deficit
#print axioms strip_mass_of_complement
#print axioms progress_constant_from_end_states
#print axioms translated_pair_cost
#print axioms progress_second_difference
#print axioms nested_mean_limit
#print axioms eighth_mass_coefficient
#print axioms strip_face_flux
#print axioms strip_source_interval
#print axioms comoving_mean_flux_evolution
#print axioms bounded_riccati_upper
#print axioms reaction_depletion_envelope
#print axioms superlevel_endpoint_flux
#print axioms overlapping_layer_drift
#print axioms superlevel_barrier_transform
#print axioms incoming_cross_flux_derivative
#print axioms moving_weight_entropy_flux
#print axioms curvature_divergence_cancellation
#print axioms curved_flux_absorption
#print axioms localized_shock_budget
#print axioms two_state_relative_boundary_flux
#print axioms parabola_sublevel_diameter
#print axioms exponential_error_on_common_time
#print axioms coupled_transverse_flux_error
#print axioms ignition_slope_contact
#print axioms ignition_band_width
#print axioms cumulative_intensity_integral
#print axioms doubled_viscosity_scale
#print axioms weighted_diagonal_test
#print axioms blended_planar_flux
#print axioms localized_perturbation_energy
#print axioms right_front_flux
#print axioms right_energy_stays_zero
#print axioms planar_front_entropy_defect
#print axioms primitive_residual_absorption
#print axioms downstream_source_integral
#print axioms bounded_column_derivative
#print axioms active_reaction_slope_upper
#print axioms coupled_primitive_energy
#print axioms coupled_mode_damping
#print axioms partition_curvature
#print axioms shared_path_moment
#print axioms tilted_shell_exponent
#print axioms interface_shear_curvature
#print axioms cone_source_integral
#print axioms moving_heat_flux
#print axioms frozen_layer_derivative
#print axioms frozen_second_layer_positive
#print axioms no_upper_bound_of_layer_limit
#print axioms burgers_accelerating_barrier
#print axioms ignition_at_infimum
#print axioms upper_iteration_maximal
#print axioms curved_ray_derivatives
#print axioms arrival_phase_speed
#print axioms curved_profile_residual
#print axioms curved_kernel_occupation
#print axioms drift_time_projection
#print axioms drift_potential_slope
#print axioms primitive_of_flux_derivative
#print axioms kernel_time_primitive
#print axioms angle_average_upper
#print axioms triangular_time_bound
#print axioms energy_with_dissipation_gronwall
#print axioms active_progress_square
#print axioms clipped_column_bound
#print axioms weighted_tail_domination
#print axioms weighted_flux_budget
#print axioms upstream_exponent_minimum
#print axioms weighted_strip_primitive
#print axioms strip_reconstruction_cauchy
#print axioms strip_reconstruction_cauchy_eventually
#print axioms reaction_inverse_estimate
#print axioms ignition_front_of_crossing
#print axioms psystem_entropy_jump
#print axioms psystem_compression_iff
#print axioms hugoniot_entropy_derivative
#print axioms transfer_scale_cluster
#print axioms relative_mechanical_pair
#print axioms pressure_remainder
#print axioms shock_boundary_flux_nonpos
#print axioms general_ray_order
#print axioms general_three_jumps
#print axioms fan_edge
#print axioms smooth_fan
#print axioms local_matching_general

#print axioms no_classical_triple
#print axioms unique_matched_state
#print axioms stationary_entropy_jump
#print axioms moving_entropy_jump
#print axioms jump_in_moving_frame

end
end TriplePoint
