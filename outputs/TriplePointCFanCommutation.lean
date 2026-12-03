import TriplePointCEntropyFlux

noncomputable section
namespace TriplePointC
open Profile MeasureTheory Filter
open scoped BigOperators

/-- Determinant of the stationary constraint and momentum flux differences. -/
def stationaryJumpDet (c : Plane) (L R : State) : ℝ :=
  ((constraintFlux L).1-(constraintFlux R).1)*((momentumFlux c L).2-(momentumFlux c R).2)-
  ((constraintFlux L).2-(constraintFlux R).2)*((momentumFlux c L).1-(momentumFlux c R).1)

/-- Completing the square in moving-frame coordinates. -/
theorem stationary_jump_square (c : Plane) (L R : State) :
    stationaryJumpDet c L R =
      ((L.2-c.2/2*L.1)-(R.2-c.2/2*R.1))^2 -
      (sonicValue c-(L.1+R.1)/2)*(L.1-R.1)^2 := by
  dsimp [stationaryJumpDet,constraintFlux,momentumFlux,sonicValue]
  ring

/-- Exact two-point formula on the actual fan state, valid even before restricting
    the signs of the angular parameters. -/
theorem fan_jump_factor (c : Plane) {e : ℝ} (he : e=1 ∨ e= -1) (d r s : ℝ) :
    stationaryJumpDet c (fanState c e d r) (fanState c e d s) =
      -(r-s)^4*(r^2+4*r*s+s^2)/18 := by
  rw [stationary_jump_square]
  rcases he with he|he <;> subst e <;> dsimp [fanState,sonicValue] <;> ring

/-- Coercivity on one branch includes its sonic endpoint and has no positive
    lower bound on either parameter as a hypothesis. -/
theorem fan_jump_sixth_bound (c : Plane) {e : ℝ} (he : e=1 ∨ e= -1) (d r s : ℝ)
    (hrs : 0 ≤ r*s) : (r-s)^6 ≤ -18*stationaryJumpDet c (fanState c e d r) (fanState c e d s) := by
  rw [fan_jump_factor c he]
  nlinarith only [mul_nonneg (show 0 ≤ (r-s)^4 by positivity) hrs]

theorem fan_jump_strict (c : Plane) {e : ℝ} (he : e=1 ∨ e= -1) (d r s : ℝ)
    (hrs : 0 ≤ r*s) (hne : r ≠ s) :
    stationaryJumpDet c (fanState c e d r) (fanState c e d s) < 0 := by
  have hp : 0 < (r-s)^6 := lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 6 (sub_ne_zero.mpr hne)))
  linarith only [hp,fan_jump_sixth_bound c he d r s hrs]

/-- A signed determinant error gives a quantitative upper bound on the pairwise sixth
    moment of any finite nonnegative empirical law supported on the same fan branch. -/
theorem fan_weighted_commutation_budget {ι : Type*} (a : Finset ι) (p r : ι → ℝ)
    (c : Plane) {e : ℝ} (he : e=1 ∨ e= -1) (d : ℝ)
    (hp : ∀ i ∈ a, 0 ≤ p i) (hr : ∀ i ∈ a, 0 ≤ r i) :
    (∑ i ∈ a, ∑ j ∈ a, p i*p j*(r i-r j)^6) ≤
    -18*(∑ i ∈ a, ∑ j ∈ a, p i*p j*stationaryJumpDet c (fanState c e d (r i)) (fanState c e d (r j))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h := mul_le_mul_of_nonneg_left (fan_jump_sixth_bound c he d (r i) (r j)
    (mul_nonneg (hr i hi) (hr j hj))) (mul_nonneg (hp i hi) (hp j hj))
  linarith only [h,mul_left_comm (p i*p j) (-18) (stationaryJumpDet c (fanState c e d (r i)) (fanState c e d (r j)))]

/-- A nonnegative average determinant forces all positive-weight fan states to coincide. -/
theorem fan_weighted_commutation_rigidity {ι : Type*} (a : Finset ι) (p r : ι → ℝ)
    (c : Plane) {e : ℝ} (he : e=1 ∨ e= -1) (d : ℝ)
    (hp : ∀ i ∈ a, 0 ≤ p i) (hr : ∀ i ∈ a, 0 ≤ r i)
    (hs : 0 ≤ ∑ i ∈ a, ∑ j ∈ a, p i*p j*
        stationaryJumpDet c (fanState c e d (r i)) (fanState c e d (r j))) :
    ∀ i ∈ a, ∀ j ∈ a, 0<p i → 0<p j →
      r i=r j ∧ fanState c e d (r i)=fanState c e d (r j) := by
  have hn (i : ι) (hi : i ∈ a) (j : ι) (hj : j ∈ a) :
      0 ≤ p i*p j*(r i-r j)^6 := mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (by positivity)
  have hzero := le_antisymm ((fan_weighted_commutation_budget a p r c he d hp hr).trans
       (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs))
      (Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (hn i hi)))
  intro i hi j hj pi pj
  have row := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => Finset.sum_nonneg (hn x hx))).mp hzero i hi
  have pair := (Finset.sum_eq_zero_iff_of_nonneg (hn i hi)).mp row j hj
  have eq : r i=r j := by
    by_contra h
    exact (mul_ne_zero (mul_pos pi pj).ne' (pow_ne_zero 6 (sub_ne_zero.mpr h))) pair
  exact ⟨eq,congrArg (fanState c e d) eq⟩

/-- Relative entropy for q=r² measured at Q=s². -/
def fanRelativeEnergy (r s : ℝ) : ℝ := 2/3*(r^3-s^3)-s*(r^2-s^2)

/-- Corresponding relative entropy flux. -/
def fanRelativeFlux (r s : ℝ) : ℝ := (r^4-s^4)/2-2/3*s*(r^3-s^3)

theorem fan_relative_factors (r s : ℝ) :
    fanRelativeEnergy r s = (r-s)^2*(2*r+s)/3 ∧
    fanRelativeFlux r s = (r-s)^2*(3*r^2+2*r*s+s^2)/6 ∧
    fanRelativeFlux r s-s*fanRelativeEnergy r s = (r-s)^3*(3*r+s)/6 ∧
    r*fanRelativeEnergy r s-fanRelativeFlux r s = (r-s)^3*(r+s)/6 := by
  dsimp [fanRelativeEnergy,fanRelativeFlux]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- The relative flux speed lies between the two characteristic speeds,
    expressed without dividing by an energy that may vanish. -/
theorem fan_relative_flux_bounds {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    min r s * fanRelativeEnergy r s ≤ fanRelativeFlux r s ∧
    fanRelativeFlux r s ≤ max r s * fanRelativeEnergy r s := by
  obtain ⟨_,_,h₁,h₂⟩ := fan_relative_factors r s
  rcases le_total r s with h|h
  · rw [min_eq_left h,max_eq_right h]
    have hcube : (r-s)^3 ≤ 0 := by
      have hc : r-s ≤ 0 := sub_nonpos.mpr h
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (r-s))]
    constructor <;> linarith only [h₁,h₂,
      mul_nonpos_of_nonpos_of_nonneg hcube (show 0 ≤ 3*r+s by positivity),
      mul_nonpos_of_nonpos_of_nonneg hcube (add_nonneg hr hs)]
  · rw [min_eq_right h,max_eq_left h]
    have hc : 0 ≤ r-s := sub_nonneg.mpr h
    constructor <;> linarith only [h₁,h₂,
      mul_nonneg (pow_nonneg hc 3) (show 0 ≤ 3*r+s by positivity),
      mul_nonneg (pow_nonneg hc 3) (add_nonneg hr hs)]

/-- Cubic coercivity persists when one or both states approach the sonic edge. -/
theorem fan_relative_cubic_bound {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r-s|^3/3 ≤ fanRelativeEnergy r s := by
  rw [(fan_relative_factors r s).1]
  have hb : |r-s| ≤ 2*r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (r-s))
  rw [show |r-s|^3 = |r-s|^2*|r-s| by ring,sq_abs]
  linarith only [hh]

theorem fan_relative_energy_zero_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    fanRelativeEnergy r s=0 ↔ r=s := by
  constructor
  · intro hz
    by_contra h
    have hp : 0 < |r-s|^3/3 := div_pos (pow_pos (abs_pos.mpr (sub_ne_zero.mpr h)) _) (by norm_num)
    linarith only [hp,fan_relative_cubic_bound hr hs,hz]
  · rintro rfl
    simp [fanRelativeEnergy]

/-- Relative flux along T for the two independent reduced state components. -/
def wedgeRelativeT (q w Q W : ℝ) : ℝ :=
  q^3/3-Q^3/3-Q*(q^2/2-Q^2/2)+(w-W)^2/2

def wedgeRelativeY (q w Q W : ℝ) : ℝ :=
  q*w-Q*W-Q*(w-W)-W*(q-Q)

theorem wedge_relative_flux_factors (q w Q W : ℝ) :
    wedgeRelativeT q w Q W = (q-Q)^2*(2*q+Q)/6+(w-W)^2/2 ∧
    wedgeRelativeY q w Q W = (q-Q)*(w-W) := by
  constructor <;> dsimp [wedgeRelativeT,wedgeRelativeY] <;> ring

/-- Only the reference state needs a strictly positive longitudinal lower bound. -/
theorem wedge_relative_coercivity {m q Q : ℝ} (hm : 0<m) (hq : 0≤q) (hQ : m≤Q) (w W : ℝ) :
    m*(q-Q)^2/6+(w-W)^2/2 ≤ wedgeRelativeT q w Q W ∧
    (q-Q)^2/2 ≤ 3*wedgeRelativeT q w Q W/m := by
  have hb : m*(q-Q)^2/6+(w-W)^2/2 ≤ wedgeRelativeT q w Q W := by
    rw [(wedge_relative_flux_factors q w Q W).1]
    nlinarith only [mul_nonneg (sq_nonneg (q-Q)) (show 0≤2*q+Q-m by linarith)]
  refine ⟨hb,(le_div_iff₀ hm).mpr ?_⟩
  nlinarith only [hb,sq_nonneg (w-W)]

/-- The normalized lateral relative flux is controlled by the same positive T-flux. -/
theorem wedge_relative_lateral_bound {m q Q : ℝ} (hm : 0<m) (hq : 0≤q) (hQ : m≤Q) (w W : ℝ) :
    m*(wedgeRelativeY q w Q W)^2 ≤ 3*(wedgeRelativeT q w Q W)^2 := by
  let L := m*(q-Q)^2/6+(w-W)^2/2
  have hL : 0≤L := by dsimp [L]; positivity
  have hB : L≤wedgeRelativeT q w Q W := (wedge_relative_coercivity hm hq hQ w W).1
  have hs := pow_le_pow_left₀ hL hB 2
  rw [(wedge_relative_flux_factors q w Q W).2]
  dsimp [L] at hs
  nlinarith only [hs,sq_nonneg (m*(q-Q)^2-3*(w-W)^2)]

/-- At a sonic reference state the T-flux still controls a cubic longitudinal
    deviation and a quadratic lateral deviation simultaneously. -/
theorem wedge_relative_sonic_coercivity {q Q : ℝ} (hq : 0≤q) (hQ : 0≤Q) (w W : ℝ) :
    |q-Q|^3/6+(w-W)^2/2 ≤ wedgeRelativeT q w Q W := by
  rw [(wedge_relative_flux_factors q w Q W).1]
  have h := mul_le_mul_of_nonneg_left
    (show |q-Q| ≤ 2*q+Q from abs_le.mpr ⟨by linarith,by linarith⟩) (sq_nonneg (q-Q))
  rw [show |q-Q|^3 = |q-Q|^2*|q-Q| by ring,sq_abs]
  linarith only [h]

end TriplePointC

