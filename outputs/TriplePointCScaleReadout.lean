import TriplePointC
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.ScaleReadout
open Filter MeasureTheory Set

/-- Subtract the lower incoming window's longitudinal integral from the upper one. -/
def readout (upper lower : Set Point) (F : Point → Vel) : ℝ :=
  (∫ z in upper, (F z).1) - ∫ z in lower, (F z).1

theorem window_tendsto {F : ℕ → Point → Vel} {G : Point → Vel}
    (hc : VelocityConvergesLocally F G) {K : Set Point} (hk : IsCompact K) :
    Tendsto (fun n => ∫ z in K, (F n z).1) atTop (nhds (∫ z in K, (G z).1)) := by
  obtain ⟨hg,hi,hl⟩ := hc K hk
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ hl
  filter_upwards [hi] with n hn
  rw [Real.dist_eq, ← integral_sub hn.fst hg.fst]
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono_ae (hn.fst.sub hg.fst).abs (hn.sub hg).norm
  exact Eventually.of_forall fun z => (le_max_left ‖(F n z).1-(G z).1‖ ‖(F n z).2-(G z).2‖)

theorem readout_tendsto {F : ℕ → Point → Vel} {G : Point → Vel}
    (hc : VelocityConvergesLocally F G) {upper lower : Set Point}
    (hu : IsCompact upper) (hl : IsCompact lower) :
    Tendsto (fun n => readout upper lower (F n)) atTop (nhds (readout upper lower G)) :=
  (window_tendsto hc hu).sub (window_tendsto hc hl)

/-- Area under the clipped affine graph on the unit square. -/
theorem clipped_area (k : ℝ) (hk : 0 < k) :
    (∫ s in (0:ℝ)..1, max (1-k*s) 0) =
      if k ≤ 1 then 1-k/2 else 1/(2*k) := by
  have prim (a : ℝ) : (∫ s in (0:ℝ)..a, 1-k*s) = a-k*a^2/2 := by
    have hd (s : ℝ) : HasDerivAt (fun t : ℝ => t-k*t^2/2) (1-k*s) s := by
      convert (hasDerivAt_id s).sub ((((hasDerivAt_id s).pow 2).const_mul k).div_const 2) using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((by fun_prop : Continuous (fun s : ℝ => 1-k*s)).intervalIntegrable _ _)]
    ring
  have part (a : ℝ) (ha : 0 ≤ a) (hka : k*a ≤ 1) :
      (∫ s in (0:ℝ)..a, max (1-k*s) 0) = a-k*a^2/2 := by
    rw [← prim]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ha] at hs
    exact max_eq_left (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hs.2 hk.le).trans hka))
  split_ifs with h
  · simpa using part 1 zero_le_one (by simpa using h)
  · have ha : 0 < 1/k := one_div_pos.mpr hk
    have hb : 1/k ≤ 1 := (div_le_one hk).mpr (le_of_not_ge h)
    have cont : Continuous (fun s : ℝ => max (1-k*s) 0) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable (0:ℝ) (1/k)) (cont.intervalIntegrable (1/k) 1),
      part (1/k) ha.le (by field_simp)]
    have zero : (∫ s in (1/k)..1, max (1-k*s) 0) = 0 := by
      calc
        _ = ∫ _s in (1/k)..1, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hb] at hs
          exact max_eq_right (by have := (div_le_iff₀ hk).mp hs.1; linarith)
        _ = 0 := by simp
    rw [zero,add_zero]
    field_simp
    ring

/-- Four measured angular moments recover both incoming rays through their
    monic quadratic. Its determinant is strictly positive for two visible jumps. -/
theorem two_ray_moments (x y a b : ℝ) (hxy : x < y) (ha : 0 < a) (hb : 0 < b) :
    let m₀ := a+b
    let m₁ := a*x+b*y
    let m₂ := a*x^2+b*y^2
    let m₃ := a*x^3+b*y^3
    let D := m₀*m₂-m₁^2
    0 < D ∧ (m₀*m₃-m₁*m₂)/D = x+y ∧ (m₁*m₃-m₂^2)/D = x*y := by
  dsimp
  have ident : (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 = a*b*(y-x)^2 := by ring
  have pos := mul_pos (mul_pos ha hb) (sq_pos_of_pos (sub_pos.mpr hxy))
  rw [ident]
  exact ⟨pos, (div_eq_iff pos.ne').mpr (by ring), (div_eq_iff pos.ne').mpr (by ring)⟩

/-- The two endpoint determinants recover the distance of the angular nodes
    from 0 and 1. They require no orientation choice for signed data. -/
theorem endpoint_determinants (x y a b : ℝ) :
    let m₀ := a+b
    let m₁ := a*x+b*y
    let m₂ := a*x^2+b*y^2
    let m₃ := a*x^3+b*y^3
    let D := a*b*(y-x)^2
    m₁*m₃-m₂^2 = x*y*D ∧
      (m₀-m₁)*(m₂-m₃)-(m₁-m₂)^2 = (1-x)*(1-y)*D := by
  constructor <;> dsimp <;> ring

end TriplePointC.ScaleReadout
