import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC.AnchorPacket

def phase (n ω y t : ℝ) : ℝ := n*y+ω*t
def potential (F : ℝ → ℝ) (n ω x y t : ℝ) : ℝ := F x*Real.sin (phase n ω y t)/n
def longitudinal (D n ω y t : ℝ) : ℝ := D*Real.sin (phase n ω y t)/n
def transverse (f n ω y t : ℝ) : ℝ := f*Real.cos (phase n ω y t)

private theorem phase_y (n ω y t : ℝ) :
    HasDerivAt (fun a => phase n ω a t) n y := by
  simpa [phase] using (((hasDerivAt_id y).const_mul n).add_const (ω*t))

theorem packet_gradient {F : ℝ → ℝ} {D x : ℝ} (hF : HasDerivAt F D x)
    {n : ℝ} (hn : n ≠ 0) (ω y t : ℝ) :
    HasDerivAt (fun a => potential F n ω a y t) (longitudinal D n ω y t) x ∧
    HasDerivAt (fun a => potential F n ω x a t) (transverse (F x) n ω y t) y := by
  constructor
  · exact (hF.mul_const _).div_const _
  · convert ((((phase_y n ω y t).sin).const_mul (F x)).div_const n) using 1
    dsimp [transverse]
    field_simp
    ring

/-- The two transverse terms in the physical quadratic entropy combine into
a nonpositive term wherever the envelope and its derivative are nonnegative. -/
theorem transverse_entropy {F : ℝ → ℝ} {D x : ℝ} (hF : HasDerivAt F D x)
    {n : ℝ} (hn : n ≠ 0) (ω y t : ℝ) :
    deriv (fun a => -(transverse (F a) n ω y t)^2/2) x +
      deriv (fun b => longitudinal D n ω b t * transverse (F x) n ω b t) y =
      -F x*D*(Real.sin (phase n ω y t))^2 := by
  have hx := (((hF.mul_const (Real.cos (phase n ω y t))).pow 2).neg.div_const 2).deriv
  have hy := (((((phase_y n ω y t).sin).const_mul D).div_const n).mul
    (((phase_y n ω y t).cos).const_mul (F x))).deriv
  unfold longitudinal transverse
  rw [hx,hy]
  field_simp
  ring

/-- At the two points half a unit apart, an arbitrary axial integration
constant cannot cancel the linear cost at both points. -/
theorem two_point_gauge_cost (C K x : ℝ) :
    |K|/2 ≤ |C-K*x| + |C-K*(x+1/2)| := by
  calc |K|/2 = |(C-K*x) - (C-K*(x+1/2))| := by
         rw [show (C-K*x)-(C-K*(x+1/2))=K/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
       _ ≤ _ := abs_sub _ _

/-- The lower bound on the plateau holds for every choice of gauge and
is attained by centering the affine primitive. -/
theorem plateau_gauge_cost (C K : ℝ) :
    |K|/4 ≤ ∫ x in (0:ℝ)..1, |C-K*x| := by
  let f := fun x : ℝ => |C-K*x|
  have hf : Continuous f := (continuous_const.sub (continuous_const.mul continuous_id)).abs
  have ht : Continuous (fun x : ℝ => f (x+1/2)) := hf.comp (continuous_id.add continuous_const)
  have hm := intervalIntegral.integral_mono (μ := MeasureTheory.volume)
    (by norm_num : (0:ℝ) ≤ 1/2) (continuous_const.intervalIntegrable _ _)
    ((hf.add ht).intervalIntegrable _ _) (fun x => two_point_gauge_cost C K x)
  change (∫ _ in (0:ℝ)..1/2, |K|/2) ≤ ∫ x in (0:ℝ)..1/2, f x + f (x+1/2) at hm
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) (ht.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right] at hm
  norm_num only [zero_add, sub_zero, smul_eq_mul,
    show (1/2:ℝ)+1/2=1 by norm_num] at hm
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)] at hm
  change |K|/4 ≤ ∫ x in (0:ℝ)..1, f x
  linarith only [hm]

end TriplePointC.AnchorPacket
end
