import TriplePointCProfile
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

noncomputable section
open MeasureTheory
namespace TriplePointC.Profile

/-- The actual piecewise profile, including its chosen representatives on rays, is Borel. -/
theorem Configuration.measurable_value {c : Plane} (a : Configuration c) :
    Measurable a.value := by
  unfold Configuration.value
  dsimp only
  repeat' first
    | apply Measurable.ite
    | exact measurable_const
    | exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    | exact (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
    | exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
    | unfold fanState; fun_prop

/-- The fan parameter stays in the compact interval between the two fan edges. -/
theorem Configuration.value_bounded {c : Plane} (a : Configuration c) :
    ∃ M : ℝ, ∀ z, ‖a.value z‖ ≤ M := by
  have hf : Continuous (fanState c a.e a.offset) := by unfold fanState; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a.a3) (b := a.a4)).exists_bound_of_continuousOn
    hf.continuousOn
  let M := max B (max ‖a.q1‖ (max ‖a.q2‖ (max ‖a.q3‖ ‖a.q4‖)))
  have hB' : B ≤ M := le_max_left _ _
  have h1 : ‖a.q1‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : ‖a.q2‖ ≤ M :=
    le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : ‖a.q3‖ ≤ M :=
    le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h4 : ‖a.q4‖ ≤ M :=
    le_trans (le_max_right _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨M,?_⟩
  intro z
  unfold Configuration.value
  dsimp only
  generalize -z.1-c.2/2*z.2 = t
  generalize a.e*z.2 = Y
  split_ifs with ht h12 h23 hzero hY h14 h4edge h3edge <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | skip
  have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hzero)
  have ha4 : 0 < a.a4 := a.fanEdge.trans_lt a.fanOpening
  have hYpos : 0 < Y := by
    by_contra! hn
    linarith only [htpos,h4edge,mul_nonpos_of_nonneg_of_nonpos ha4.le hn]
  exact (hB _ ⟨((lt_div_iff₀ hYpos).mpr h3edge).le,
    ((div_lt_iff₀ hYpos).mpr (lt_of_not_ge h4edge)).le⟩).trans hB'

/-- Angular homogeneity holds pointwise, even at the origin and on the boundary rays. -/
theorem Configuration.value_scale {c : Plane} (a : Configuration c) {r : ℝ}
    (hr : 0 < r) (z : Plane) : a.value (r*z.1,r*z.2) = a.value z := by
  unfold Configuration.value
  dsimp only
  rw [show -(r*z.1)-c.2/2*(r*z.2) = r*(-z.1-c.2/2*z.2) by ring,
    show a.e*(r*z.2)=r*(a.e*z.2) by ring]
  generalize -z.1-c.2/2*z.2 = t
  generalize a.e*z.2 = Y
  simp only [show a.b12*(r*t)=r*(a.b12*t) by ring,
    show a.b23*(r*t)=r*(a.b23*t) by ring,
    show a.b14*(r*t)=r*(a.b14*t) by ring,
    show a.a4*(r*Y)=r*(a.a4*Y) by ring,
    show a.a3*(r*Y)=r*(a.a3*Y) by ring,
    mul_lt_mul_left hr,mul_le_mul_left hr,mul_eq_zero,hr.ne',false_or,
    mul_div_mul_left _ _ hr.ne',
    show ∀ v : ℝ, r*v<0 ↔ v<0 from fun v => by
      simpa only [mul_zero] using (mul_lt_mul_left hr : r*v<r*0 ↔ v<0)]

/-- For the stationary lift of a configuration the remaining analytic obligation
    is precisely the weak formulation in the physical coordinates. -/
theorem Configuration.allowed_of_weakEntropy {c : Plane} (a : Configuration c)
    {G : SpaceTime → State} (hG : ∀ᵐ p ∂spaceTimeMeasure, G p=a.value p.1)
    (hw : WeakEntropy c a.value) : Allowed c G := by
  obtain ⟨M,hM⟩ := a.value_bounded
  exact ⟨a,a.value,a.measurable_value.aemeasurable,
    fun _ _ => ⟨M,Filter.Eventually.of_forall (fun z _ => hM z)⟩,
    fun _ hr => Filter.Eventually.of_forall (a.value_scale hr),
    Filter.Eventually.of_forall (fun _ => rfl),hG,hw⟩

/-- Compact-set integrability of the stationary limit, in the measure used by
    the space-time convergence predicate of conjecture C. -/
theorem Configuration.integrableOn_stationary {c : Plane} (a : Configuration c)
    {K : Set SpaceTime} (hK : IsCompact K) :
    IntegrableOn (fun p : SpaceTime => a.value p.1) K volume := by
  obtain ⟨M,hM⟩ := a.value_bounded
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne
    (a.measurable_value.comp measurable_fst).aestronglyMeasurable
    (M := M) (Filter.Eventually.of_forall (fun p => hM p.1))

end TriplePointC.Profile
