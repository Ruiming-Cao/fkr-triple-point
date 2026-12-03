import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Arithmetic of the two planar comparison regions for the plateau datum. -/
namespace TriplePointC.ComparisonStrip

noncomputable section

/-- Moving weight boundary, with d the transverse distance to a possible
    mismatch of the two unsmoothed initial velocities. -/
def front (d t : ℝ) : ℝ := -(21/20) - d + 17*t/4

theorem coefficient_budget (h : ℝ) (hs : |h| ≤ 1) :
    3 + h^2 + 1/4 ≤ (17/4 : ℝ) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1+h by linarith)]

theorem threshold_comparison {d t : ℝ} (hd : 0 ≤ d) (ht : t ≤ 1/14) :
    front d t < -1 + 4*t := by unfold front; linarith

theorem initial_gap {x : ℝ} (hx : x ≤ -1497/1000) :
    (447/1000 : ℝ) ≤ front 0 0 - x := by unfold front; linarith

theorem net_exponent {t : ℝ} (ht : t ≤ 1/14) :
    (59/28000 : ℝ) ≤ (1/4)*(447/1000) - (1/4)^2 - (66/100)*t := by
  linarith

theorem slab_inside {d t x : ℝ} (hd : 4/5 ≤ d) (ht : t ≤ 1/14)
    (hx : -38/25 ≤ x) : front d t < x := by unfold front; linarith

theorem transverse_alternatives {y : ℝ} :
    4/5 ≤ max 0 (4 - |y-10|) ∨ 4/5 ≤ max 0 (|y-10| - 6) ∨
      (16/5 < y ∧ y < 34/5) ∨ (66/5 < y ∧ y < 84/5) := by
  by_cases h : 0 ≤ y-10
  · rw [abs_of_nonneg h]
    by_cases h₁ : 4/5 ≤ 4-(y-10)
    · exact Or.inl (h₁.trans (le_max_right _ _))
    by_cases h₂ : 4/5 ≤ (y-10)-6
    · exact Or.inr (Or.inl (h₂.trans (le_max_right _ _)))
    exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  · rw [abs_of_neg (lt_of_not_ge h)]
    by_cases h₁ : 4/5 ≤ 4- -(y-10)
    · exact Or.inl (h₁.trans (le_max_right _ _))
    by_cases h₂ : 4/5 ≤ -(y-10)-6
    · exact Or.inr (Or.inl (h₂.trans (le_max_right _ _)))
    exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))

/-- For candidates with |u| ≤ 5 the relative entropy flux uses (2u+U)/3
    instead of the truncated flux bound 3. -/
theorem bounded_family_budget {u U h : ℝ} (hu : u ≤ 5) (hU : U ≤ 21/10)
    (hs : |h| ≤ 1) : (2*u+U)/3 + h^2 + 1/4 < 16/3 := by
  have hb := coefficient_budget h hs
  linarith

theorem bounded_family_slab {d t x : ℝ} (hd : 7/8 ≤ d) (ht : t ≤ 1/14)
    (hx : -38/25 ≤ x) : -(21/20) - d + 16*t/3 < x := by linarith

end
end TriplePointC.ComparisonStrip
