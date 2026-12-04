import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation of two affine graphs with a common intercept and prescribed
vertical window radii. The statements concern one fixed cross section. -/

namespace TriplePointC.IncomingSeparation

/-- Signed displacement from the first center to the second. -/
theorem center_difference (a b₁ b₂ X : ℝ) :
    (a + b₂ * X) - (a + b₁ * X) = (b₂ - b₁) * X := by
  ring

/-- Signed distance from the first right endpoint to the second left endpoint. -/
theorem endpoint_gap (a b₁ b₂ X w₁ w₂ : ℝ) :
    (a + b₂ * X - w₂) - (a + b₁ * X + w₁) =
      (b₂ - b₁) * X - (w₁ + w₂) := by
  ring

/-- The endpoint gap bounds the directed displacement of every pair of points. -/
theorem gap_le_displacement {a b₁ b₂ X w₁ w₂ y₁ y₂ : ℝ}
    (h₁ : y₁ ∈ Set.Icc (a + b₁ * X - w₁) (a + b₁ * X + w₁))
    (h₂ : y₂ ∈ Set.Icc (a + b₂ * X - w₂) (a + b₂ * X + w₂)) :
    (b₂ - b₁) * X - (w₁ + w₂) ≤ y₂ - y₁ := by
  rw [← endpoint_gap a b₁ b₂ X w₁ w₂]
  exact sub_le_sub h₂.1 h₁.2

/-- For nonnegative radii and increasing slopes the threshold is sharp.
At equality the facing endpoints coincide. -/
theorem ordered_windows_iff {a b₁ b₂ X w₁ w₂ : ℝ}
    (hb : b₁ < b₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    (∀ y₁ ∈ Set.Icc (a + b₁ * X - w₁) (a + b₁ * X + w₁),
      ∀ y₂ ∈ Set.Icc (a + b₂ * X - w₂) (a + b₂ * X + w₂), y₁ < y₂) ↔
      (w₁ + w₂) / (b₂ - b₁) < X := by
  rw [div_lt_iff₀ (sub_pos.mpr hb), mul_comm X (b₂ - b₁)]
  constructor
  · intro h
    have h₁ := h (a + b₁ * X + w₁) ⟨by linarith, le_rfl⟩
      (a + b₂ * X - w₂) ⟨le_rfl, by linarith⟩
    have hpos := sub_pos.mpr h₁
    rw [endpoint_gap] at hpos
    exact sub_pos.mp hpos
  · intro h y₁ hy₁ y₂ hy₂
    exact sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr h) (gap_le_displacement hy₁ hy₂))

end TriplePointC.IncomingSeparation
