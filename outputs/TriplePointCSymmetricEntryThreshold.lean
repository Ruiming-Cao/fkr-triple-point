import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace TriplePointC.SymmetricEntry

/-- The two attenuation exponents agree at the balanced transverse point.
    The identity uses the symmetric jump relation at the encounter. -/
theorem balanced_exponents (k l d x : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hd : d = (k - l) * (k + l)) :
    let y := 2 * x / (k + l)
    let e := x * d ^ 2 / (2 * (k + l) ^ 2)
    d * (k * y - x) / 2 = e ∧ d * (x - l * y) / 2 = e := by
  dsimp only
  rw [hd]
  have hs : k + l ≠ 0 := ne_of_gt (add_pos hk hl)
  constructor <;> field_simp [hs] <;> ring

/-- The target section makes the common attenuation exponent exactly L. -/
theorem target_exponent (k l d L : ℝ) (hk : 0 < k) (hl : 0 < l) (hd : 0 < d) :
    (2 * (k + l) ^ 2 * L / d ^ 2) * d ^ 2 / (2 * (k + l) ^ 2) = L := by
  have hs : k + l ≠ 0 := ne_of_gt (add_pos hk hl)
  field_simp [hs, ne_of_gt hd]

end TriplePointC.SymmetricEntry
