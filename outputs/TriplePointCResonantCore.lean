import TriplePointCModel

namespace TriplePointC.ResonantCore

/-- Pair coefficient, with the temporal increments kept in the longitudinal flux. -/
def pair (du dh dm : ℝ) : ℝ := du * dh + dm ^ 2

/-- If the longitudinal jumps are equal, the two adjacent coefficients still
    distinguish departure of the middle transverse velocity from the mean. -/
theorem resonant_sum (a h₁ h₂ m₁ m₂ m₃ : ℝ) :
    pair a h₁ (m₂-m₁) + pair a h₂ (m₃-m₂) =
    pair (2*a) (h₁+h₂) (m₃-m₁)/2 + 2*(m₂-(m₁+m₃)/2)^2 := by
  unfold pair
  ring

/-- Their difference contains the nonlinear flux curvature and the transport
    of the middle additive potential.  tᵢ are the three time derivatives. -/
theorem resonant_difference (u a c t₁ t₂ t₃ m₁ m₂ m₃ : ℝ) :
    let h := fun z : ℝ => z^2/2-c*z
    pair a (h u-h (u-a)+t₂-t₁) (m₂-m₁) -
      pair a (h (u+a)-h u+t₃-t₂) (m₃-m₂) =
    -a^3 + 2*a*(t₂-(t₁+t₃)/2) + 2*(m₃-m₁)*(m₂-(m₁+m₃)/2) := by
  dsimp [pair]
  ring

/-- A common oscillator parameter is zero if transport changes both amplitudes
    by the same strictly contractive positive factor. -/
theorem transported_energy_zero (K g gy r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1)
    (h₀ : 4*gy^2+K*g^2/4=K)
    (h₁ : 4*(r*gy)^2+K*(r*g)^2/4=K) : K=0 := by
  have hid : (1-r^2)*K=0 := by linear_combination r^2*h₀-h₁
  exact (mul_eq_zero.mp hid).resolve_left (ne_of_gt (by nlinarith [mul_pos hr₀ (sub_pos.mpr hr₁)]))

end TriplePointC.ResonantCore
