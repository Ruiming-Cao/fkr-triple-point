import TriplePointCModel

/-! Polynomial identities for the frozen 23 layer. The convention for
the normal mode is exp(z s), with D = z - ∂ξ/ℓ. -/

namespace TriplePointC.LogisticScattering

/-- Constant-state cubic acting on the first three D derivatives of a primitive. -/
def cubic {𝕜 : Type*} [CommRing 𝕜] (p ℓ z H H₁ H₂ H₃ : 𝕜) : 𝕜 :=
  H₃ + p*H₂ + 2*ℓ^2*z*H₁ - ℓ^2*z^2*H

/-- Clearing the logistic denominator gives the two constant-state cubics,
with the second cubic multiplied on the left by r. -/
theorem logistic_split {𝕜 : Type*} [CommRing 𝕜] (p r b ℓ z H H₁ H₂ H₃ : 𝕜)
    (hp : (1+r)*p=b*(r-1)) :
    (1+r)*cubic p ℓ z H H₁ H₂ H₃ =
      cubic (-b) ℓ z H H₁ H₂ H₃ + r*cubic b ℓ z H H₁ H₂ H₃ := by
  unfold cubic
  linear_combination H₂*hp

/-- On a D-eigenfunction with eigenvalue T, the cubic recovers the
dispersion relation T²(q+T) = ℓ²(z-T)² with q=p+ℓ². -/
theorem indicial_identity {𝕜 : Type*} [CommRing 𝕜] (p ℓ z T : 𝕜) :
    cubic p ℓ z 1 T (T^2) (T^3) = T^2*(p+ℓ^2+T)-ℓ^2*(z-T)^2 := by
  unfold cubic
  ring

/-- On the coefficients of r^γ times a formal series, this is the action
of θ - α, with θ = r∂r, after removing the common r^γ. -/
def euler {𝕜 : Type*} [Field 𝕜] (γ α : 𝕜) (c : ℕ → 𝕜) (n : ℕ) : 𝕜 :=
  (γ+n-α)*c n

/-- Multiplication by r shifts coefficients up by one place. -/
def shift {𝕜 : Type*} [Zero 𝕜] (c : ℕ → 𝕜) : ℕ → 𝕜
  | 0 => 0
  | n+1 => c n

/-- Equality of formal coefficient sequences is equivalent to the indicial
equation and every subsequent Frobenius step. No division or assumption of
nonresonance is used. The left multiplication by r shifts only the B factors. -/
theorem frobenius_iff {𝕜 : Type*} [Field 𝕜] (γ a b d A B D : 𝕜) (c : ℕ → 𝕜) :
    euler γ a (euler γ b (euler γ d c)) + shift (euler γ A (euler γ B (euler γ D c))) = 0 ↔
    (γ-a)*(γ-b)*(γ-d)*c 0=0 ∧ ∀ n : ℕ,
      (γ+(n+1:ℕ)-a)*(γ+(n+1:ℕ)-b)*(γ+(n+1:ℕ)-d)*c (n+1) =
      -((γ+n-A)*(γ+n-B)*(γ+n-D)*c n) := by
  constructor
  · intro h
    constructor
    · have h₀ := congrFun h 0
      simpa [euler, shift, mul_assoc] using h₀
    · intro n
      have hn := congrFun h (n+1)
      apply eq_neg_of_add_eq_zero_left
      simpa [euler, shift, mul_assoc] using hn
  · rintro ⟨h₀, h⟩
    funext n
    cases n with
    | zero => simpa [euler, shift, mul_assoc] using h₀
    | succ n =>
      have hn := h n
      simpa [euler, shift, mul_assoc] using (eq_neg_iff_add_eq_zero.mp hn)

end TriplePointC.LogisticScattering
