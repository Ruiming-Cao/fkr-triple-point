import TriplePointCModel

namespace TriplePointC.OuterTraceProjection

/-- The characteristic relation converts the projection into the cubic
defect divided by the two positive factors t and t + σ. -/
theorem projection_identity {q κ σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hκ : κ^2 = σ^2*(q+σ)) :
    t*(t+σ)*((q+σ)-κ^2/(σ*t)-t) = t^2*(q-t)-κ^2 := by
  rw [hκ]
  field_simp [hσ.ne', ht.ne']
  ring

/-- A positive defect makes the prescribed trace projection positive. -/
theorem projection_pos {q κ σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hκ : κ^2 = σ^2*(q+σ)) (hd : 0 < t^2*(q-t)-κ^2) :
    0 < (q+σ)-κ^2/(σ*t)-t := by
  rw [← projection_identity hσ ht hκ] at hd
  exact pos_of_mul_pos_right hd (mul_nonneg ht.le (add_pos ht hσ).le)

/-- The two adjacent jump relations turn the prescribed trace defect into
the product of the jump sizes and the squared difference of slopes. -/
theorem prescribed_defect {q k ℓ A B : ℝ} (h₁ : q-k^2=A/2)
    (h₂ : k^2-ℓ^2=(A+B)/2) :
    ((A+B)/2)^2*(q-(A+B)/2)-((A*k+B*ℓ)/2)^2 = A*B*(k-ℓ)^2/4 := by
  linear_combination ((A+B)^2/4)*h₁ + (B*(A+B)/4)*h₂

end TriplePointC.OuterTraceProjection
