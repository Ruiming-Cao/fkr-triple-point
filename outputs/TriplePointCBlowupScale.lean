import TriplePointC
import TriplePointCProfileValue

noncomputable section

namespace TriplePointC

/-- Scaling the moving-frame coordinates multiplies the blowup radius. -/
theorem blowup_mul_scale (W : Flow) (p : Point) (c : Vel) (r a : ℝ) (z : Point) :
    blowup W p c (r * a) z = blowup W p c r (a • z) := by
  rcases z with ⟨⟨x, y⟩, t⟩
  have hx : p.1.1 + r * a * (x + t * c.1) = p.1.1 + r * (a * x + a * t * c.1) := by ring
  have hy : p.1.2 + r * a * (y + t * c.2) = p.1.2 + r * (a * y + a * t * c.2) := by ring
  have ht : p.2 + r * a * t = p.2 + r * (a * t) := by ring
  apply congrArg (fun q : Point => (W.u q, W.v q))
  exact Prod.ext (Prod.ext hx hy) ht

/-- The stationary lift of a configuration is unchanged by positive spacetime dilations. -/
theorem Profile.Configuration.value_spacetime_smul {c : Vel} (A : Profile.Configuration c)
    {a : ℝ} (ha : 0 < a) (z : Point) : A.value (a • z).1 = A.value z.1 :=
  A.value_scale ha z.1

end TriplePointC

end
