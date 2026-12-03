import TriplePointCModel

namespace TriplePointC.SoftMinCore

/-- Nonadjacent pair bracket for two successive Rankine–Hugoniot jumps.
    The signed jumps of longitudinal speed are a,b, the graph slopes k,l. -/
theorem outer_pair (a b k l : ℝ) :
    (a+b)*(-k^2*a-l^2*b)+(k*a+l*b)^2 = -a*b*(k-l)^2 := by ring

/-- Recompute both flux increments from physical endpoint velocities. -/
theorem physical_outer_pair (u₁ u₂ u₃ v₁ v₂ v₃ c k l : ℝ)
    (hc₁ : c = (u₁+u₂)/2+k^2) (hc₂ : c = (u₂+u₃)/2+l^2)
    (hv₁ : v₂-v₁ = -k*(u₂-u₁)) (hv₂ : v₃-v₂ = -l*(u₃-u₂)) :
    (u₃-u₁)^2*((u₁+u₃)/2-c)+(v₃-v₁)^2 =
      -(u₂-u₁)*(u₃-u₂)*(k-l)^2 := by
  have hv : v₃-v₁ = -(k*(u₂-u₁)+l*(u₃-u₂)) := by linarith
  rw [hv]
  linear_combination -(u₃-u₁)*(u₂-u₁)*hc₁ - (u₃-u₁)*(u₃-u₂)*hc₂

/-- At the vertex the three soft-min weights are equal. -/
theorem vertex_coefficient_pos (a b k l : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hkl : k ≠ l) :
    0 < -(1/2 : ℝ)*(1/3)*(1/3)*(-a*b*(k-l)^2) := by
  have hs : 0 < (k-l)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hkl)
  nlinarith [mul_pos (mul_pos ha hb) hs]

end TriplePointC.SoftMinCore
