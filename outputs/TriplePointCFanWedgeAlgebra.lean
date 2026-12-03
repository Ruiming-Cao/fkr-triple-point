import TriplePointCEntropyFlux

noncomputable section
namespace TriplePointC.Profile

/-- Pairing of a constant flux jump `(X,V)` on a half wedge, after integration
along its sloping edge (`I`) and its horizontal edge (`T`). -/
def halfWedgeTerm (σ k X V I T : ℝ) : ℝ := (X-k*V)*I-σ*V*T

private theorem halfWedgeTerm_jump (c : Plane) (e b σ : ℝ) (F : State → Plane)
    (L R : State) (I T : ℝ) (hb : b ≠ 0) :
    halfWedgeTerm σ (-c.2/2-e/b) ((F R).1-(F L).1) ((F R).2-(F L).2) I T =
      -((-I/b)*normalJump c e b F L R)-σ*((F R).2-(F L).2)*T := by
  unfold halfWedgeTerm normalJump
  field_simp [hb]
  ring

/-- Horizontal-edge terms from the three jumps cancel the endpoint
increment of the fan. What remains is the true physical normal jump on
each half ray with its line-integral weight. -/
theorem fanWedgeAlgebra {c : Plane} (a : Configuration c) (F : State → Plane)
    (I12 I23 I14 T : ℝ) :
    halfWedgeTerm a.e (-c.2/2-a.e/a.b12)
      ((F a.q2).1-(F a.q1).1) ((F a.q2).2-(F a.q1).2) I12 T +
    halfWedgeTerm a.e (-c.2/2-a.e/a.b23)
      ((F a.q3).1-(F a.q2).1) ((F a.q3).2-(F a.q2).2) I23 T +
    halfWedgeTerm (-a.e) (-c.2/2-a.e/a.b14)
      ((F a.q4).1-(F a.q1).1) ((F a.q4).2-(F a.q1).2) I14 T -
    a.e*T*((F a.q4).2-(F a.q3).2) =
      -((-I12/a.b12)*normalJump c a.e a.b12 F a.q1 a.q2 +
        (-I23/a.b23)*normalJump c a.e a.b23 F a.q2 a.q3 +
        (-I14/a.b14)*normalJump c a.e a.b14 F a.q1 a.q4) := by
  have hb14 : a.b14 ≠ 0 := by
    intro h
    have ht := a.jump14.2.2
    rw [h, zero_mul] at ht
    exact lt_irrefl _ ht
  rw [halfWedgeTerm_jump _ _ _ _ _ _ _ _ _ a.lax12.1.ne,
      halfWedgeTerm_jump _ _ _ _ _ _ _ _ _ a.lax23.1.ne,
      halfWedgeTerm_jump _ _ _ _ _ _ _ _ _ hb14]
  ring

end TriplePointC.Profile
end
