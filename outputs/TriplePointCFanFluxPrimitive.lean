import TriplePointCEntropyFlux
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TriplePointC.Profile

/-- Derivatives with respect to the bounded inverse-slope parameter, including its sonic end. -/
def fanFluxDx (F : State → Plane) (c : Plane) (e off : ℝ) : ℝ → ℝ :=
  deriv (fun s => (F (fanState c e off s)).1)

def fanFluxDy (F : State → Plane) (c : Plane) (e off : ℝ) : ℝ → ℝ :=
  deriv (fun s => (F (fanState c e off s)).2)

theorem fanFluxC1 {c : Plane} {e off : ℝ} {F : State → Plane}
    (hF : F = momentumFlux c ∨ F = constraintFlux ∨ F = entropyFlux c) :
    ContDiff ℝ 1 (fun s => (F (fanState c e off s)).1) ∧
    ContDiff ℝ 1 (fun s => (F (fanState c e off s)).2) := by
  rcases hF with rfl | rfl | rfl <;> constructor <;>
    dsimp [fanState, momentumFlux, constraintFlux, entropyFlux] <;>
    repeat' first | exact contDiff_const | exact contDiff_id | apply ContDiff.sub
                  | apply ContDiff.add | apply ContDiff.neg | apply ContDiff.div_const
                  | apply ContDiff.mul

theorem fanFluxPrimitive {c : Plane} {e off : ℝ} {F : State → Plane}
    (he : e = 1 ∨ e = -1)
    (hF : F = momentumFlux c ∨ F = constraintFlux ∨ F = entropyFlux c) :
    Continuous (fanFluxDx F c e off) ∧ Continuous (fanFluxDy F c e off) ∧
    ∀ s, fanFluxDx F c e off s + (c.2/2+e*s)*fanFluxDy F c e off s = 0 := by
  obtain ⟨h₁,h₂⟩ := fanFluxC1 (e := e) (off := off) hF
  refine ⟨h₁.continuous_deriv le_rfl, h₂.continuous_deriv le_rfl, ?_⟩
  intro s
  let U := fun a : ℝ => sonicValue c-a^2
  let V := fun a : ℝ => c.2/2*(U a)-2*e*a^3/3+off
  let m := c.2/2+e*s
  let d := -2*s
  have hU : HasDerivAt U d s := by
    convert (hasDerivAt_const s (sonicValue c)).sub ((hasDerivAt_id s).pow 2) using 1
    dsimp [U,d]
    ring
  have hV : HasDerivAt V (m*d) s := by
    convert (((hU.const_mul (c.2/2)).sub
      ((((hasDerivAt_id s).pow 3).const_mul (2*e)).div_const 3)).add_const off) using 1
    dsimp [V,m,d]
    ring
  have hs : U s-c.1+m^2-c.2*m=0 := by
    dsimp [U,sonicValue,m]
    rcases he with H | H <;> rw [H] <;> ring
  have cancel {G : State → Plane} {X Y : ℝ}
      (hx : HasDerivAt (fun a => (G (fanState c e off a)).1) X s)
      (hy : HasDerivAt (fun a => (G (fanState c e off a)).2) Y s)
      (h : X+m*Y=0) : fanFluxDx G c e off s+m*fanFluxDy G c e off s=0 := by
    rw [fanFluxDx, fanFluxDy, hx.deriv, hy.deriv]
    exact h
  rcases hF with rfl | rfl | rfl
  · apply cancel (((hU.pow 2).div_const 2).sub (hU.const_mul c.1))
      (hV.sub (hU.const_mul c.2))
    linear_combination d*hs
  · apply cancel hV hU.neg
    ring
  · apply cancel (((((hU.pow 3).div_const 3).sub ((hV.pow 2).div_const 2)).sub
      (((hU.pow 2).const_mul c.1).div_const 2)))
      ((hU.mul hV).sub (((hU.pow 2).const_mul c.2).div_const 2))
    linear_combination (U s)*d*hs

theorem fanFluxDx_eq {c : Plane} {e off : ℝ} {F : State → Plane}
    (he : e = 1 ∨ e = -1)
    (hF : F = momentumFlux c ∨ F = constraintFlux ∨ F = entropyFlux c) (s : ℝ) :
    fanFluxDx F c e off s = (-c.2/2-e*s)*fanFluxDy F c e off s := by
  linear_combination (fanFluxPrimitive (off := off) he hF).2.2 s

theorem fanFluxFTC {c : Plane} {e off : ℝ} {F : State → Plane}
    (hF : F = momentumFlux c ∨ F = constraintFlux ∨ F = entropyFlux c) (u v : ℝ) :
    (∫ s in u..v, fanFluxDx F c e off s) =
      (F (fanState c e off v)).1 - (F (fanState c e off u)).1 ∧
    (∫ s in u..v, fanFluxDy F c e off s) =
      (F (fanState c e off v)).2 - (F (fanState c e off u)).2 := by
  obtain ⟨h₁,h₂⟩ := fanFluxC1 (e := e) (off := off) hF
  constructor
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => ((h₁.differentiable le_rfl) s).hasDerivAt)
      ((h₁.continuous_deriv le_rfl).intervalIntegrable _ _)
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => ((h₂.differentiable le_rfl) s).hasDerivAt)
      ((h₂.continuous_deriv le_rfl).intervalIntegrable _ _)

end TriplePointC.Profile

end
