import TriplePointCModel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC.ThinPulse
open Set

/-- Both longitudinal and temporal coordinates use the affine change of scale. -/
theorem pullback_derivative {u : ℝ → ℝ} {x₀ ε X D : ℝ}
    (hu : HasDerivAt u D (x₀+ε*X)) :
    HasDerivAt (fun z => u (x₀+ε*z)) (ε*D) X := by
  have h := hu.comp X (((hasDerivAt_id X).const_mul ε).const_add x₀)
  simpa [Function.comp_def,mul_comm] using h

/-- The scaled first derivative carries another factor of the width. -/
theorem pullback_second_derivative {u : ℝ → ℝ} {x₀ ε X D₂ : ℝ}
    (hu : HasDerivAt (deriv u) D₂ (x₀+ε*X)) :
    HasDerivAt (fun z => ε*deriv u (x₀+ε*z)) (ε^2*D₂) X := by
  convert (pullback_derivative hu).const_mul ε using 1
  ring

/-- The source is unscaled reaction per unit physical time and V=v/ε.
    The last component is the rescaled transverse compatibility equation. -/
theorem scaled_momentum {ε ν U ut ux uxx uy vx vy R : ℝ} (hε : ε ≠ 0)
    (mom : ut+U*ux+vy=R/2+ν*uxx) (curl : vx=uy) :
    ε*ut+U*(ε*ux)+ε^2*(vy/ε)=ε*R/2+(ν/ε)*(ε^2*uxx) ∧ ε*vx/ε=uy := by
  constructor
  · rw [show ε^2*(vy/ε)=ε*vy by field_simp; ring, show ν/ε*(ε^2*uxx)=ε*ν*uxx by
      field_simp
      ring]
    linear_combination ε*mom
  · rw [← curl]
    field_simp

private theorem x_flux_deriv {a e z w : ℝ → ℝ} {ax ex zx wx x ε μ : ℝ}
    (ha : HasDerivAt a ax x) (he : HasDerivAt e ex x)
    (hz : HasDerivAt z zx x) (hw : HasDerivAt w wx x) :
    HasDerivAt (fun r => a r*(e r)^2/2+(e r)^3/3-ε^2*(z r)^2/2-μ*e r*w r)
      (ax*(e x)^2/2+(a x*e x+(e x)^2)*ex-ε^2*z x*zx-μ*(ex*w x+e x*wx)) x := by
  convert (((((ha.mul (he.pow 2)).div_const 2).add ((he.pow 3).div_const 3)).sub
    (((hz.pow 2).const_mul (ε^2)).div_const 2)).sub ((he.const_mul μ).mul hw)) using 1
  ring

/-- Pointwise balance on actual coordinate slices. The smooth reference a
    solves inviscid row Burgers, with transverse primitive b. The hypotheses
    on second derivatives are only along the longitudinal coordinate. -/
theorem relative_balance (U V a b : ℝ → ℝ → ℝ → ℝ) (x y s ε μ R : ℝ)
    {Ut at' Ux ax Uxx axx Uy ay Vx bx Vy by' : ℝ}
    (htU : HasDerivAt (U x y) Ut s) (hta : HasDerivAt (a x y) at' s)
    (hxU : HasDerivAt (fun r => U r y s) Ux x)
    (hxa : HasDerivAt (fun r => a r y s) ax x)
    (hxxU : HasDerivAt (deriv (fun r => U r y s)) Uxx x)
    (hxxa : HasDerivAt (deriv (fun r => a r y s)) axx x)
    (hyU : HasDerivAt (fun r => U x r s) Uy y)
    (hya : HasDerivAt (fun r => a x r s) ay y)
    (hxV : HasDerivAt (fun r => V r y s) Vx x)
    (hxb : HasDerivAt (fun r => b r y s) bx x)
    (hyV : HasDerivAt (fun r => V x r s) Vy y)
    (hyb : HasDerivAt (fun r => b x r s) by' y)
    (mom : Ut+U x y s*Ux+ε^2*Vy=ε*R/2+μ*Uxx)
    (row : at'+a x y s*ax=0) (curl : Vx=Uy) (refCurl : bx=ay) :
    let e := fun X Y S => U X Y S-a X Y S
    let z := fun X Y S => V X Y S-b X Y S
    let w := fun X => deriv (fun r => U r y s) X-deriv (fun r => a r y s) X
    deriv (fun S => (e x y S)^2/2) s +
      deriv (fun X => a X y s*(e X y s)^2/2+(e X y s)^3/3-
        ε^2*(z X y s)^2/2-μ*e X y s*w X) x +
      deriv (fun Y => ε^2*e x Y s*z x Y s) y =
      -ax*(e x y s)^2/2-μ*(Ux-ax)^2+
        e x y s*(ε*R/2-ε^2*by'+μ*axx) := by
  dsimp only
  have ht := (((htU.sub hta).pow 2).div_const 2).deriv
  have hx := (x_flux_deriv (ε:=ε) (μ:=μ) hxa (hxU.sub hxa) (hxV.sub hxb) (hxxU.sub hxxa)).deriv
  have hy := ((((hyU.sub hya).const_mul (ε^2)).mul (hyV.sub hyb))).deriv
  rw [ht,hx,hy]
  simp only [Pi.sub_apply,hxU.deriv,hxa.deriv,curl,refCurl]
  linear_combination (U x y s-a x y s)*mom - (U x y s-a x y s)*row

end TriplePointC.ThinPulse
