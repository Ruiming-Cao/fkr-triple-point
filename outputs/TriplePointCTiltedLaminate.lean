import TriplePointCFourAtomFlux

noncomputable section
namespace TriplePointC.Profile.TiltedLaminate

/-- Three spacetime flux rows applied to the normal `(τ,ξ,η)` in the laboratory frame.
The conditional mean transverse velocity is `v` and its conditional variance is `s`. -/
def action (τ ξ η u v s : ℝ) : ℝ × ℝ × ℝ :=
  (v*ξ-u*η, u*τ+u^2/2*ξ+v*η, u^2/2*τ+(u^3/3-(v^2+s)/2)*ξ+u*v*η)

def mix (p : ℝ) (x y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1-p)*x.1+p*y.1,(1-p)*x.2.1+p*y.2.1,(1-p)*x.2.2+p*y.2.2)

/-- The physical flux definitions in any moving frame differ only in the time covector. -/
theorem action_moving (c : Plane) (τ ξ η u v : ℝ) :
    action (τ-c.1*ξ-c.2*η) ξ η u v 0 =
    ((constraintFlux (u,v)).1*ξ+(constraintFlux (u,v)).2*η,
     u*τ+(momentumFlux c (u,v)).1*ξ+(momentumFlux c (u,v)).2*η,
     u^2/2*τ+(entropyFlux c (u,v)).1*ξ+(entropyFlux c (u,v)).2*η) := by
  apply Prod.ext
  · dsimp [action,constraintFlux]; ring
  · apply Prod.ext <;> dsimp [action,momentumFlux,entropyFlux] <;> ring

theorem action_conditional (τ ξ η u V h p : ℝ) :
    mix p (action τ ξ η u (V-h) 0) (action τ ξ η u (V+h) 0) =
    action τ ξ η u (V+(2*p-1)*h) (4*p*(1-p)*h^2) := by
  apply Prod.ext
  · dsimp [mix,action]; ring
  · apply Prod.ext <;> dsimp [mix,action] <;> ring

/-- Any equal-longitudinal-velocity split has the nonzero time normal `(1,0,0)`. -/
theorem time_kernel (u v v' s s' : ℝ) : action 1 0 0 u v s=action 1 0 0 u v' s' := by
  simp [action]

/-- The two different longitudinal levels have common normal flux. Its longitudinal
normal component is one, including when the transverse mean jump vanishes. -/
theorem tilted_kernel (a D v k : ℝ) :
    action (-(a+D/2)-k^2) 1 k a v 0 =
    action (-(a+D/2)-k^2) 1 k (a+D) (v+D*k) (D^3/6) := by
  apply Prod.ext
  · dsimp [action]; ring
  · apply Prod.ext <;> dsimp [action] <;> ring

/-- The conditional bias is chosen from the high-level width, with strictly positive
weights, including the limiting unbiased case `h²=D³/6`. -/
theorem bias_parameters (D h : ℝ) (hD : 0<D) (hh : 0≤h) (hs : D^3/6 ≤ h^2) :
    let t := Real.sqrt (h^2-D^3/6)
    let p := (1+t/h)/2
    0<p ∧ p<1 ∧ (2*p-1)*h=t ∧ 4*p*(1-p)*h^2=D^3/6 := by
  dsimp only
  let t := Real.sqrt (h^2-D^3/6)
  have ht : t^2=h^2-D^3/6 := Real.sq_sqrt (sub_nonneg.mpr hs)
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have hd3 : 0<D^3/6 := by positivity
  have hp : 0<h := by nlinarith
  have hth : t<h := by nlinarith [sq_nonneg (t-h)]
  change 0 < (1+t/h)/2 ∧ (1+t/h)/2<1 ∧ _ ∧ _
  refine ⟨by positivity, by linarith [(div_lt_one hp).mpr hth], ?_, ?_⟩
  · change (2*((1+t/h)/2)-1)*h=t
    field_simp; ring
  · change 4*((1+t/h)/2)*(1-((1+t/h)/2))*h^2=D^3/6
    field_simp [hp.ne']
    nlinarith [ht]

/-- Mirroring the tilted branches restores the prescribed four equal atom weights. -/
theorem mirror_weights (p Lm Lp Hm Hp : ℝ) :
    ((Lm+((1-p)*Hm+p*Hp))/2 + (Lp+(p*Hm+(1-p)*Hp))/2)/2 =
      (Lm+Lp+Hm+Hp)/4 := by ring

/-- Flux equality from a pure low endpoint to a biased high distribution. -/
theorem branch_kernel (a D vl V h p : ℝ) (hd : D ≠ 0) (hv : 4*p*(1-p)*h^2=D^3/6) :
    let k := (V+(2*p-1)*h-vl)/D
    let τ := -(a+D/2)-k^2
    action τ 1 k a vl 0 = mix p (action τ 1 k (a+D) (V-h) 0) (action τ 1 k (a+D) (V+h) 0) := by
  intro k τ
  rw [action_conditional, hv, show V+(2*p-1)*h=vl+D*k by dsimp [k]; field_simp]
  exact tilted_kernel a D vl k

end TriplePointC.Profile.TiltedLaminate
