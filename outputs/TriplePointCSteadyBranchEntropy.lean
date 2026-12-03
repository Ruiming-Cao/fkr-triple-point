import TriplePointCEntropyFlux

noncomputable section
namespace TriplePointC.SteadyBranch
open TriplePointC.Profile

/-- In the e=1, c_y=0 chart, (T,Y)=(-ξ,η), u=C-q and v=-w.
    The first component changes sign under the reflection of the independent
    coordinate. -/
theorem physical_entropy (C q w : ℝ) :
    (-(entropyFlux (C,0) (C-q,-w)).1,(entropyFlux (C,0) (C-q,-w)).2) =
      (q^3/3+w^2/2-C*q^2/2+C^3/6,q*w-C*w) := by
  apply Prod.ext <;> dsimp [entropyFlux] <;> ring

/-- The actual physical shock predicate in the stationary chart has these
    two conservative jumps and this strict orientation. No division by a
    jump strength or by b enters the reduction. -/
theorem physical_shock_iff (C b qL wL qR wR : ℝ) :
    Shock (C,0) 1 b (C-qL,-wL) (C-qR,-wR) ↔
      b*(qR^2/2-qL^2/2)=wR-wL ∧ b*(wR-wL)=qR-qL ∧ 0<b*(qR-qL) := by
  unfold Shock
  dsimp only
  constructor
  · rintro ⟨hm,hv,hs⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination hm
    · linear_combination -hv
    · nlinarith only [hs]
  · rintro ⟨hm,hv,hs⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination hm
    · linear_combination -hv
    · nlinarith only [hs]

/-- Entropy production [flux]-b[density], right minus left in Y−bT. -/
theorem reduced_entropy_jump (b qL wL qR wR : ℝ)
    (ha : b*(qR^2/2-qL^2/2)=wR-wL) (hw : b*(wR-wL)=qR-qL) :
    qR*wR-qL*wL-b*((qR^3/3+wR^2/2)-(qL^3/3+wL^2/2))= -b*(qR-qL)^3/12 := by
  linear_combination -(qR+qL)/2*ha-(wR+wL)/2*hw

/-- Physical and reduced entropy have the same negative shock defect.
    The graph is oriented by increasing Y−bT. -/
theorem physical_entropy_defect (C b qL wL qR wR : ℝ)
    (hs : Shock (C,0) 1 b (C-qL,-wL) (C-qR,-wR)) :
    normalJump (C,0) 1 b (entropyFlux (C,0)) (C-qL,-wL) (C-qR,-wR) =
      qR*wR-qL*wL-b*((qR^3/3+wR^2/2)-(qL^3/3+wL^2/2)) ∧
    qR*wR-qL*wL-b*((qR^3/3+wR^2/2)-(qL^3/3+wL^2/2))<0 := by
  obtain ⟨ha,hw,_⟩ := (physical_shock_iff _ _ _ _ _ _).mp hs
  have H := shock_physical_fluxes hs
  rw [reduced_entropy_jump _ _ _ _ _ ha hw]
  have he := H.2.2.1
  dsimp only at he
  have eqv : b*((C-qR)-(C-qL))^3/12= -b*(qR-qL)^3/12 := by ring
  exact ⟨he.trans eqv,(he.trans eqv) ▸ H.2.2.2⟩

/-- In smooth sectors a=q²/2 obeys a_T+w_Y=−R/2 and w_T+q_Y=0.
    Their physical entropy source recovers u*R/2, including its sign. -/
theorem smooth_entropy_source (C q w qt wt qy wy R : ℝ)
    (hm : q*qt+wy= -R/2) (hc : wt+qy=0) :
    q^2*qt+w*wt+qy*w+q*wy= -q*R/2 ∧
    (q^2-C*q)*qt+w*wt+qy*w+(q-C)*wy=(C-q)*R/2 := by
  constructor
  · linear_combination q*hm+w*hc
  · linear_combination (q-C)*hm+w*hc

end TriplePointC.SteadyBranch
