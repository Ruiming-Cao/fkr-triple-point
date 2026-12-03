import TriplePointCModel

noncomputable section
namespace TriplePointC
open scoped BigOperators

/-- The oriented two-state area associated with the graph of a scalar flux. -/
def fluxPairArea (f : ℝ → ℝ) (a b : ℝ) : ℝ := f a*b-a*f b

/-- At three states an equal-marginal coupling has just one oriented cycle
    current. Its measured area is that current times the oriented triangle area. -/
theorem three_state_area_current (π : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (f : ℝ → ℝ)
    (hm : ∀ i, (∑ j, π i j) = ∑ j, π j i) :
    (∑ i, ∑ j, π i j*fluxPairArea f (u i) (u j)) =
    (π 0 1-π 1 0)*(fluxPairArea f (u 0) (u 1)+fluxPairArea f (u 1) (u 2)+
      fluxPairArea f (u 2) (u 0)) := by
  have h0 := hm 0
  have h1 := hm 1
  simp only [Fin.sum_univ_three] at h0 h1 ⊢
  have e0 : π 0 2 = π 2 0-(π 0 1-π 1 0) := by linarith
  have e1 : π 1 2 = π 2 1+(π 0 1-π 1 0) := by linarith
  rw [e0,e1]
  unfold fluxPairArea
  ring

/-- Zero area forces a symmetric coupling whenever the three flux points
    are noncollinear. The argument works for signed weights as well. -/
theorem three_state_zero_area_symmetry (π : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (f : ℝ → ℝ)
    (hm : ∀ i, (∑ j, π i j) = ∑ j, π j i)
    (hz : (∑ i, ∑ j, π i j*fluxPairArea f (u i) (u j))=0)
    (ha : fluxPairArea f (u 0) (u 1)+fluxPairArea f (u 1) (u 2)+
      fluxPairArea f (u 2) (u 0) ≠ 0) : ∀ i j, π i j=π j i := by
  rw [three_state_area_current π u f hm] at hz
  have e := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right ha)
  have h0 := hm 0
  have h1 := hm 1
  simp only [Fin.sum_univ_three] at h0 h1
  have e0 : π 0 2 = π 2 0 := by linarith
  have e1 : π 1 2 = π 2 1 := by linarith
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact e | exact e.symm | exact e0 | exact e0.symm | exact e1 | exact e1.symm

/-- Only flux values at the three states need to lie on the Burgers parabola. -/
theorem three_quadratic_states_area (f : ℝ → ℝ) (a b c : ℝ)
    (ha : f a=a^2/2) (hb : f b=b^2/2) (hc : f c=c^2/2) :
    fluxPairArea f a b+fluxPairArea f b c+fluxPairArea f c a =
    -(b-a)*(c-b)*(c-a)/2 := by
  simp only [fluxPairArea,ha,hb,hc]
  ring

/-- Adding the transverse constraint pairing cancels the two shear products
    and the longitudinal primitive exactly. Upper-case variables are a second state. -/
theorem two_divergence_pairings (u H v z U F V Z : ℝ) :
    (u*(-F-Z)+H*U+v*V)+(0*(-H-z)+Z*u-V*v)=H*U-u*F := by ring

end TriplePointC
