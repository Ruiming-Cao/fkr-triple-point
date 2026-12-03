import TriplePointCGlobalProfileGreen
import TriplePointCIncomingIdentification

noncomputable section
namespace TriplePointC.Profile
open MeasureTheory

/-- In the original spacetime measure, class membership is equivalent to
agreement almost everywhere with the stationary lift of a configuration. -/
theorem allowed_iff_configuration_ae (c : Plane) (G : SpaceTime → State) :
    Allowed c G ↔ ∃ a : Configuration c, ∀ᵐ p ∂spaceTimeMeasure, G p=a.value p.1 := by
  constructor
  · rintro ⟨a,g,_,_,_,hval,hG,_⟩
    have h : (g ∘ Prod.fst : SpaceTime → State) =ᵐ[spaceTimeMeasure] a.value ∘ Prod.fst :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hval
    refine ⟨a,?_⟩
    filter_upwards [hG,h] with p h₁ h₂ using h₁.trans h₂
  · rintro ⟨a,h⟩
    exact a.allowed_of_weakEntropy h a.weakEntropy_value

/-- Projected onto the physical transverse coordinate, each defect density
is exactly the cube of its longitudinal jump divided by twelve. -/
theorem Configuration.entropy_cubic_rays {c : Plane} (a : Configuration c)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    let k := fun b : ℝ => -c.2/2-a.e/b
    fluxPairing (entropyFlux c) a.value φ =
      (rayTest φ a.e (k a.b12)*(a.q2.1-a.q1.1)^3+
       rayTest φ a.e (k a.b23)*(a.q3.1-a.q2.1)^3+
       rayTest φ (-a.e) (k a.b14)*(a.q4.1-a.q1.1)^3)/12 := by
  dsimp only
  rw [a.global_fluxPairing (entropyFlux c) (Or.inr (Or.inr rfl)) φ hφ hc,
    (shock_physical_fluxes a.jump12).2.2.1, (shock_physical_fluxes a.jump23).2.2.1,
    (shock_physical_fluxes a.jump14).2.2.1]
  field_simp [a.lax12.1.ne,a.lax23.1.ne,(outgoing_slope_negative a).ne]
  ring

/-- Every ordered incoming triple, including a sonic third state, has one
configuration with these three states whose stationary lift satisfies Allowed. -/
theorem unique_allowed_configuration_from_roots (c : Plane) (e w₁ x y z : ℝ)
    (he : e=1 ∨ e= -1) (hz : 0≤z) (hzy : z<y) (hyx : y<x) :
    ∃! a : Configuration c, a.e=e ∧ a.q1=angularState c e x w₁ ∧
      a.q2=angularState c e y (w₁-shockDrop x y) ∧
      a.q3=angularState c e z (w₁-shockDrop x y-shockDrop y z) ∧
      Allowed c (fun p : SpaceTime => a.value p.1) := by
  obtain ⟨_,_,a,ha,_,_,h1,h2,h3,_⟩ :=
    configuration_from_incoming_roots c e w₁ x y z he hz hzy hyx
  refine ⟨a,⟨ha,h1,h2,h3,a.allowed_stationary⟩,?_⟩
  rintro b ⟨hb,hb1,hb2,hb3,_⟩
  have q1 := hb1.trans h1.symm
  have q2 := hb2.trans h2.symm
  have q3 := hb3.trans h3.symm
  have eq12 := negative_shock_mean b.orientation b.lax12.1 b.jump12
  have eq23 := negative_shock_mean b.orientation b.lax23.1 b.jump23
  rw [q1,q2,←negative_shock_mean a.orientation a.lax12.1 a.jump12] at eq12
  rw [q2,q3,←negative_shock_mean a.orientation a.lax23.1 a.jump23] at eq23
  simp only [one_div,inv_inj] at eq12 eq23
  exact configuration_eq_of_exterior_observables b a (hb.trans ha.symm) eq12 eq23
    (congrArg Prod.snd q1) (congrArg Prod.snd q3)

end TriplePointC.Profile
