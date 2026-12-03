import TriplePointCEntropyFlux

noncomputable section
namespace TriplePointC
open Profile MeasureTheory Filter
open scoped BigOperators

/-- On an affine velocity line the moving-frame fluxes have the same drift
    in the longitudinal coordinate x+k*y. Their two additive constants disappear in jumps. -/
theorem affine_physical_flux_reduction (c : Plane) (k d u : ℝ) :
    let q : State := (u,k*u+d)
    let a := k^2-c.1-k*c.2
    (momentumFlux c q).1+k*(momentumFlux c q).2-a*u = u^2/2+k*d ∧
    (entropyFlux c q).1+k*(entropyFlux c q).2-a*u^2/2 = u^3/3-d^2/2 ∧
    (constraintFlux q).1+k*(constraintFlux q).2=d := by
  dsimp [momentumFlux, entropyFlux, constraintFlux]
  constructor
  · ring
  constructor <;> ring

/-- Two-point commutator for the Burgers conservation and quadratic entropy pairs. -/
def burgersCommutator (u w : ℝ) : ℝ :=
  (u-w)*(u^3/3-w^3/3)-(u^2/2-w^2/2)^2

theorem burgers_commutator_fourth (u w : ℝ) : burgersCommutator u w = (u-w)^4/12 := by
  unfold burgersCommutator
  ring

/-- Directly in the two projected physical fluxes, the common drift terms cancel. -/
theorem affine_physical_commutator (c : Plane) (k d u w : ℝ) :
    let q := fun a : ℝ => ((a,k*a+d) : State)
    let M := fun a => (momentumFlux c (q a)).1+k*(momentumFlux c (q a)).2
    let E := fun a => (entropyFlux c (q a)).1+k*(entropyFlux c (q a)).2
    (u-w)*(E u-E w)-(u^2/2-w^2/2)*(M u-M w)=(u-w)^4/12 := by
  dsimp [momentumFlux,entropyFlux]
  ring

/-- No normalization is needed. Every two positive-weight atoms agree if their
    weighted two-point commutation sum vanishes. -/
theorem finite_zero_commutator_rigidity {ι : Type*} (s : Finset ι) (p u : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hz : (∑ i ∈ s, ∑ j ∈ s, p i*p j*burgersCommutator (u i) (u j))=0) :
    ∀ i ∈ s, ∀ j ∈ s, 0 < p i → 0 < p j → u i = u j := by
  have hn (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      0 ≤ p i*p j*burgersCommutator (u i) (u j) := by
    rw [burgers_commutator_fourth]
    exact mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (by positivity)
  intro i hi j hj hpi hpj
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x hx => Finset.sum_nonneg (hn x hx))).mp hz i hi
  have pair := (Finset.sum_eq_zero_iff_of_nonneg (hn i hi)).mp row j hj
  have h0 := (mul_eq_zero.mp pair).resolve_left (mul_pos hpi hpj).ne'
  rw [burgers_commutator_fourth] at h0
  by_contra h
  exact (div_ne_zero (pow_ne_zero 4 (sub_ne_zero.mpr h)) (by norm_num)) h0

/-- General probability laws, including nonatomic laws. Explicit integrability prevents
    the default-zero convention of the Bochner integral from implying rigidity. -/
theorem probability_zero_commutator_rigidity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : α → ℝ)
    (hrows : ∀ᵐ x ∂μ, Integrable (fun y => burgersCommutator (u x) (u y)) μ)
    (houter : Integrable (fun x => ∫ y, burgersCommutator (u x) (u y) ∂μ) μ)
    (hz : (∫ x, ∫ y, burgersCommutator (u x) (u y) ∂μ ∂μ)=0) :
    ∃ a : ℝ, ∀ᵐ y ∂μ, u y = a := by
  have hn (x y : α) : 0 ≤ burgersCommutator (u x) (u y) := by
    rw [burgers_commutator_fourth]; positivity
  have he := (integral_eq_zero_iff_of_nonneg (fun x => integral_nonneg (hn x)) houter).mp hz
  obtain ⟨x,hix,hx⟩ := (hrows.and he).exists
  refine ⟨u x, ((integral_eq_zero_iff_of_nonneg (hn x) hix).mp hx).mono ?_⟩
  intro y hy
  change burgersCommutator (u x) (u y) = 0 at hy
  rw [burgers_commutator_fourth] at hy
  by_contra h
  exact (div_ne_zero (pow_ne_zero 4 (sub_ne_zero.mpr (Ne.symm h))) (by norm_num)) hy

/-- The maximum-velocity vertex determinant is strictly positive whenever the
    deficit has positive first and second moments. -/
theorem max_velocity_vertex_determinant {A B C V : ℝ} (ha : 0<A) (hb : 0<B)
    (hc : B^2 ≤ A*C) (hv : 0 ≤ V) :
    0 < A*B^2/12 ∧ A*B^2/12 ≤ A^2*C/3-A*B^2/4+V/2 := by
  constructor
  · positivity
  · nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hc), hv]

/-- First-row cofactor expansion for the actual three reduced moment rows
    (0,y,-x), (x,b/2,y), (b/2,c/3-h/2,l). -/
theorem reduced_moment_cofactors (x y b c l h : ℝ) :
    0*((b/2)*l-y*(c/3-h/2))-y*(x*l-y*(b/2))+(-x)*(x*(c/3-h/2)-(b/2)*(b/2)) =
      -x^2*c/3+x*b^2/4+(x^2*h-2*x*y*l+y^2*b)/2 := by ring

/-- The transverse remainder appearing in the cofactor expansion is exactly a
    weighted sum of squares on any finite empirical law. -/
theorem transverse_moment_square {ι : Type*} (s : Finset ι) (p X Y : ι → ℝ) (x y : ℝ) :
    x^2*(∑ i ∈ s, p i*(Y i)^2)-2*x*y*(∑ i ∈ s, p i*(X i*Y i))+
      y^2*(∑ i ∈ s, p i*(X i)^2) = ∑ i ∈ s, p i*(x*Y i-y*X i)^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end TriplePointC

