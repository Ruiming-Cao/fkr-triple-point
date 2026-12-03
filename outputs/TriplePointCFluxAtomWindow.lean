import TriplePointCModel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

noncomputable section
namespace TriplePointC
open Set MeasureTheory Filter
open scoped Topology

/-- Unit-height tent. It tests the mass of an atom, without division by the
    window width that would instead measure a density. -/
def fluxAtomWindow (p h x : ℝ) := max 0 (1-|x-p|/h)

theorem flux_atom_window_test (p : ℝ) {h : ℝ} (hh : 0<h) :
    Continuous (fluxAtomWindow p h) ∧ HasCompactSupport (fluxAtomWindow p h) := by
  constructor
  · unfold fluxAtomWindow
    fun_prop
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := p-h) (b := p+h))
    apply Function.support_subset_iff'.mpr
    intro x hx
    have hd : h≤|x-p| := le_of_not_gt (fun hsmall => hx (by
      have hs := abs_lt.mp hsmall
      exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩))
    exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hh).mpr (by simpa using hd)))

/-- Local finiteness on one fixed neighborhood is enough; singular continuous
    mass and atoms away from p do not contribute to the limit. -/
theorem flux_window_recovers_atom (μ : Measure ℝ) (p : ℝ) {R : ℝ} (hR : 0<R)
    (hfin : μ (Icc (p-R) (p+R))<⊤) (h : ℕ → ℝ) (hh : ∀ k, 0<h k)
    (ht : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, fluxAtomWindow p (h k) x ∂μ) atTop (𝓝 (μ.real {p})) := by
  let I := Icc (p-R) (p+R)
  let χ := ({p}:Set ℝ).indicator (fun _ : ℝ => (1:ℝ))
  have hχ : (∫ x, χ x ∂μ)=μ.real {p} := by
    rw [show χ=({p}:Set ℝ).indicator (fun _ : ℝ => (1:ℝ)) from rfl,
      integral_indicator (measurableSet_singleton p),setIntegral_const]; simp
  rw [←hχ]
  apply tendsto_integral_filter_of_dominated_convergence (I.indicator (fun _ : ℝ => (1:ℝ)))
  · exact Eventually.of_forall fun k => (flux_atom_window_test p (hh k)).1.aestronglyMeasurable
  · filter_upwards [ht.eventually_lt_const hR] with k hk
    apply Eventually.of_forall
    intro x
    by_cases hx : x∈I
    · rw [indicator_of_mem hx,Real.norm_eq_abs]
      change |max 0 (1-|x-p|/h k)|≤1
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (hh k).le))
    · rw [indicator_of_not_mem hx]
      have hd : h k ≤ |x-p| := le_of_not_gt (fun hs => hx (by
        have hd := abs_lt.mp (hs.trans hk)
        exact ⟨by linarith only [hd.1],by linarith only [hd.2]⟩))
      have hz : fluxAtomWindow p (h k) x=0 :=
        max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (hh k)).mpr (by simpa using hd)))
      simp [hz]
  · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const.mpr (Or.inr hfin))
  · apply Eventually.of_forall
    intro x
    by_cases hx : x=p
    · subst x
      simp [fluxAtomWindow,χ]
    · have hEq : ∀ᶠ k in atTop, (0:ℝ)=fluxAtomWindow p (h k) x := by
        filter_upwards [ht.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr hx))] with k hk
        exact (max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (hh k)).mpr (by simpa using hk.le)))).symm
      simpa [χ,hx] using (tendsto_const_nhds.congr' hEq : Tendsto (fun k => fluxAtomWindow p (h k) x) atTop (𝓝 0))

/-- Under vague convergence the inner limit tests one fixed window first. The
    resolution index after which it works is allowed to depend on the chosen width. -/
theorem flux_window_iterated_limit (μ : Measure ℝ) (ν : ℕ → Measure ℝ) (p : ℝ)
    {R : ℝ} (hR : 0<R) (hfin : μ (Icc (p-R) (p+R))<⊤)
    (h : ℕ → ℝ) (hh : ∀ k, 0<h k) (ht : Tendsto h atTop (𝓝 0))
    (hv : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      (∀ n, Integrable φ (ν n)) ∧ Tendsto (fun n => ∫ x, φ x ∂(ν n)) atTop (𝓝 (∫ x, φ x ∂μ))) :
    ∀ ε>0, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      |(∫ x, fluxAtomWindow p (h k) x ∂(ν n))-μ.real {p}|<ε := by
  intro ε hε
  have hhalf := half_pos hε
  have hs := flux_window_recovers_atom μ p hR hfin h hh ht
  filter_upwards [Metric.tendsto_nhds.mp hs _ hhalf] with k hk
  obtain ⟨hc,hsupp⟩ := flux_atom_window_test p (hh k)
  filter_upwards [Metric.tendsto_nhds.mp (hv _ hc hsupp).2 _ hhalf] with n hn
  rw [Real.dist_eq] at hk hn
  linarith only [hk,hn,abs_sub_le (∫ x, fluxAtomWindow p (h k) x ∂(ν n))
    (∫ x, fluxAtomWindow p (h k) x ∂μ) (μ.real {p})]

/-- There is an increasing diagonal which resolves each shrinking scale, even
    though taking the same index in the measure and scale is generally invalid. -/
theorem flux_window_resolving_diagonal (μ : Measure ℝ) (ν : ℕ → Measure ℝ) (p : ℝ)
    {R : ℝ} (hR : 0<R) (hfin : μ (Icc (p-R) (p+R))<⊤)
    (h : ℕ → ℝ) (hh : ∀ k, 0<h k) (ht : Tendsto h atTop (𝓝 0))
    (hv : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      (∀ n, Integrable φ (ν n)) ∧ Tendsto (fun n => ∫ x, φ x ∂(ν n)) atTop (𝓝 (∫ x, φ x ∂μ))) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun k => ∫ x, fluxAtomWindow p (h k) x ∂(ν (j k))) atTop (𝓝 (μ.real {p})) := by
  have hx (k : ℕ) := hv (fluxAtomWindow p (h k)) (flux_atom_window_test p (hh k)).1
    (flux_atom_window_test p (hh k)).2
  choose N hN using fun k => eventually_atTop.mp (Metric.tendsto_nhds.mp (hx k).2 _ (hh k))
  let j : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev+1) (N (k+1)))
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (j k)).trans_le (le_max_left _ _)
  have hjN (k : ℕ) : N k≤j k := by cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨j,hj,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hs := flux_window_recovers_atom μ p hR hfin h hh ht
  filter_upwards [Metric.tendsto_nhds.mp hs _ (half_pos hε), ht.eventually_lt_const (half_pos hε)] with k hk hsmall
  exact (dist_triangle _ (∫ x, fluxAtomWindow p (h k) x ∂μ) _).trans_lt
    (by linarith only [hN k (j k) (hjN k),hk,hsmall])

/-- An unresolved diagonal can miss 100 percent of the limiting atom, even
    for unit point masses and a fixed center. -/
theorem flux_window_unresolved_dirac (p : ℝ) (h : ℕ → ℝ) (hh : ∀ n, 0<h n)
    (ht : Tendsto h atTop (𝓝 0)) :
    (∀ φ : ℝ → ℝ, Continuous φ → Tendsto (fun n => ∫ x, φ x ∂Measure.dirac (p+2*h n))
      atTop (𝓝 (∫ x, φ x ∂Measure.dirac p))) ∧
    (∀ n, (∫ x, fluxAtomWindow p (h n) x ∂Measure.dirac (p+2*h n))=0) ∧
    (Measure.dirac p).real {p}=1 := by
  refine ⟨?_,?_,by simp [Measure.real]⟩
  · intro φ hφ
    simp only [integral_dirac]
    exact hφ.continuousAt.tendsto.comp (by simpa using (ht.const_mul 2).const_add p)
  · intro n
    rw [integral_dirac]
    dsimp [fluxAtomWindow]
    rw [add_sub_cancel_left,abs_of_pos (mul_pos (by norm_num) (hh n))]
    field_simp [(hh n).ne']

/-- Right-minus-left normal entropy defects on x=S(t,y). The same progress
    trace is used on both sides, and the orientation is sE-Q+kY. -/
theorem graph_two_entropy_defects (a b z k d prog : ℝ) :
    let s := a+k^2
    let F₁ := fun u v : ℝ => s*u^2/2-(u^3/3-v^2/2)+k*u*v
    let F₂ := fun u v Z : ℝ => s*(v^2/2+u^3/6)-
      (u^4/8-Z^2/2-Z*prog/2)+k*v*(u^2/2+Z+prog/2)
    F₁ (a-d) (b+k*d)-F₁ (a+d) (b-k*d)=(2*d)^3/12 ∧
    F₂ (a-d) (b+k*d) (z-k^2*d)-F₂ (a+d) (b-k*d) (z+k^2*d)=s*(2*d)^3/12 := by
  dsimp
  constructor <;> ring

/-- A flux increment with a common potential and matching mixed derivative. -/
theorem increment_potential_flux_divergence
    {wy wx dv dz : ℝ → ℝ} {y x w q v z u : ℝ}
    (hwy : HasDerivAt wy v y) (hwy0 : wy y = w)
    (hwx : HasDerivAt wx u x) (hwx0 : wx x = w)
    (hv : HasDerivAt dv q y) (hv0 : dv y = v)
    (hz : HasDerivAt dz q x) (hz0 : dz x = z) :
    deriv (fun t => wy t * dv t) y - deriv (fun t => wx t * dz t) x = v^2-u*z := by
  rw [(hwy.mul hv).deriv, (hwx.mul hz).deriv, hwy0, hwx0, hv0, hz0]
  ring

end TriplePointC

