import TriplePointC
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TriplePointC.ThinFiber
open Set
noncomputable section

def entropyFlux (c u : ℝ) : ℝ := u^3/3 - c*u^2/2

theorem flux_on_energy_level {c u d : ℝ} (he : (u-c)^2=d^2) :
    entropyFlux c u = (d^2/3)*u + c*d^2/6-c^3/6 := by
  unfold entropyFlux
  linear_combination (u/3+c/6)*he

theorem two_roots {u c d : ℝ} (he : (u-c)^2=d^2) :
    u=c+d ∨ u=c-d := by
  have h : (u-(c+d))*(u-(c-d))=0 := by linarith only [show (u-(c+d))*(u-(c-d))=(u-c)^2-d^2 by ring, he]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- After choosing the monotone entropy-flux representative, every
    nonconstant longitudinal fiber is a single compression, up to its value
    at the interface. No regularity in the other two coordinates is assumed. -/
theorem classify_fiber (U : ℝ → ℝ) (c d : ℝ) (hd : 0 < d)
    (he : ∀ x, (U x-c)^2=d^2)
    (hq : Antitone (fun x => entropyFlux c (U x))) :
    (∀ x, U x=c+d) ∨ (∀ x, U x=c-d) ∨
      ∃ z : ℝ, (∀ x < z, U x=c+d) ∧ (∀ x > z, U x=c-d) := by
  have hm : Antitone U := by
    intro a b hab
    have hh := hq hab
    change entropyFlux c (U b) ≤ entropyFlux c (U a) at hh
    rw [flux_on_energy_level (he a), flux_on_energy_level (he b)] at hh
    have hp : 0 < d^2/3 := by positivity
    exact (mul_le_mul_left hp).mp (by linarith only [hh])
  by_cases hall : ∀ x, U x=c+d
  · exact Or.inl hall
  by_cases hlow : ∀ x, U x=c-d
  · exact Or.inr (Or.inl hlow)
  push_neg at hall hlow
  obtain ⟨a,ha⟩ := hlow
  obtain ⟨b,hb⟩ := hall
  have hhi := (two_roots (he a)).resolve_right ha
  have hlo := (two_roots (he b)).resolve_left hb
  let H : Set ℝ := {x | U x=c+d}
  have hn : H.Nonempty := ⟨a,hhi⟩
  have hB : BddAbove H := by
    refine ⟨b, ?_⟩
    intro x hx
    change U x=c+d at hx
    by_contra! h
    have ho := hm h.le
    linarith
  refine Or.inr (Or.inr ⟨sSup H, ?_, ?_⟩)
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := exists_lt_of_lt_csSup hn hx
    change U z=c+d at hz
    have ho := hm hxz.le
    exact (two_roots (he x)).resolve_right (by intro h; linarith)
  · intro x hx
    exact (two_roots (he x)).resolve_left (fun h => (not_le_of_gt hx) (le_csSup hB (show x ∈ H from h)))

open MeasureTheory

/-- Tested moving-frame momentum after eliminating the progress derivative.
    The additional integrability condition makes the subtraction of the
    two weak integrals explicit. -/
theorem selected_comoving_test {W : Flow} {d : Data} {T : ℝ} (hW : IsSelected d T W)
    (c : ℝ) (φ : Point → ℝ) (hφ : TestOn (cylinder T) φ)
    (hchem : IntegrableOn (fun p => W.progress p*dx φ p-rate (W.u p) (W.progress p)*φ p)
      (cylinder T)) :
    (∫ p in cylinder T, ((W.u p)^2-2*c*W.u p)*dx φ p +
      2*W.u p*(dt φ p+c*dx φ p)+2*W.v p*dy φ p+rate (W.u p) (W.progress p)*φ p) = 0 := by
  have hm : Momentum T 0 W := hW.1.2.2.2.1
  have hc : SpatialConstraints T W := hW.1.2.2.2.2.1
  have ht : TestOn {p : Point | p.2 ∈ Ioo 0 T} φ :=
    ⟨hφ.1,hφ.2.1,fun p hp => (hφ.2.2 hp).2⟩
  obtain ⟨h₁,h₂,h₃,_,h⟩ := hm φ ht
  simp only [zero_mul,mul_zero,add_zero] at h
  let A := fun p : Point => W.u p*dt φ p+((W.u p)^2+W.progress p)/2*dx φ p+W.v p*dy φ p
  let B := fun p : Point => W.progress p*dx φ p-rate (W.u p) (W.progress p)*φ p
  have hA : IntegrableOn A (cylinder T) := (h₁.add h₂).add h₃
  change (∫ p in cylinder T, A p)=0 at h
  have hB : (∫ p in cylinder T, B p)=0 := (hc φ hφ).2
  calc
    _ = ∫ p in cylinder T, 2*A p-B p := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp [A,B]
      ring
    _ = 0 := by
      rw [integral_sub (hA.const_mul 2) hchem, integral_const_mul, h, hB]
      ring

/-- Budget and front position for the two planar comparisons of a family
    of original viscous solutions with a uniform velocity bound of five. -/
theorem bounded_family_front {t d x u z k : ℝ} (ht : t ≤ 1/14)
    (hd : 437/1000 ≤ d) (hx : -150343/100000+(5/4)*t ≤ x)
    (hu : u ≤ 5) (hz : z ≤ 21/10) (hk : |k| ≤ 3) :
    (2*u+z)/3 + k^2 + 1/5 < 53/4 ∧ -(21/20)+(53/4)*t-3*d < x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hk
  have hk2 : k^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 3+k by linarith)]
  constructor <;> linarith

end
end TriplePointC.ThinFiber
