import TriplePointCMomentCompactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace TriplePointC
open MeasureTheory Set Filter
open scoped Topology ContDiff

/-- Right-anchored longitudinal primitive of the transverse velocity. -/
def transverseRightPrimitive (v : ℝ → ℝ) (b x : ℝ) : ℝ := ∫ z in x..b, v z

theorem transverse_right_primitive_deriv (v : ℝ → ℝ) (hv : Continuous v) (b x : ℝ) :
    HasDerivAt (transverseRightPrimitive v b) (-v x) x := by
  have he : transverseRightPrimitive v b=(fun z => -(∫ t in b..z, v t)) :=
    funext fun z => by rw [transverseRightPrimitive,intervalIntegral.integral_symm b z]
  rw [he]
  exact (hv.integral_hasStrictDerivAt b x).hasDerivAt.neg

/-- The identity uses actual slice derivatives of P and K, with matching values
    at the spacetime point. The longitudinal slice K is the actual row integral. -/
theorem potential_transverse_balance (v Pt Py Ky : ℝ → ℝ) (hv : Continuous v)
    (b x y t P A H a ky : ℝ)
    (hPt : HasDerivAt Pt (A-H+ky) t) (hPy : HasDerivAt Py (v x-a) y)
    (hKy : HasDerivAt Ky ky y) (ht : Pt t=P) (hy : Py y=P)
    (hk : Ky y=transverseRightPrimitive v b x) :
    deriv (fun τ => (Pt τ)^2/2) t =
      P*(A-H)+deriv (fun η => Py η*Ky η) y+
      deriv (fun ξ => (transverseRightPrimitive v b ξ)^2/2) x+a*Ky y := by
  rw [((hPt.pow 2).div_const 2).deriv,(hPy.mul hKy).deriv,
    (((transverse_right_primitive_deriv v hv b x).pow 2).div_const 2).deriv,ht,hy,hk]
  ring

/-- The exact weighted identity retains the unanchored left boundary term. -/
theorem transverse_anchored_energy (v χ dχ : ℝ → ℝ) (a b : ℝ) (hv : Continuous v)
    (hd : ∀ x, HasDerivAt χ (dχ x) x) (hc : Continuous dχ) :
    (∫ x in a..b, χ x*(2*v x*transverseRightPrimitive v b x)) =
    χ a*(transverseRightPrimitive v b a)^2 + ∫ x in a..b, dχ x*(transverseRightPrimitive v b x)^2 := by
  let K := transverseRightPrimitive v b
  have hK (x : ℝ) : HasDerivAt K (-v x) x := transverse_right_primitive_deriv v hv b x
  have hKc : Continuous K := continuous_iff_continuousAt.mpr fun x => (hK x).continuousAt
  have hχ : Continuous χ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h₁ : IntervalIntegrable (fun x => dχ x*(K x)^2) volume a b := (hc.mul (hKc.pow 2)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => χ x*(2*v x*K x)) volume a b :=
    (hχ.mul ((continuous_const.mul hv).mul hKc)).intervalIntegrable _ _
  have hdr (x : ℝ) : HasDerivAt (fun z => χ z*(K z)^2)
      (dχ x*(K x)^2-χ x*(2*v x*K x)) x := by
    convert (hd x).mul ((hK x).pow 2) using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdr x) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂] at he
  have hzero : K b=0 := by simp [K,transverseRightPrimitive]
  rw [hzero] at he
  change (∫ x in a..b, χ x*(2*v x*K x)) = χ a*(K a)^2+∫ x in a..b, dχ x*(K x)^2
  linarith only [he]

/-- A distributionally x-constant defect is detected by one normalized anchor.
    Both tests vanish outside the open interval (a,b), whose closure is inside
    the physical domain. The antiderivative of the mean-zero difference is
    constructed as a smooth test supported in the compact interval [a,b]. -/
theorem anchored_defect_test {μ : Measure ℝ} {a b : ℝ}
    (φ ζ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hζ : ContDiff ℝ ∞ ζ)
    (sφ : ∀ x∉Ioo a b, φ x=0) (sζ : ∀ x∉Ioo a b, ζ x=0)
    (iφ : Integrable φ μ) (iζ : Integrable ζ μ)
    (hz : (∫ x in a..b, ζ x)=1)
    (hd : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → (∀ x∉Icc a b, F x=0) → (∫ x, deriv F x ∂μ)=0) :
    (∫ x, φ x ∂μ)=(∫ x in a..b, φ x)*(∫ x, ζ x ∂μ) := by
  let c := ∫ x in a..b, φ x
  let g := fun x => φ x-c*ζ x
  let F := fun x => ∫ t in a..x, g t
  have hg : ContDiff ℝ ∞ g := hφ.sub (contDiff_const.mul hζ)
  have hF (x : ℝ) : HasDerivAt F (g x) x := (hg.continuous.integral_hasStrictDerivAt a x).hasDerivAt
  have hder : deriv F=g := funext fun x => (hF x).deriv
  have hf : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hF x).differentiableAt,hder ▸ hg⟩
  have htotal : (∫ x in a..b, g x)=0 := by
    dsimp [g]
    rw [intervalIntegral.integral_sub (hφ.continuous.intervalIntegrable _ _)
      ((continuous_const.mul hζ.continuous).intervalIntegrable _ _),intervalIntegral.integral_const_mul,hz]
    simp [c]
  have hzero {s t : ℝ} (hh : ∀ x∈uIcc s t, x∉Ioo a b) : (∫ x in s..t, g x)=0 := by
    calc
      _ = ∫ _ : ℝ in s..t, (0:ℝ) := intervalIntegral.integral_congr (fun x hx => by simp [g,sφ x (hh x hx),sζ x (hh x hx)])
      _ = 0 := by simp
  have hs : ∀ x∉Icc a b, F x=0 := by
    intro x hx
    rcases lt_or_ge x a with h|h
    · apply hzero
      rw [uIcc_of_ge h.le]
      exact fun _ hy hbad => (not_lt_of_ge hy.2) hbad.1
    · have hb : b<x := lt_of_not_ge fun hb => hx ⟨h,hb⟩
      change (∫ t in a..x, g t)=0
      rw [←intervalIntegral.integral_add_adjacent_intervals (hg.continuous.intervalIntegrable a b)
        (hg.continuous.intervalIntegrable b x),htotal,zero_add]
      apply hzero
      rw [uIcc_of_le hb.le]
      exact fun _ hy hbad => (not_lt_of_ge hy.1) hbad.2
  have hpair := hd F hf hs
  rw [hder] at hpair
  change (∫ x, φ x-c*ζ x ∂μ)=0 at hpair
  rw [integral_sub iφ (iζ.const_mul c),integral_const_mul] at hpair
  exact sub_eq_zero.mp hpair

/-- The scalar square defect vanishes strongly in L² as soon as the square
    moments converge and weak convergence is tested against the limit. -/
theorem anchored_scalar_l2_from_moments {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (k : α → ℝ) (hk : MemLp k 2 μ)
    (hf : ∀ᶠ n in atTop, MemLp (f n) 2 μ)
    (hs : Tendsto (fun n => ∫ z, (f n z)^2 ∂μ) atTop (𝓝 (∫ z, (k z)^2 ∂μ)))
    (hw : Tendsto (fun n => ∫ z, f n z*k z ∂μ) atTop (𝓝 (∫ z, (k z)^2 ∂μ))) :
    Tendsto (fun n => ∫ z, (f n z-k z)^2 ∂μ) atTop (𝓝 0) := by
  have h := (hs.sub (hw.const_mul 2)).add_const (∫ z, (k z)^2 ∂μ)
  rw [show (∫ z, (k z)^2 ∂μ)-2*(∫ z, (k z)^2 ∂μ)+(∫ z, (k z)^2 ∂μ)=0 by ring] at h
  apply h.congr'
  filter_upwards [hf] with n hn
  have hz : MemLp (fun _ : α => (0:ℝ)) 2 μ := by simp
  have hpol := velocity_second_moment_difference (f := fun z => (f n z,0))
    (g := fun z => (k z,0)) ⟨hn,hz⟩ ⟨hk,hz⟩
  simpa [velocitySqEnergy,velocityPairProduct] using hpol.symm

/-- Both square-root error terms are absorbed, with explicit constants
    independent of the regularization scale and the increment. -/
theorem anchored_young_two_errors {X h ν c A B D : ℝ} (hc : 0<c)
    (hX : 0≤X) (hh : 0≤h) (hν : 0≤ν)
    (hest : c*X ≤ A*h+B*Real.sqrt h*Real.sqrt X+D*Real.sqrt ν*Real.sqrt X) :
    X≤2*((c*A+B^2)*h+D^2*ν)/c^2 := by
  have young (b s : ℝ) (hs : 0≤s) :
      4*c*(b*Real.sqrt s*Real.sqrt X) ≤ c^2*X+4*b^2*s := by
    calc
      _ ≤ (c*Real.sqrt X)^2+(2*b*Real.sqrt s)^2 := by
        nlinarith only [sq_nonneg (c*Real.sqrt X-2*b*Real.sqrt s)]
      _ = _ := by simp only [mul_pow,Real.sq_sqrt hX,Real.sq_sqrt hs]; ring
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hest hc.le,young B h hh,young D ν hν]

end TriplePointC

