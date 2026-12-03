import TriplePointCModel
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace TriplePointC
open MeasureTheory Set

/-- Entropy jump after eliminating the midpoint times the momentum jump. -/
def chordEntropyGap (f Q : ℝ → ℝ) (a b : ℝ) :=
  Q b-Q a-(a+b)/2*(f b-f a)

/-- Cofactor expansion in time, longitudinal, transverse order.
    Both frame speeds and the two transverse velocities cancel. -/
theorem chord_flux_determinant (f Q : ℝ → ℝ) (a b v V cx cy : ℝ) :
    let du := b-a
    let dv := V-v
    let de := (b^2-a^2)/2
    let Jx := f b-f a-cx*du
    let Jy := dv-cy*du
    let Ex := Q b-Q a-(V^2-v^2)/2-cx*de
    let Ey := b*V-a*v-cy*de;
    -dv*(du*Ey-Jy*de)-du*(du*Ex-Jx*de) =
      -(b-a)^2*chordEntropyGap f Q a b := by
  dsimp [chordEntropyGap]
  ring

/-- For the entropy pair Q'=x f', the oriented chord area is the entropy
    jump remainder. Flux regularity is needed only on the closed interval. -/
theorem chord_entropy_integral (f Q fp : ℝ → ℝ) (a b k c : ℝ)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (fp x) x)
    (hQ : ∀ x ∈ uIcc a b, HasDerivAt Q (x*fp x) x)
    (ha : f a=k*a+c) (hb : f b=k*b+c) :
    (∫ x in a..b, k*x+c-f x) = chordEntropyGap f Q a b := by
  let F := fun x : ℝ => k*x^2/2+c*x-x*f x+Q x
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt F (k*x+c-f x) x := by
    have h := (((((hasDerivAt_id x).pow 2).const_mul k).div_const 2).add
      ((hasDerivAt_id x).const_mul c)).sub ((hasDerivAt_id x).mul (hf x hx))
    convert h.add (hQ x hx) using 1
    dsimp [F]
    ring
  have hi : ContinuousOn (fun x => k*x+c-f x) (uIcc a b) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.sub
      (HasDerivAt.continuousOn hf)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  dsimp [F,chordEntropyGap]
  rw [ha,hb]
  ring

/-- Strictly positive gap to the chord implies a nonzero determinant for
    every pair of different endpoints, including nonquadratic cutoff fluxes. -/
theorem strict_chord_entropy (f Q fp : ℝ → ℝ) (a b k c : ℝ) (hab : a<b)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (fp x) x)
    (hQ : ∀ x ∈ uIcc a b, HasDerivAt Q (x*fp x) x)
    (ha : f a=k*a+c) (hb : f b=k*b+c)
    (hc : ∀ x ∈ Ioo a b, f x<k*x+c) :
    -(b-a)^2*chordEntropyGap f Q a b<0 := by
  rw [← chord_entropy_integral f Q fp a b k c hf hQ ha hb]
  have hi : ContinuousOn (fun x => k*x+c-f x) (uIcc a b) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.sub
      (HasDerivAt.continuousOn hf)
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (sub_pos.mpr hab)))
    (intervalIntegral.intervalIntegral_pos_of_pos_on hi.intervalIntegrable
      (fun x hx => sub_pos.mpr (hc x hx)) hab)

/-- Two longitudinal states a=m-d and b=m+d. R and S are the spatial
    components of entropy minus m times momentum plus l times the curl.
    Expand Cov(u,R)+Cov(v,S) from the transverse conditional second moments. -/
theorem two_state_entropy_covariance (p m d L H Vl Vh l Fl Fh Ql Qh : ℝ) :
    let r := 1-p
    let a := m-d
    let b := m+d
    let Sl := Vl+L^2
    let Sh := Vh+H^2
    let Rl := Ql-m*Fl-Sl/2+l*L
    let Rh := Qh-m*Fh-Sh/2+l*H
    let covU := r*a*Rl+p*b*Rh-(r*a+p*b)*(r*Rl+p*Rh)
    let covV := r*((a-m)*Sl-l*a*L)+p*((b-m)*Sh-l*b*H)-
      (r*L+p*H)*(r*((a-m)*L-l*a)+p*((b-m)*H-l*b))
    covU+covV = (Qh-Ql-m*(Fh-Fl))*(2*d)*p*r+d*(p^2*Vh-r^2*Vl) := by
  dsimp
  ring

/-- In the quadratic region, cancellation of the entropy covariance requires
    a precisely quantified excess of transverse variance at the lower state. -/
theorem quadratic_variance_balance (p m d Vl Vh : ℝ) (hd : d ≠ 0)
    (hz : chordEntropyGap (fun x => x^2/2) (fun x => x^3/3) (m-d) (m+d) *
      (2*d)*p*(1-p)+d*(p^2*Vh-(1-p)^2*Vl)=0) :
    (1-p)^2*Vl-p^2*Vh=4*d^3/3*p*(1-p) := by
  unfold chordEntropyGap at hz
  have hprod : d*((1-p)^2*Vl-p^2*Vh-4*d^3/3*p*(1-p))=0 := by
    linear_combination -hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hd)

end TriplePointC
