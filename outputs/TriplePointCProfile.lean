import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Real.Sqrt

/-! The allowed tangent profiles of conjecture C. Physical coordinates on the
plane are (ξ,η), and the last coordinate of spacetime is the blow-up time.
The auxiliary chart time used to describe rays is a spatial coordinate. -/
namespace TriplePointC.Profile

open MeasureTheory
open scoped ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev State := ℝ × ℝ
abbrev SpaceTime := Plane × ℝ

def planeMeasure : Measure Plane := (volume : Measure ℝ).prod volume
def spaceTimeMeasure : Measure SpaceTime := planeMeasure.prod volume

private def dx (φ : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ φ z (1, 0)
private def dy (φ : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ φ z (0, 1)

/-- Distributional equations and quadratic entropy in the physical moving
coordinates. Testing div Q ≤ 0 gives the displayed nonnegative integral. -/
def WeakEntropy (c : Plane) (g : Plane → State) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ z, (((g z).1 ^ 2 / 2 - c.1 * (g z).1) * dx φ z +
      ((g z).2 - c.2 * (g z).1) * dy φ z) ∂planeMeasure) = 0 ∧
    (∫ z, ((g z).2 * dx φ z - (g z).1 * dy φ z) ∂planeMeasure) = 0 ∧
    ((∀ z, 0 ≤ φ z) →
      0 ≤ ∫ z, (((g z).1 ^ 3 / 3 - (g z).2 ^ 2 / 2 -
          c.1 * (g z).1 ^ 2 / 2) * dx φ z +
        ((g z).1 * (g z).2 - c.2 * (g z).1 ^ 2 / 2) * dy φ z) ∂planeMeasure)

/-- Put p=c_y/2, t=-ξ-pη, Y=eη with e=1 or -1. The normal to Y=b t
points from Y<b t to Y>b t. Both jump equations use the physical states.
The final strict inequality is the entropy-compressive orientation:
the entropy flux jump is n_x [u]^3/12. -/
def Shock (c : Plane) (e b : ℝ) (L R : State) : Prop :=
  let ny := e + b * (c.2 / 2)
  b * ((R.1 ^ 2 - L.1 ^ 2) / 2 - c.1 * (R.1 - L.1)) +
    ny * ((R.2 - L.2) - c.2 * (R.1 - L.1)) = 0 ∧
  b * (R.2 - L.2) - ny * (R.1 - L.1) = 0 ∧
  b * (R.1 - L.1) < 0

def sonicValue (c : Plane) : ℝ := c.1 + (c.2 / 2) ^ 2

/-- For the negative family the inverse speed is minus this root.
The inverse-slope comparison remains meaningful at a sonic end state. -/
def root (c : Plane) (q : State) : ℝ := Real.sqrt (sonicValue c - q.1)

/-- Positive-family centered simple wave. The inverse speed a=t/Y decreases
as the rays open; a=0 gives its continuous sonic edge. In the interior
dv/da=(p+e a)du/da. -/
def fanState (c : Plane) (e offset a : ℝ) : State :=
  let u := sonicValue c - a ^ 2
  (u, (c.2 / 2) * u - 2 * e * a ^ 3 / 3 + offset)

/-- All states, slopes and the additive fan constant are free. The labels
are existential: 1–2 and 2–3 are incoming, 1–4 is the other shock. -/
structure Configuration (c : Plane) where
  e : ℝ
  orientation : e = 1 ∨ e = -1
  q1 : State
  q2 : State
  q3 : State
  q4 : State
  b12 : ℝ
  b23 : ℝ
  b14 : ℝ
  a4 : ℝ
  a3 : ℝ
  offset : ℝ
  hyperbolic1 : q1.1 < sonicValue c
  hyperbolic2 : q2.1 < sonicValue c
  realBranch3 : q3.1 ≤ sonicValue c
  hyperbolic4 : q4.1 < sonicValue c
  distinct24 : q2 ≠ q4
  incomingOrder : b23 < b12
  outgoingOrder : b14 < 1 / a4
  fanEdge : 0 ≤ a3
  fanOpening : a3 < a4
  jump12 : Shock c e b12 q1 q2
  jump23 : Shock c e b23 q2 q3
  jump14 : Shock c e b14 q1 q4
  lax12 : b12 < 0 ∧ root c q2 < -(1 / b12) ∧ -(1 / b12) < root c q1
  lax23 : b23 < 0 ∧ root c q3 < -(1 / b23) ∧ -(1 / b23) < root c q2
  edge4 : fanState c e offset a4 = q4
  edge3 : fanState c e offset a3 = q3
  nonconstantFan : q4.1 ≠ q3.1

/-- The two strict half-plane orderings make the three rays and both fan
edges cyclically compatible. Representatives on rays have no effect in L¹. -/
def Configuration.value {c : Plane} (a : Configuration c) (z : Plane) : State :=
  let t := -z.1 - c.2 / 2 * z.2
  let Y := a.e * z.2
  if t < 0 then
    if Y < a.b12 * t then a.q1 else if Y < a.b23 * t then a.q2 else a.q3
  else if t = 0 then
    if Y < 0 then a.q1 else a.q3
  else if Y < a.b14 * t then a.q1
  else if a.a4 * Y ≤ t then a.q4
  else if a.a3 * Y < t then fanState c a.e a.offset (t / Y)
  else a.q3

/-- Physical velocity tangents in the sense of conjecture C. Both scalings
and null sets refer to Lebesgue measure. The stationary spatial representative
realizes the angular configuration and solves the homogeneous equations. -/
def Allowed (c : ℝ × ℝ) (G : ((ℝ × ℝ) × ℝ) → ℝ × ℝ) : Prop :=
  ∃ (a : Configuration c) (g : Plane → State),
    AEMeasurable g planeMeasure ∧
    (∀ K : Set Plane, IsCompact K → ∃ M : ℝ,
      ∀ᵐ z ∂planeMeasure, z ∈ K → ‖g z‖ ≤ M) ∧
    (∀ r : ℝ, 0 < r → ∀ᵐ z ∂planeMeasure, g (r * z.1, r * z.2) = g z) ∧
    (∀ᵐ z ∂planeMeasure, g z = a.value z) ∧
    (∀ᵐ p ∂spaceTimeMeasure, G p = g p.1) ∧
    WeakEntropy c g

end
end TriplePointC.Profile
