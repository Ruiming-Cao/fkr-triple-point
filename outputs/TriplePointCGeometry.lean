import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-! Local spacetime geometry of the reaction-layer encounter in Conjecture C. -/
namespace TriplePointC.Geometry

open Set MeasureTheory

abbrev Space := ℝ × ℝ
abbrev Point := Space × ℝ
abbrev ChartPoint := ℝ × ℝ

/-- A closed half-chart. Its first parameter is distance in parameter space
from the common edge, and its second parameter is physical time. -/
def patchBox (t a : ℝ) : Set ChartPoint :=
  Set.Icc 0 a ×ˢ Set.Icc (t-a) (t+a)

def openFace (t a : ℝ) : Set ChartPoint :=
  Set.Ioo 0 a ×ˢ Set.Ioo (t-a) (t+a)

def lifted (F : ChartPoint → Space) (q : ChartPoint) : Point :=
  (F q, q.2)

def sheetImage (F : ChartPoint → Space) (t a : ℝ) : Set Point :=
  lifted F '' patchBox t a

/-- Finite piecewise C¹ on a closed parameter rectangle. Every patch is the
closure of its interior. Each chart extends C¹ across the boundary of its
patch. The possible internal seams lie on finitely many C¹ arcs. -/
def PiecewiseChart (F : ChartPoint → Space) (t a : ℝ) : Prop :=
  ContinuousOn F (patchBox t a) ∧
  ∃ (n : ℕ) (K : Fin n → Set ChartPoint),
    (∀ i, K i = closure (interior (K i))) ∧
    (⋃ i, K i) = patchBox t a ∧
    (∀ i, ∃ (O : Set ChartPoint) (g : ChartPoint → Space),
      IsOpen O ∧ K i ⊆ O ∧ ContDiffOn ℝ 1 g O ∧ Set.EqOn F g (K i)) ∧
    ∃ (m : ℕ) (arc : Fin m → ℝ → ChartPoint),
      (∀ j, ContDiffOn ℝ 1 (arc j) (Set.Icc 0 1)) ∧
      (∀ q ∈ openFace t a, (∀ i, q ∉ interior (K i)) →
        ∃ j, q ∈ arc j '' Set.Icc 0 1)

def yt (p : Point) : ChartPoint := (p.1.2, p.2)

/-- A regular germ, with positive normal oriented toward increasing x.
Its speed and slope enter the spacetime jump conditions. -/
def GraphGerm (S : Set Point) (p : Point) (f : ChartPoint → ℝ) : Prop :=
  p ∈ S ∧ p.1.1 = f (yt p) ∧
  ∃ (O : Set Point) (D : Set ChartPoint),
    IsOpen O ∧ p ∈ O ∧ IsOpen D ∧ yt p ∈ D ∧
    (∀ q ∈ O, yt q ∈ D) ∧ ContDiffOn ℝ 1 f D ∧
    ∀ q ∈ O, (q ∈ S ↔ q.1.1 = f (yt q))

/-- One-sided strong averaged trace. The normalization r³ is proportional
to the spacetime ball volume. Integrability is explicit, so that Lean's
totalized integral cannot vanish merely because the field is nonintegrable. -/
def SideTrace (u v prog : Point → ℝ) (p : Point) (side : Set Point)
    (U V L : ℝ) : Prop :=
  let err := fun q => |u q-U| + |v q-V| + |prog q-L|
  (∃ r : ℝ, 0 < r ∧ IntegrableOn err (Metric.ball p r ∩ side)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ r : ℝ, 0 < r → r < ρ →
      (∫ q in Metric.ball p r ∩ side, err q) ≤ ε*r^3

/-- On x=f(y,t), [prog]=0 follows the spatial progress balance. The two
other RH identities use the x-increasing normal (-f_t,1,-f_y) in (t,x,y).
The strict u drop provides nonzero strength and physical compression. -/
def CompressiveTraces (u v prog : Point → ℝ) (p : Point)
    (f : ChartPoint → ℝ) : Prop :=
  let fy := fderiv ℝ f (yt p) (1,0)
  let ft := fderiv ℝ f (yt p) (0,1)
  ∃ ul vl ur vr l : ℝ,
    SideTrace u v prog p {q | q.1.1 < f (yt q)} ul vl l ∧
    SideTrace u v prog p {q | f (yt q) < q.1.1} ur vr l ∧
    ur < ul ∧ vr-vl = -fy*(ur-ul) ∧
    ft*(ur-ul) = (ur^2-ul^2)/2 - fy*(vr-vl)

/-- Compactness of the parameter box and injectivity of the continuous
lift give an embedded patch. All regular germs, including any smooth
continuations through artificial subdivision seams, must carry the jump. -/
def ShockSheet (u v prog : Point → ℝ) (F : ChartPoint → Space) (t a : ℝ) : Prop :=
  PiecewiseChart F t a ∧ Set.InjOn (lifted F) (patchBox t a) ∧
  (∃ (n : ℕ) (arc : Fin n → ℝ → ChartPoint),
    (∀ j, ContDiffOn ℝ 1 (arc j) (Set.Icc 0 1)) ∧
    ∀ q ∈ openFace t a, (∀ j, q ∉ arc j '' Set.Icc 0 1) →
      ∃ f, GraphGerm (sheetImage F t a) (lifted F q) f) ∧
  ∀ q ∈ openFace t a, ∀ f, GraphGerm (sheetImage F t a) (lifted F q) f →
    CompressiveTraces u v prog (lifted F q) f

def cylinder (T : ℝ) : Set Point :=
  {q | 0 < q.1.2 ∧ q.1.2 < 20 ∧ 0 < q.2 ∧ q.2 < T}

/-- The surrounding flow is the input; all sheets, edge and traces are
witnesses for this flow. A closed subinterval of the time-parametrized
edge suffices locally. The rate is supplied by the physical model. -/
def Encounter (rate : ℝ → ℝ → ℝ) (u v prog : Point → ℝ)
    (T : ℝ) (p : Point) (c : Space) : Prop :=
  p ∈ cylinder T ∧
  (∃ (N : Set Point) (δ : ℝ), IsOpen N ∧ p ∈ N ∧ N ⊆ cylinder T ∧ 0 < δ ∧
    ∀ᵐ q ∂(volume.restrict N),
      δ ≤ prog q ∧ prog q ≤ 1-δ ∧ 0 < rate (u q) (prog q)) ∧
  ∃ (a : ℝ) (γ : ℝ → Space) (F G : ChartPoint → Space),
    0 < a ∧ ContinuousOn γ (Set.Icc (p.2-a) (p.2+a)) ∧
    γ p.2 = p.1 ∧ HasDerivAt γ c p.2 ∧
    ShockSheet u v prog F p.2 a ∧ ShockSheet u v prog G p.2 a ∧
    sheetImage F p.2 a ⊆ cylinder T ∧ sheetImage G p.2 a ⊆ cylinder T ∧
    (∀ t ∈ Set.Icc (p.2-a) (p.2+a), F (0,t) = γ t ∧ G (0,t) = γ t) ∧
    sheetImage F p.2 a ≠ sheetImage G p.2 a ∧
    sheetImage F p.2 a ∩ sheetImage G p.2 a =
      (fun t => (γ t,t)) '' Set.Icc (p.2-a) (p.2+a)

end TriplePointC.Geometry
