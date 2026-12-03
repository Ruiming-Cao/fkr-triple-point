import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-! Model and solution class for the target conjecture. The fields are representatives
on ambient Euclidean space. Equations, bounds, limits and boundary conditions on
positive times are interpreted through integrals or almost-everywhere statements. -/

namespace TriplePointC
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

abbrev Space := ℝ × ℝ
abbrev Point := Space × ℝ
abbrev Vel := ℝ × ℝ

structure Flow where
  u : Point → ℝ
  v : Point → ℝ
  progress : Point → ℝ

def channel : Set Space := {s | 0 < s.2 ∧ s.2 < 20}
def cylinder (T : ℝ) : Set Point := channel ×ˢ Ioo 0 T

def dx (f : Point → ℝ) (p : Point) : ℝ := deriv (fun x => f ((x,p.1.2),p.2)) p.1.1
def dy (f : Point → ℝ) (p : Point) : ℝ := deriv (fun y => f ((p.1.1,y),p.2)) p.1.2
def dt (f : Point → ℝ) (p : Point) : ℝ := deriv (fun t => f (p.1,t)) p.2
def sx (f : Space → ℝ) (p : Space) : ℝ := deriv (fun x => f (x,p.2)) p.1
def sy (f : Space → ℝ) (p : Space) : ℝ := deriv (fun y => f (p.1,y)) p.2

def heatRelease : ℝ := 12/5
def activation : ℝ := 25/18
def temperature (u l : ℝ) : ℝ := Real.sqrt heatRelease*u + heatRelease*l
def zndH (l : ℝ) : ℝ := 1 + Real.sqrt (1-l)
def rateConstant : ℝ :=
  ∫ l in (0:ℝ)..(1/2:ℝ), Real.exp (-activation*temperature (zndH l) l)/(1-l)
def rate (u l : ℝ) : ℝ :=
  if 1 ≤ temperature u l then rateConstant*(1-l)*Real.exp (activation*temperature u l) else 0

structure Data where
  seed : Space → ℝ
  planarProgress : ℝ → ℝ
  initialProgress : Space → ℝ

def planarU (d : Data) (x : ℝ) : ℝ := if x < 0 then zndH (d.planarProgress x) else 0
def initialU (d : Data) (s : Space) : ℝ := planarU d s.1 + sx d.seed s
def initialV (d : Data) (s : Space) : ℝ := sy d.seed s

/-- The absolutely continuous row equation, including its upstream normalization.
    The integral formulation also fixes the meaning across a switching point. -/
def ProgressRows (u l : Space → ℝ) : Prop :=
  AEMeasurable l (volume.restrict channel) ∧
  ∀ᵐ y : ℝ ∂volume.restrict (Ioo 0 20),
    (∀ x, l (x,y) ∈ Icc 0 1) ∧ Tendsto (fun x => l (x,y)) atTop (𝓝 0) ∧
    ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun x => rate (u (x,y)) (l (x,y))) volume a b ∧
      l (a,y)-l (b,y) = ∫ x in a..b, rate (u (x,y)) (l (x,y))

def IsData (d : Data) : Prop :=
  ContDiff ℝ ∞ d.seed ∧ HasCompactSupport d.seed ∧
  tsupport d.seed ⊆ {s : Space | s.1 < 0 ∧ s ∈ channel} ∧
  (∃ s ∈ channel, sy (sx d.seed) s ≠ 0) ∧
  (∃ M : ℝ, M < 1/2 ∧ ∀ s, |sx d.seed s| ≤ M) ∧
  (∀ x ≥ 0, d.planarProgress x = 0) ∧ Tendsto d.planarProgress (𝓝[<] 0) (𝓝 0) ∧
  (∀ x < 0, d.planarProgress x ∈ Icc 0 1 ∧ HasDerivAt d.planarProgress
     (-rate (zndH (d.planarProgress x)) (d.planarProgress x)) x) ∧
  ProgressRows (initialU d) d.initialProgress

def heatKernel (ν x : ℝ) : ℝ := Real.exp (-(x^2)/(4*ν))/Real.sqrt (4*Real.pi*ν)
def heatRow (ν : ℝ) (u : Space → ℝ) (s : Space) : ℝ :=
  ∫ z : ℝ, heatKernel ν (s.1-z)*u (z,s.2)

def TestOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- At the walls the normal momentum flux is v. Allowing tests to meet either
    wall in the conservative momentum equation enforces its zero weak trace. -/
def Momentum (T ν : ℝ) (W : Flow) : Prop :=
  ∀ φ : Point → ℝ, TestOn {p : Point | p.2 ∈ Ioo 0 T} φ →
    IntegrableOn (fun p => W.u p*dt φ p) (cylinder T) ∧
    IntegrableOn (fun p => ((W.u p)^2+W.progress p)/2*dx φ p) (cylinder T) ∧
    IntegrableOn (fun p => W.v p*dy φ p) (cylinder T) ∧
    IntegrableOn (fun p => ν*W.u p*dx (dx φ) p) (cylinder T) ∧
    (∫ p in cylinder T, W.u p*dt φ p+((W.u p)^2+W.progress p)/2*dx φ p+
        W.v p*dy φ p+ν*W.u p*dx (dx φ) p) = 0

def SpatialConstraints (T : ℝ) (W : Flow) : Prop :=
  ∀ φ : Point → ℝ, TestOn (cylinder T) φ →
    (∫ p in cylinder T, W.v p*dx φ p-W.u p*dy φ p) = 0 ∧
    (∫ p in cylinder T, W.progress p*dx φ p-rate (W.u p) (W.progress p)*φ p) = 0

def BoundedFlow (T : ℝ) (W : Flow) : Prop :=
  AEMeasurable W.u (volume.restrict (cylinder T)) ∧
  AEMeasurable W.v (volume.restrict (cylinder T)) ∧
  AEMeasurable W.progress (volume.restrict (cylinder T)) ∧
  (∃ M : ℝ, ∀ᵐ p ∂volume.restrict (cylinder T),
    |W.u p|+|W.v p| ≤ M ∧ W.progress p ∈ Icc 0 1)

/-- The inviscid solution class requires a local essential velocity bound
    on each compact subset and the progress range on the whole cylinder. -/
def LocallyBoundedFlow (T : ℝ) (W : Flow) : Prop :=
  AEMeasurable W.u (volume.restrict (cylinder T)) ∧
  AEMeasurable W.v (volume.restrict (cylinder T)) ∧
  AEMeasurable W.progress (volume.restrict (cylinder T)) ∧
  (∀ᵐ p ∂volume.restrict (cylinder T), W.progress p ∈ Icc 0 1) ∧
  ∀ K : Set Point, IsCompact K → K ⊆ cylinder T → ∃ M : ℝ,
    ∀ᵐ p ∂volume.restrict K, |W.u p|+|W.v p| ≤ M

/-- Upstream rest is the essential longitudinal limit on almost every
    transverse/time row; no rate of convergence is prescribed. -/
def Upstream (T : ℝ) (W : Flow) : Prop :=
  ∀ᵐ yt : ℝ × ℝ ∂volume.restrict (Ioo 0 20 ×ˢ Ioo 0 T),
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᵐ x : ℝ, A ≤ x →
      |W.u ((x,yt.1),yt.2)|+|W.v ((x,yt.1),yt.2)|+|W.progress ((x,yt.1),yt.2)| ≤ ε

/-- Essential right limit in local spatial L¹. Integrability of each tested
    difference is required at almost every time in the right neighborhood. -/
def InitialTrace (f : Point → ℝ) (f₀ : Space → ℝ) : Prop :=
  ∀ K : Set Space, IsCompact K → K ⊆ channel →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 δ),
      IntegrableOn (fun s => |f (s,t)-f₀ s|) K ∧ (∫ s in K, |f (s,t)-f₀ s|) < ε

def entropyTest (W : Flow) (φ : Point → ℝ) (p : Point) : ℝ :=
  (W.u p)^2/2*dt φ p+((W.u p)^3/3-(W.v p)^2/2)*dx φ p+
    W.u p*W.v p*dy φ p+W.u p*rate (W.u p) (W.progress p)*φ p/2

def EntropyInequality (T : ℝ) (W : Flow) : Prop :=
  ∀ φ : Point → ℝ, TestOn (cylinder T) φ → (∀ p, 0 ≤ φ p) →
    0 ≤ ∫ p in cylinder T, entropyTest W φ p

def ViscousDissipation (T ν : ℝ) (W : Flow) : Prop :=
  ∃ g : Point → ℝ, AEMeasurable g (volume.restrict (cylinder T)) ∧
    (∀ K : Set Point, IsCompact K → K ⊆ cylinder T → IntegrableOn (fun p => (g p)^2) K) ∧
    ∀ φ : Point → ℝ, TestOn (cylinder T) φ →
      (∫ p in cylinder T, W.u p*dx φ p+g p*φ p) = 0 ∧
      (∫ p in cylinder T, entropyTest W φ p+
        ν*((W.u p)^2/2*dx (dx φ) p-(g p)^2*φ p)) = 0

def IsInviscid (d : Data) (T : ℝ) (W : Flow) : Prop :=
  0 < T ∧ LocallyBoundedFlow T W ∧ Upstream T W ∧ Momentum T 0 W ∧ SpatialConstraints T W ∧
    EntropyInequality T W ∧ InitialTrace W.u (initialU d) ∧ InitialTrace W.v (initialV d) ∧
    InitialTrace W.progress d.initialProgress

/-- Under upstream normalization the transverse trace is the longitudinal
    heat convolution of v₀: the spatial constraint commutes with this convolution.
    The progress trace solves its own row equation at the smoothed u₀. -/
def IsViscous (d : Data) (T ν : ℝ) (W : Flow) : Prop :=
  0 < T ∧ 0 < ν ∧ BoundedFlow T W ∧ Upstream T W ∧ Momentum T ν W ∧
  SpatialConstraints T W ∧ ViscousDissipation T ν W ∧
  InitialTrace W.u (heatRow ν (initialU d)) ∧ InitialTrace W.v (heatRow ν (initialV d)) ∧
  ∃ l : Space → ℝ, ProgressRows (heatRow ν (initialU d)) l ∧ InitialTrace W.progress l

def StrongLocalFlow (T : ℝ) (Wn : ℕ → Flow) (W : Flow) : Prop :=
  ∀ K : Set Point, IsCompact K → K ⊆ cylinder T →
    let error := fun n p => |(Wn n).u p-W.u p|+|(Wn n).v p-W.v p|+
      |(Wn n).progress p-W.progress p|
    (∀ n, IntegrableOn (error n) K) ∧
    Tendsto (fun n => ∫ p in K, error n p) atTop (𝓝 0)

def IsSelected (d : Data) (T : ℝ) (W : Flow) : Prop :=
  IsInviscid d T W ∧ ∃ (ν : ℕ → ℝ) (Wn : ℕ → Flow),
    (∀ n, 0 < ν n) ∧ StrictAnti ν ∧ Tendsto ν atTop (𝓝 0) ∧
    (∀ n, IsViscous d T (ν n) (Wn n)) ∧ StrongLocalFlow T Wn W

end
end TriplePointC
