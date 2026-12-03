import TriplePointCModel
import TriplePointCGeometry
import TriplePointCProfile

/-! The final conjecture for the specified reactive channel.
    Coordinates are ((x,y),t). The functions representing a solution are
    defined on all coordinates; the solution requirements use its cylinder.
    A fixed compact set of rescaled points lies inside that cylinder eventually. -/

noncomputable section

open Filter MeasureTheory

namespace TriplePointC

/-- Velocity in the frame translating at c, at space-time scale r about p.
    The velocities are evaluated at the moving point, without subtracting c. -/
def blowup (W : Flow) (p : Point) (c : Vel) (r : ℝ) (z : Point) : Vel :=
  let q : Point :=
    ((p.1.1 + r * (z.1.1 + z.2 * c.1), p.1.2 + r * (z.1.2 + z.2 * c.2)),
      p.2 + r * z.2)
  (W.u q, W.v q)

/-- Strong local L¹ convergence of both velocity components on space-time.
    The explicit integrability requirements preclude the zero-by-convention
    value of a Bochner integral for a nonintegrable function. -/
def VelocityConvergesLocally (F : ℕ → Point → Vel) (G : Point → Vel) : Prop :=
  ∀ K : Set Point, IsCompact K →
    IntegrableOn G K volume ∧
    (∀ᶠ n in atTop, IntegrableOn (F n) K volume) ∧
    Tendsto (fun n => ∫ z in K, ‖F n z - G z‖) atTop (nhds 0)

/-- Conjecture C. One datum and one time horizon serve every selected solution.
    The event and its velocity can depend on the solution, but precede the
    universal choice of scales. Only the subsequence and profile may then vary. -/
def FinalConjecture : Prop :=
  ∃ (d : Data) (T : ℝ), IsData d ∧ 0 < T ∧
    (∃ W : Flow, IsSelected d T W) ∧
    ∀ W : Flow, IsSelected d T W →
      ∃ (p : Point) (c : Vel), p ∈ cylinder T ∧
        Geometry.Encounter rate W.u W.v W.progress T p c ∧
        ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
          ∃ (j : ℕ → ℕ) (G : Point → Vel), StrictMono j ∧ Profile.Allowed c G ∧
            VelocityConvergesLocally (fun n => blowup W p c (r (j n))) G

end TriplePointC

end
