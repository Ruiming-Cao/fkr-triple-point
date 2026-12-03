import TriplePointC

namespace TriplePointC.OpenProblems67
open Filter

/-- A common datum and horizon with at least one selected flow. -/
def SelectedData (d : Data) (T : ℝ) : Prop :=
  IsData d ∧ 0 < T ∧ ∃ W : Flow, IsSelected d T W

/-- Relative compactness of the two rescaled velocities at one fixed event. -/
def CompactAt (W : Flow) (p : Point) (c : Vel) : Prop :=
  ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
    ∃ (j : ℕ → ℕ) (G : Point → Vel), StrictMono j ∧
      VelocityConvergesLocally (fun n => blowup W p c (r (j n))) G

/-- Every strong limit along positive scales at this same event is allowed. -/
def ClassifiedAt (W : Flow) (p : Point) (c : Vel) : Prop :=
  ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
    ∀ G, VelocityConvergesLocally (fun n => blowup W p c (r n)) G →
      Profile.Allowed c G

/-- The hypotheses are research obligations. Only their logical assembly is proved. -/
theorem assemble (d : Data) (T : ℝ) (hdata : SelectedData d T)
    (hevents : ∀ W, IsSelected d T W →
      ∃ (p : Point) (c : Vel), p ∈ cylinder T ∧
        Geometry.Encounter rate W.u W.v W.progress T p c ∧
        CompactAt W p c ∧ ClassifiedAt W p c) : FinalConjecture := by
  obtain ⟨hd,hT,hW⟩ := hdata
  refine ⟨d,T,hd,hT,hW,?_⟩
  intro W hw
  obtain ⟨p,c,hp,he,hk,hg⟩ := hevents W hw
  refine ⟨p,c,hp,he,?_⟩
  intro r hr ht
  obtain ⟨j,G,hj,hconv⟩ := hk r hr ht
  exact ⟨j,G,hj,hg (r ∘ j) (fun n => hr (j n)) (ht.comp hj.tendsto_atTop) G hconv,hconv⟩

end TriplePointC.OpenProblems67
