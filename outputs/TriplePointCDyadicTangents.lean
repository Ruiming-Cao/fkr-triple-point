import TriplePointCCanonicalTangents
import TriplePointCBlowupScale
import TriplePointCDilationTransfer
import TriplePointCDyadicScales

noncomputable section
namespace TriplePointC
open Filter

/-- At a fixed event in a fixed frame, test every sequence of dyadic indices
escaping to infinity. A single dyadic subsequence would be insufficient. -/
def DyadicTangentsAt (W : Flow) (p : Point) (c : Vel) : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    ∃ (j : ℕ → ℕ) (A : Profile.Configuration c), StrictMono j ∧
      VelocityConvergesLocally (fun n => blowup W p c (dyadicScale (k (j n))))
        (fun z => A.value z.1)

theorem all_scales_iff_dyadic_tangents (W : Flow) (p : Point) (c : Vel) :
    (∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
      ∃ (j : ℕ → ℕ) (A : Profile.Configuration c), StrictMono j ∧
        VelocityConvergesLocally (fun n => blowup W p c (r (j n)))
          (fun z => A.value z.1)) ↔ DyadicTangentsAt W p c := by
  constructor
  · intro h k hk
    exact h (fun n => dyadicScale (k n)) (fun n => dyadicScale_pos (k n))
      (tendsto_dyadicScale_zero.comp hk)
  · intro hd r hr hlim
    obtain ⟨i,k,a,hi,hk,ha,hfactor⟩ := exists_dyadic_factor_subseq r hr hlim
    obtain ⟨j,A,hj,hconv⟩ := hd k hk
    refine ⟨i ∘ j,A,hi.comp hj,?_⟩
    have hscaled := velocity_converges_locally_dilate hconv
      (fun b hb z => A.value_spacetime_smul hb z) (fun n => a (j n)) (fun n => ha (j n))
    have hrescale : (fun n => blowup W p c (r ((i ∘ j) n))) =
        (fun n z => blowup W p c (dyadicScale (k (j n))) (a (j n) • z)) := by
      funext n z
      rw [Function.comp_apply, hfactor (j n), blowup_mul_scale]
    rw [hrescale]
    exact hscaled

/-- The dyadic formulation retains the data, existence, universal selection,
intersection geometry and common choice of frame from the original conjecture. -/
def DyadicTangentConjecture : Prop :=
  ∃ (d : Data) (T : ℝ), IsData d ∧ 0 < T ∧
    (∃ W : Flow, IsSelected d T W) ∧
    ∀ W : Flow, IsSelected d T W →
      ∃ (p : Point) (c : Vel), p ∈ cylinder T ∧
        Geometry.Encounter rate W.u W.v W.progress T p c ∧ DyadicTangentsAt W p c

theorem finalConjecture_iff_dyadic_tangents :
    FinalConjecture ↔ DyadicTangentConjecture := by
  rw [finalConjecture_iff_canonical_tangents]
  unfold CanonicalTangentConjecture DyadicTangentConjecture
  simp only [all_scales_iff_dyadic_tangents]

end TriplePointC
end
