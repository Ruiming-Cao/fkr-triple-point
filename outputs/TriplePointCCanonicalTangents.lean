import TriplePointC
import TriplePointCAllowedFamily

noncomputable section
namespace TriplePointC
open Filter MeasureTheory

/-- Local strong velocity convergence respects a.e. changes to the target,
    including the integrability clause in the definition. -/
theorem velocity_converges_locally_congr_target {F : ℕ → Point → Vel} {G H : Point → Vel}
    (h : G =ᵐ[volume] H) : VelocityConvergesLocally F G ↔ VelocityConvergesLocally F H := by
  have transfer {g h : Point → Vel} (he : g =ᵐ[volume] h) (hg : VelocityConvergesLocally F g) :
      VelocityConvergesLocally F h := by
    intro K hK
    obtain ⟨hgi,hFi,ht⟩ := hg K hK
    have hKae := ae_restrict_of_ae (s:=K) he
    refine ⟨hgi.congr hKae,hFi,?_⟩
    apply ht.congr'
    exact Eventually.of_forall fun n => integral_congr_ae
      (hKae.mono fun z hz => by simp only [hz])
  exact ⟨transfer h,transfer h.symm⟩

/-- The same blowup sequence and the same indices converge to a concrete
    stationary configuration as soon as the limit belongs to Allowed. -/
theorem canonical_subsequence_iff (c : Vel) (F : ℕ → Point → Vel) :
    (∃ (j : ℕ → ℕ) (G : Point → Vel), StrictMono j ∧ Profile.Allowed c G ∧
      VelocityConvergesLocally (fun n => F (j n)) G) ↔
    ∃ (j : ℕ → ℕ) (A : Profile.Configuration c), StrictMono j ∧
      VelocityConvergesLocally (fun n => F (j n)) (fun p => A.value p.1) := by
  constructor
  · rintro ⟨j,G,hj,hG,h⟩
    obtain ⟨A,he⟩ := (Profile.allowed_iff_configuration_ae c G).mp hG
    have hv : G =ᵐ[volume] (fun p : Point => A.value p.1) := he
    exact ⟨j,A,hj,(velocity_converges_locally_congr_target hv).mp h⟩
  · rintro ⟨j,A,hj,h⟩
    exact ⟨j,_,hj,A.allowed_stationary,h⟩

/-- The event and frame are selected before every positive null scale
    sequence. The indices and angular configuration may depend on the sequence. -/
def CanonicalTangentConjecture : Prop :=
  ∃ (d : Data) (T : ℝ), IsData d ∧ 0<T ∧
    (∃ W : Flow, IsSelected d T W) ∧
    ∀ W : Flow, IsSelected d T W →
      ∃ (p : Point) (c : Vel), p ∈ cylinder T ∧
        Geometry.Encounter rate W.u W.v W.progress T p c ∧
        ∀ r : ℕ → ℝ, (∀ n, 0<r n) → Tendsto r atTop (nhds 0) →
          ∃ (j : ℕ → ℕ) (A : Profile.Configuration c), StrictMono j ∧
            VelocityConvergesLocally (fun n => blowup W p c (r (j n))) (fun z => A.value z.1)

theorem finalConjecture_iff_canonical_tangents :
    FinalConjecture ↔ CanonicalTangentConjecture := by
  unfold FinalConjecture CanonicalTangentConjecture
  constructor
  · rintro ⟨d,T,hd,hT,hex,h⟩
    refine ⟨d,T,hd,hT,hex,?_⟩
    intro W hW
    obtain ⟨p,c,hp,henc,hs⟩ := h W hW
    exact ⟨p,c,hp,henc,fun r hr ht =>
      (canonical_subsequence_iff c (fun n => blowup W p c (r n))).mp (hs r hr ht)⟩
  · rintro ⟨d,T,hd,hT,hex,h⟩
    refine ⟨d,T,hd,hT,hex,?_⟩
    intro W hW
    obtain ⟨p,c,hp,henc,hs⟩ := h W hW
    exact ⟨p,c,hp,henc,fun r hr ht =>
      (canonical_subsequence_iff c (fun n => blowup W p c (r n))).mpr (hs r hr ht)⟩

end TriplePointC
