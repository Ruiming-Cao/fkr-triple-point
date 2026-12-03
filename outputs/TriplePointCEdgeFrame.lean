import TriplePointCGeometry
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC.EdgeFrame
open TriplePointC.Geometry Filter Set

/-- The embedded edge supplies a tangent constraint to each differentiable
    graph extension that contains it near the observation time. -/
theorem graph_edge_velocity {γ : ℝ → Space} {c : Space} {t : ℝ}
    (f : ChartPoint → ℝ) (hγ : HasDerivAt γ c t)
    (hf : DifferentiableAt ℝ f ((γ t).2,t))
    (onGraph : (fun s => (γ s).1) =ᶠ[nhds t] (fun s => f ((γ s).2,s))) :
    c.1 = fderiv ℝ f ((γ t).2,t) (0,1) + (fderiv ℝ f ((γ t).2,t) (1,0))*c.2 := by
  have path : HasDerivAt (fun s => ((γ s).2,s)) (c.2,1) t :=
    hγ.snd.prodMk (hasDerivAt_id t)
  have hv := hf.hasFDerivAt.comp_hasDerivAt (f := fun s => ((γ s).2,s)) t path
  have hsame : HasDerivAt (fun s => (γ s).1) (fderiv ℝ f ((γ t).2,t) (c.2,1)) t :=
    hv.congr_of_eventuallyEq onGraph
  have hx : HasDerivAt (fun s => (γ s).1) c.1 t := hγ.fst
  let L := fderiv ℝ f ((γ t).2,t)
  have hvec : ((c.2,1) : ChartPoint) = (0,1)+c.2 • ((1,0) : ChartPoint) := by
    ext <;> simp
  calc
    c.1 = L (c.2,1) := hx.deriv.symm.trans hsame.deriv
    _ = L (0,1) + (L (1,0))*c.2 := by rw [hvec,map_add,map_smul]; simp [mul_comm]

/-- Cancellation is legitimate for every strictly compressive jump. -/
theorem speed_of_compression (l r vl vr k σ : ℝ) (hl : r < l)
    (hv : vr-vl = -k*(r-l))
    (hm : σ*(r-l) = (r^2-l^2)/2-k*(vr-vl)) :
    σ=(r+l)/2+k^2 := by
  rw [hv] at hm
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (_ : (σ-((r+l)/2+k^2))*(r-l)=0)).resolve_right
    (sub_ne_zero.mpr hl.ne)
  linear_combination hm

/-- The Rankine-Hugoniot mean is determined at each regular trace point
    using the project's actual two-sided trace predicate and graph jets. -/
theorem regular_trace_mean {u v prog : Point → ℝ} {p : Point} {f : ChartPoint → ℝ}
    (h : CompressiveTraces u v prog p f) :
    ∃ l vl r vr prog₀ : ℝ,
      SideTrace u v prog p {q | q.1.1 < f (yt q)} l vl prog₀ ∧
      SideTrace u v prog p {q | f (yt q) < q.1.1} r vr prog₀ ∧ r < l ∧
      fderiv ℝ f (yt p) (0,1)=(r+l)/2+(fderiv ℝ f (yt p) (1,0))^2 := by
  obtain ⟨l,vl,r,vr,prog₀,hL,hR,hl,hv,hm⟩ := h
  exact ⟨l,vl,r,vr,prog₀,hL,hR,hl,speed_of_compression _ _ _ _ _ _ hl hv hm⟩

/-- Only regular sheets approaching the edge need carry a compressive trace.
    Limits of their jets and means transfer the speed law to that edge. -/
theorem speed_at_edge_of_limits {l r vl vr k σ : ℕ → ℝ} {m k₀ σ₀ : ℝ}
    (hdrop : ∀ n, r n < l n) (hcurl : ∀ n, vr n-vl n = -k n*(r n-l n))
    (hmom : ∀ n, σ n*(r n-l n) = ((r n)^2-(l n)^2)/2-k n*(vr n-vl n))
    (hmean : Tendsto (fun n => (r n+l n)/2) atTop (nhds m))
    (hk : Tendsto k atTop (nhds k₀)) (hσ : Tendsto σ atTop (nhds σ₀)) :
    σ₀=m+k₀^2 := by
  have eqv : σ = fun n => (r n+l n)/2+(k n)^2 :=
    funext fun n => speed_of_compression _ _ _ _ _ _ (hdrop n) (hcurl n) (hmom n)
  exact tendsto_nhds_unique hσ (eqv ▸ hmean.add (hk.pow 2))

/-- Both physical components of the common edge velocity are determined by
    limiting slopes and Rankine-Hugoniot means, when the slopes differ. -/
theorem frame_of_distinct_slopes {cx cy k₁ k₂ m₁ m₂ : ℝ} (hk : k₁ ≠ k₂)
    (h₁ : cx=m₁+k₁^2+k₁*cy) (h₂ : cx=m₂+k₂^2+k₂*cy) :
    cy=(m₂-m₁)/(k₁-k₂)-k₁-k₂ ∧
    cx=(k₁*m₂-k₂*m₁)/(k₁-k₂)-k₁*k₂ := by
  have hne := sub_ne_zero.mpr hk
  constructor
  · field_simp [hne]
    linear_combination h₂-h₁
  · field_simp [hne]
    linear_combination k₁*h₂-k₂*h₁

/-- Parallel jets with different limiting arithmetic state means rule out
    every finite edge velocity at once. -/
theorem parallel_unequal_means_exclude_frame (k m₁ m₂ : ℝ) (hm : m₁ ≠ m₂) :
    ¬ ∃ cx cy : ℝ, cx=m₁+k^2+k*cy ∧ cx=m₂+k^2+k*cy := by
  rintro ⟨cx,cy,h₁,h₂⟩
  apply hm
  linarith only [h₁,h₂]

/-- Two successive strictly compressive jumps force distinct limiting slopes.
    Their longitudinal outer-state gap equals the exact transverse opening
    factor times the shifted transverse edge speed. -/
theorem successive_compressions {L M R cx cy k₁ k₂ : ℝ} (hLM : M < L) (hMR : R < M)
    (h₁ : cx=(L+M)/2+k₁^2+k₁*cy) (h₂ : cx=(M+R)/2+k₂^2+k₂*cy) :
    k₁ ≠ k₂ ∧ (k₂-k₁)*(cy+k₁+k₂)=(L-R)/2 := by
  constructor
  · rintro rfl
    linarith only [h₁,h₂,hLM,hMR]
  · linear_combination h₁-h₂

end TriplePointC.EdgeFrame
