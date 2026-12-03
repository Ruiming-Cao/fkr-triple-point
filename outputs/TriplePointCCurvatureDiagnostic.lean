import TriplePointC

noncomputable section
namespace TriplePointC.CurvatureDiagnostic
open Filter MeasureTheory

/-- Positive transverse difference-quotient energy on a fixed rescaled box. -/
def cost (K : Set Point) (F : Point → Vel) (h : ℝ) : ℝ :=
  ∫ z in K, (max (((F ((z.1.1,z.1.2+h),z.2)).2-(F z).2)/h) 0)^2

/-- A transverse increment in moving coordinates samples exactly the
    transverse physical increment r*h at identical longitudinal position and time. -/
theorem physical_increment (W : Flow) (p : Point) (c : Vel) (r h : ℝ) (z : Point) :
    (blowup W p c r ((z.1.1,z.1.2+h),z.2)).2 =
      W.v ((p.1.1+r*(z.1.1+z.2*c.1),p.1.2+r*(z.1.2+z.2*c.2)+r*h),p.2+r*z.2) := by
  unfold blowup
  dsimp
  congr 3
  ring

/-- If each convergent allowed subsequence incurs the curvature cost,
    the original scale quantifiers force divergence even before extraction. -/
theorem all_scales_cost {W : Flow} {p : Point} {c : Vel} (K : Set Point)
    (selection : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
      ∃ (j : ℕ → ℕ) (G : Point → Vel), StrictMono j ∧ Profile.Allowed c G ∧
        VelocityConvergesLocally (fun n => blowup W p c (r (j n))) G)
    (profileCost : ∀ r h : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (nhds 0) →
      (∀ n, 0 < h n) → Tendsto h atTop (nhds 0) → ∀ G, Profile.Allowed c G →
      VelocityConvergesLocally (fun n => blowup W p c (r n)) G →
      Tendsto (fun n => cost K (blowup W p c (r n)) (h n)) atTop atTop)
    (r h : ℕ → ℝ) (hr : ∀ n, 0 < r n) (lr : Tendsto r atTop (nhds 0))
    (hh : ∀ n, 0 < h n) (lh : Tendsto h atTop (nhds 0)) :
    Tendsto (fun n => cost K (blowup W p c (r n)) (h n)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  by_contra bad
  obtain ⟨i, hi, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨j,hG,hj,ha,hv⟩ := selection (r ∘ i) (fun n => hr _) (lr.comp hi.tendsto_atTop)
  have ht := (hi.comp hj).tendsto_atTop
  have he := profileCost (r ∘ (i ∘ j)) (h ∘ (i ∘ j)) (fun n => hr _) (lr.comp ht)
    (fun n => hh _) (lh.comp ht) hG ha hv
  obtain ⟨n,hn⟩ := (tendsto_atTop.1 he M).exists
  exact hbad (j n) hn

end TriplePointC.CurvatureDiagnostic
