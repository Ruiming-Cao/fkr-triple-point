import TriplePointCEntropyFlux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace TriplePointC

open Filter MeasureTheory Set
open scoped Topology

/-- An eventual essential bound on a compact set passes to the actual local L¹ limit. -/
theorem velocity_limit_bound {f : ℕ → Point → Vel} {g : Point → Vel}
    (h : VelocityConvergesLocally f g) {K : Set Point} (hK : IsCompact K)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict K, ‖f n z‖ ≤ M) :
    ∀ᵐ z ∂volume.restrict K, ‖g z‖ ≤ M := by
  obtain ⟨hg,hi,hl⟩ := h K hK
  let d := fun z => max (‖g z‖-M) 0
  have hd : IntegrableOn d K := by
    apply hg.norm.mono'
    · exact (show Continuous (fun q : Vel => max (‖q‖-M) 0) by fun_prop).comp_aestronglyMeasurable hg.1
    · apply Eventually.of_forall
      intro z
      change ‖max (‖g z‖-M) 0‖ ≤ ‖g z‖
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ hM) (norm_nonneg _)
  have hle : ∀ᶠ n in atTop, (∫ z in K, d z) ≤ ∫ z in K, ‖f n z-g z‖ := by
    filter_upwards [hi,hb] with n hn hbn
    apply integral_mono_ae hd (hn.sub hg).norm
    filter_upwards [hbn] with z hz
    apply max_le _ (norm_nonneg _)
    calc
      ‖g z‖-M ≤ ‖g z‖-‖f n z‖ := sub_le_sub_left hz _
      _ ≤ ‖g z-f n z‖ := norm_sub_norm_le _ _
      _ = ‖f n z-g z‖ := norm_sub_rev _ _
  have hzero := le_antisymm (ge_of_tendsto hl hle) (integral_nonneg (fun z => le_max_right _ _))
  have he := (integral_eq_zero_iff_of_nonneg (f:=d) (fun z => le_max_right _ _) hd).mp hzero
  filter_upwards [he] with z hz
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hz)

/-- Local strong convergence survives any C¹ two-component flux on locally
    uniformly bounded velocity fields. The bound on the limit is derived. -/
theorem velocity_flux_convergence {f : ℕ → Point → Vel} {g : Point → Vel}
    (h : VelocityConvergesLocally f g)
    (hb : ∀ K : Set Point, IsCompact K → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict K, ‖f n z‖ ≤ M)
    (F : Vel → Vel) (hF : ContDiff ℝ 1 F) :
    VelocityConvergesLocally (fun n z => F (f n z)) (fun z => F (g z)) := by
  intro K hK
  obtain ⟨M,hM,hbK⟩ := hb K hK
  have hgK := velocity_limit_bound h hK hM hbK
  obtain ⟨hg,hi,hl⟩ := h K hK
  let S := Metric.closedBall (0:Vel) M
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (hF.continuous_fderiv le_rfl).continuousOn
  have memS {q : Vel} (hq : ‖q‖ ≤ M) : q ∈ S := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hq
  have comp {w : Point → Vel} (hw : IntegrableOn w K)
      (hwK : ∀ᵐ z ∂volume.restrict K, ‖w z‖ ≤ M) : IntegrableOn (fun z => F (w z)) K := by
    have hconst : IntegrableOn (fun _ : Point => A) K := integrableOn_const.mpr (Or.inr hK.measure_lt_top)
    apply hconst.mono' (hF.continuous.comp_aestronglyMeasurable hw.1)
    exact hwK.mono fun z hz => hA _ (memS hz)
  have hgi := comp hg hgK
  refine ⟨hgi,?_,?_⟩
  · filter_upwards [hi,hbK] with n hn hbn using comp hn hbn
  · have hlim : Tendsto (fun n => C * ∫ z in K, ‖f n z-g z‖) atTop (𝓝 0) := by
      simpa using hl.const_mul C
    refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_ hlim
    · filter_upwards [hi,hbK] with n hn hbn
      rw [← integral_const_mul]
      apply integral_mono_ae (((comp hn hbn).sub hgi).norm) (((hn.sub hg).norm).const_mul C)
      filter_upwards [hbn,hgK] with z hz hgz
      exact (convex_closedBall (0:Vel) M).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => (hF.differentiable le_rfl).differentiableAt) hC (memS hgz) (memS hz)

/-- Both moving conservation fluxes and the full quadratic entropy flux have
    the required strong local L¹ limit on the same sequence. -/
theorem physical_flux_convergence {f : ℕ → Point → Vel} {g : Point → Vel}
    (h : VelocityConvergesLocally f g)
    (hb : ∀ K : Set Point, IsCompact K → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict K, ‖f n z‖ ≤ M) (c : Vel) :
    ∀ F : Vel → Vel, F=Profile.momentumFlux c ∨ F=Profile.constraintFlux ∨ F=Profile.entropyFlux c →
      VelocityConvergesLocally (fun n z => F (f n z)) (fun z => F (g z)) := by
  rintro F (rfl|rfl|rfl)
  · apply velocity_flux_convergence h hb
    exact (((contDiff_fst.pow 2).div_const 2).sub (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  · exact velocity_flux_convergence h hb _ (contDiff_snd.prodMk contDiff_fst.neg)
  · apply velocity_flux_convergence h hb
    exact ((((contDiff_fst.pow 3).div_const 3).sub ((contDiff_snd.pow 2).div_const 2)).sub
      ((contDiff_const.mul (contDiff_fst.pow 2)).div_const 2)).prodMk
      ((contDiff_fst.mul contDiff_snd).sub ((contDiff_const.mul (contDiff_fst.pow 2)).div_const 2))

end TriplePointC
