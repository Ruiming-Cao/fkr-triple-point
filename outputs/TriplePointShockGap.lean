import TriplePoint
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace TriplePoint
open Set Filter MeasureTheory
open scoped Topology NNReal

/-- FTC for an interval-Lipschitz path with a prescribed a.e. velocity.
    Translation of a Lipschitz extension differentiates the same integral
    at its moving endpoints and under its integral sign. -/
theorem lipschitz_path_integral {f v : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hL : LipschitzOnWith K f (Icc a b))
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hd : ∀ᵐ x ∂volume.restrict (Ioc a b), HasDerivAt f (v x) x) :
    IntervalIntegrable v volume a b ∧ (∫ x in a..b, v x)=f b-f a := by
  obtain ⟨g,hg,heq⟩ := hL.extend_real
  have hc := hg.continuous
  have hgder : ∀ᵐ x ∂volume.restrict (Ioc a b), HasDerivAt g (v x) x := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo a b =ᵐ[volume] Ioc a b)] at hd ⊢
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with x hx hin
    apply hx.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hin.1 hin.2] with z hz
    exact (heq (Ioo_subset_Icc_self hz)).symm
  have hnn : Real.nnabs (K : ℝ)=K := by
    apply NNReal.eq
    simp [Real.coe_nnabs,abs_of_nonneg K.coe_nonneg]
  have hI := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := a) (b := b) (F := fun x t : ℝ => g (t+x)) (F' := v)
    (x₀ := (0:ℝ)) (bound := fun _ => (K:ℝ)) (ε := (1:ℝ)) one_pos
    (Eventually.of_forall (fun x => (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable))
    ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    (by simpa [uIoc_of_le hab] using hm)
    (Eventually.of_forall (fun x _ => by
      rw [hnn]
      apply LipschitzOnWith.of_dist_le_mul
      intro y _ z _
      simpa only [dist_add_left] using hg.dist_le_mul (x+y) (x+z)))
    (continuous_const.intervalIntegrable _ _)
    (by
      rw [← ae_restrict_iff' measurableSet_uIoc,uIoc_of_le hab]
      filter_upwards [hgder] with t ht
      have ha : HasDerivAt (fun x : ℝ => t+x) 1 0 := (hasDerivAt_id (0:ℝ)).const_add t
      simpa [Function.comp_def] using (show HasDerivAt g (v t) (t+0) by simpa using ht).comp 0 ha)
  refine ⟨hI.1,?_⟩
  let G := fun x : ℝ => ∫ t in a..x, g t
  have hG (x : ℝ) : HasDerivAt G (g x) x := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hshift (x : ℝ) : (∫ t in a..b, g (t+x))=G (b+x)-G (a+x) := by
    rw [intervalIntegral.integral_comp_add_right]
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hent (x : ℝ) : HasDerivAt (fun t => G (x+t)) (g x) 0 := by
    have hx : HasDerivAt G (g x) (x+0) := by simpa using hG x
    simpa [Function.comp_def] using hx.comp 0 ((hasDerivAt_id (0:ℝ)).const_add x)
  have h0 := hI.2
  simp_rw [hshift] at h0
  rw [heq ⟨hab,le_rfl⟩,heq ⟨le_rfl,hab⟩]
  exact h0.unique ((hent b).sub (hent a))

private theorem lipschitz_product_interval {f g : ℝ → ℝ} {a b : ℝ} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc a b)) (hg : LipschitzOnWith L g (Icc a b)) :
    ∃ C, LipschitzOnWith C (fun t => f t*g t) (Icc a b) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨Real.toNNReal A*L+Real.toNNReal B*K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have h1 := hf.dist_le_mul x hx y hy
  have h2 := hg.dist_le_mul x hx y hy
  simp only [Real.dist_eq] at h1 h2 ⊢
  have hAx : |f x| ≤ (Real.toNNReal A : ℝ) := (hA x hx).trans (Real.le_coe_toNNReal _)
  have hBy : |g y| ≤ (Real.toNNReal B : ℝ) := (hB y hy).trans (Real.le_coe_toNNReal _)
  change |f x*g x-f y*g y| ≤
    ((Real.toNNReal A:ℝ)*L+(Real.toNNReal B:ℝ)*K)*|x-y|
  rw [show f x*g x-f y*g y = f x*(g x-g y)+g y*(f x-f y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  nlinarith only [mul_le_mul hAx h2 (abs_nonneg _) (Real.toNNReal A).coe_nonneg,
    mul_le_mul hBy h1 (abs_nonneg _) (Real.toNNReal B).coe_nonneg]

/-- A time-weighted impulse upper bound for an interval-Lipschitz shock
    separation. The differential inequality need only hold almost everywhere. -/
theorem lipschitz_weighted_gap {d v j : ℝ → ℝ} {a b K : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hL : LipschitzOnWith L d (Icc a b))
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hj : IntervalIntegrable j volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt d (v t) t ∧ v t ≤ K*d t-j t) :
    (∫ t in a..b, Real.exp (-K*(t-a))*j t) ≤
      d a-Real.exp (-K*(b-a))*d b := by
  let w := fun t : ℝ => Real.exp (-K*(t-a))
  have hw (t : ℝ) : HasDerivAt w (-K*w t) t := by
    convert (((hasDerivAt_id t).sub_const a).const_mul (-K)).exp using 1
    dsimp [w]
    ring
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hwc' : Continuous (fun t => -K*w t) := continuous_const.mul hwc
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hwc'.continuousOn
  have hwL : LipschitzOnWith (Real.toNNReal M) w (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (hw t).hasDerivWithinAt) (fun t ht => by
        change ‖-K*w t‖ ≤ (Real.toNNReal M : ℝ)
        exact (hM t ht).trans (Real.le_coe_toNNReal _))
  obtain ⟨C,hC⟩ := lipschitz_product_interval hwL hL
  let D := fun t => (-K*w t)*d t+w t*v t
  have hdm : AEStronglyMeasurable d (volume.restrict (Ioc a b)) :=
    (hL.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hD : AEStronglyMeasurable D (volume.restrict (Ioc a b)) :=
    (hwc'.aestronglyMeasurable.mul hdm).add (hwc.aestronglyMeasurable.mul hm)
  have hft := lipschitz_path_integral hab hC hD (hd.mono (fun t ht => (hw t).mul ht.1))
  have hjw : IntervalIntegrable (fun t => w t*j t) volume a b := hj.continuousOn_mul hwc.continuousOn
  have hle : (∫ t in a..b, D t) ≤ ∫ t in a..b, -(w t*j t) := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply integral_mono_ae hft.1.1 hjw.neg.1
    filter_upwards [hd] with t ht
    change -K*w t*d t+w t*v t ≤ -(w t*j t)
    have hwpos : 0 ≤ w t := (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left ht.2 hwpos]
  rw [intervalIntegral.integral_neg,hft.2] at hle
  change (∫ t in a..b, w t*j t) ≤ d a-w b*d b
  have hwa : w a=1 := by simp [w]
  rw [hwa,one_mul] at hle
  linarith

/-- For shocks 1 and 2 the four traces are, in order, the exterior left
    state, two interior states, and the exterior right state. The penalty
    E bounds only the excess of the inner-trace difference over K times
    the spatial gap. No pointwise classical shock speed is required. -/
theorem two_shock_weighted_budget (X Y ul il ir ur E : ℝ → ℝ)
    {a b K : ℝ} {L M : ℝ≥0} (hab : a ≤ b)
    (hX : LipschitzOnWith L X (Icc a b)) (hY : LipschitzOnWith M Y (Icc a b))
    (hm : AEStronglyMeasurable (fun t => (ir t+ur t)/2-(ul t+il t)/2)
      (volume.restrict (Ioc a b)))
    (hint : IntervalIntegrable (fun t => ((ul t-il t)+(ir t-ur t))/2-E t) volume a b)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt X ((ul t+il t)/2) t ∧ HasDerivAt Y ((ir t+ur t)/2) t ∧
        ir t-il t ≤ K*(Y t-X t)+E t) :
    (∫ t in a..b, Real.exp (-K*(t-a))*(((ul t-il t)+(ir t-ur t))/2-E t)) ≤
      Y a-X a-Real.exp (-K*(b-a))*(Y b-X b) := by
  apply lipschitz_weighted_gap (d := fun t => Y t-X t) hab (hY.sub hX) hm hint
  filter_upwards [h] with t ht
  exact ⟨ht.2.1.sub ht.1, by linarith only [ht.2.2]⟩

/-- A strict excess of the weighted closure impulse forces contact inside
    the open interval for any continued signed Lipschitz separation. -/
theorem lipschitz_gap_contact {d v j : ℝ → ℝ} {a b K : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hL : LipschitzOnWith L d (Icc a b)) (h0 : 0 < d a)
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hj : IntervalIntegrable j volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt d (v t) t ∧ v t ≤ K*d t-j t)
    (hex : d a < ∫ t in a..b, Real.exp (-K*(t-a))*j t) :
    ∃ t ∈ Ioo a b, d t=0 := by
  have h := lipschitz_weighted_gap hab hL hm hj hd
  have hneg : d b < 0 := by
    by_contra! hn
    linarith only [h,hex,mul_nonneg (Real.exp_pos (-K*(b-a))).le hn]
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hab hL.continuousOn
    (show (0:ℝ) ∈ Icc (d b) (d a) from ⟨hneg.le,h0.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,hz⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

/-- Positive net closing rate gives strict contraction between every two
    instants, hence two distinct zeros of the signed separation are impossible. -/
theorem lipschitz_gap_no_second_zero {d v : ℝ → ℝ} {a b K η : ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L d (Icc a b)) (hη : 0 < η)
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt d (v t) t ∧ v t ≤ K*d t-η)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (hs : d s=0) :
    d t < 0 := by
  have hsub : Ioc s t ⊆ Ioc a b := Ioc_subset_Ioc has htb
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ) hsub
  have hb := lipschitz_weighted_gap (d := d) (j := fun _ => η) hst.le
    (hL.mono (Icc_subset_Icc has htb)) (hm.mono_measure hμ)
    (continuous_const.intervalIntegrable _ _) (ae_mono hμ hd)
  have hp : 0 < ∫ x in s..t, Real.exp (-K*(x-s))*η := by
    apply intervalIntegral.integral_pos hst (by fun_prop) (fun x _ => (mul_pos (Real.exp_pos _) hη).le)
    exact ⟨s,⟨le_rfl,hst.le⟩,mul_pos (Real.exp_pos _) hη⟩
  rw [hs] at hb
  by_contra! h
  linarith only [hb,hp,mul_nonneg (Real.exp_pos (-K*(t-s))).le h]

end TriplePoint
