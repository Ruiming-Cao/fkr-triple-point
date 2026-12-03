import TriplePointCHotRowBudget
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace TriplePointC.HotRow
open MeasureTheory Set Real Filter
open scoped Topology

/-- Discrete comparison for a measurable row, without differentiating its logarithm. -/
theorem log_budget_of_steps (w : ℝ → ℝ) {c a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b)
    (hw : ∀ x ∈ Icc a b, 0 < w x)
    (hstep : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (1+c*(y-x))*w x ≤ w y) :
    c*(b-a) ≤ log (w b)-log (w a) := by
  let C := c*(b-a)
  have hfin (n : ℕ) (hn : 0 < n) : C/(1+C/(n:ℝ)) ≤ log (w b)-log (w a) := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    let d := (b-a)/(n:ℝ)
    let f := fun i : ℕ => a+(i:ℝ)*d
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hn'.le
    have hnd : (n:ℝ)*d = b-a := by dsimp [d]; field_simp
    have hf (i : ℕ) (hi : i ≤ n) : f i ∈ Icc a b := by
      have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
      exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hd), by dsimp [f]; linarith [mul_le_mul_of_nonneg_right hi' hd]⟩
    have hcd : 0 ≤ c*d := mul_nonneg hc hd
    have hden : 0 < 1+c*d := by linarith
    have hlog : c*d/(1+c*d) ≤ log (1+c*d) := by
      calc
        c*d/(1+c*d) = 1-(1+c*d)⁻¹ := by field_simp [ne_of_gt hden]
        _ ≤ _ := Real.one_sub_inv_le_log_of_pos hden
    have hind (i : ℕ) (hi : i ≤ n) : (i:ℝ)*(c*d/(1+c*d)) ≤ log (w (f i))-log (w a) := by
      induction i with
      | zero => simp [f]
      | succ i ih =>
        have hiz := Nat.le_of_succ_le hi
        have hs : f (i+1) = f i + d := by dsimp [f]; push_cast; ring
        have h0 := hstep (f i) (f (i+1)) (hf i hiz).1 (by rw [hs]; linarith) (hf _ hi).2
        have dd : f (i+1)-f i=d := by rw [hs]; ring
        rw [dd] at h0
        have hiw := hw (f i) (hf i hiz)
        have hl := Real.log_le_log (mul_pos hden hiw) h0
        rw [Real.log_mul hden.ne' hiw.ne'] at hl
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith [ih hiz]
    have h := hind n le_rfl
    have hfn : f n=b := by dsimp [f]; linarith
    rw [hfn] at h
    have hC : C/(n:ℝ)=c*d := by dsimp [C,d]; ring
    rw [hC]
    convert h using 1
    dsimp [C]
    rw [← hnd]
    ring
  have hlim := tendsto_const_div_atTop_nhds_zero_nat C
  have hh : Tendsto (fun n : ℕ => C/(1+C/(n:ℝ))) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds (x:=C)).div ((tendsto_const_nhds (x:=(1:ℝ))).add hlim) (by norm_num : (1:ℝ)+0 ≠ 0)
  exact le_of_tendsto hh ((eventually_gt_atTop 0).mono (fun n hn => hfin n hn))

/-- Original active balance on all subintervals implies the sharp exponential growth budget. -/
theorem exp_budget_of_balance (u l : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hl : ∀ x ∈ Icc a b, l x < 1)
    (hr : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < rate (u x) (l x))
    (hbal : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      IntervalIntegrable (fun z => rate (u z) (l z)) volume x y ∧
      l x-l y = ∫ z in x..y, rate (u z) (l z)) :
    growth*(b-a) ≤ log (1-l b)-log (1-l a) ∧ exp (growth*(b-a))*(1-l a) ≤ 1-l b := by
  have hboth : ∀ᵐ x ∂volume.restrict (Icc a b), l x < 1 ∧ 0 < rate (u x) (l x) := by
    filter_upwards [hr, ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx hmem
    exact ⟨hl x hmem,hx⟩
  have hnon : (volume.restrict (Icc a b) : Measure ℝ) ≠ 0 := by
    intro hzero
    have hval := congrArg (fun μ : Measure ℝ => μ univ) hzero
    exact (not_le_of_gt hab) (by simpa [Real.volume_Icc] using hval)
  letI : NeZero (volume.restrict (Icc a b) : Measure ℝ) := ⟨hnon⟩
  obtain ⟨_,hl',hr'⟩ := hboth.exists
  have hg := (active_rate_lower hl' hr').1.le
  have hk := log_budget_of_steps (fun x => 1-l x) hg hab.le (fun x hx => sub_pos.mpr (hl x hx)) (by
    intro x y hx hxy hy
    have hs : Icc x y ⊆ Icc a b := fun z hz => ⟨hx.trans hz.1,hz.2.trans hy⟩
    apply row_step_of_balance u l hxy (hboth.filter_mono (ae_mono (Measure.restrict_mono hs (le_refl volume)))) (hbal x y hx hxy hy).1
    exact fun z hz => (hbal x z hx hz.1 (hz.2.trans hy)).2)
  refine ⟨hk,?_⟩
  have hlog : growth*(b-a)+log (1-l a) ≤ log (1-l b) := by dsimp at hk; linarith
  simpa [Real.exp_add, Real.exp_log (sub_pos.mpr (hl a ⟨le_rfl,hab.le⟩)), Real.exp_log (sub_pos.mpr (hl b ⟨hab.le,le_rfl⟩))] using (Real.exp_le_exp.mpr hlog)

end TriplePointC.HotRow
