import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace TriplePointC
open Filter
open scoped Topology

/-- Physical dyadic radii. -/
def dyadicScale (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

theorem dyadicScale_pos (k : ℕ) : 0 < dyadicScale k :=
  pow_pos (by norm_num) k

theorem tendsto_dyadicScale_zero : Tendsto dyadicScale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem dyadicScale_antitone : Antitone dyadicScale := by
  apply antitone_nat_of_succ_le
  intro k
  change (1 / 2 : ℝ) ^ (k+1) ≤ (1 / 2 : ℝ) ^ k
  rw [pow_succ]
  exact mul_le_of_le_one_right (dyadicScale_pos k).le (by norm_num)

/-- Use the smaller neighbor. Exact dyadic powers may use the factor two. -/
theorem exists_dyadic_factor {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    ∃ (k : ℕ) (a : ℝ), 1 ≤ a ∧ a ≤ 2 ∧ x = dyadicScale k * a := by
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hx hx₁
    (by norm_num : 0 < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  have hd := dyadicScale_pos (k+1)
  refine ⟨k+1, x / dyadicScale (k+1), (le_div_iff₀ hd).2 ?_, (div_le_iff₀ hd).2 ?_, ?_⟩
  · simpa [dyadicScale] using hlo.le
  · calc x ≤ (1/2:ℝ)^k := hhi
         _ = 2 * dyadicScale (k+1) := by rw [dyadicScale, pow_succ]; ring
  · field_simp

/-- Every input sequence has an entire tail of this form. No subsequence of
dyadic exponents is chosen in advance, and the exponents tend to infinity. -/
theorem exists_dyadic_factor_subseq (r : ℕ → ℝ) (hr0 : ∀ n, 0 < r n)
    (hrtop : Tendsto r atTop (𝓝 0)) :
    ∃ (j k : ℕ → ℕ) (a : ℕ → ℝ), StrictMono j ∧ Tendsto k atTop atTop ∧
      (∀ n, 1 ≤ a n ∧ a n ≤ 2) ∧ ∀ n, r (j n) = dyadicScale (k n) * a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hrtop.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let j := fun n : ℕ => n + N
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_right h N
  have hfactor (n : ℕ) := exists_dyadic_factor (hr0 (j n)) (hN (j n) (Nat.le_add_left _ _)).le
  choose k a ha hb heq using hfactor
  refine ⟨j,k,a,hj,?_,fun n => ⟨ha n,hb n⟩,heq⟩
  apply tendsto_atTop.2
  intro K
  have hlim := (hrtop.comp hj.tendsto_atTop).eventually (gt_mem_nhds (dyadicScale_pos K))
  filter_upwards [hlim] with n hn
  by_contra! hbad
  have hmono := dyadicScale_antitone hbad.le
  have hle : dyadicScale (k n) ≤ r (j n) := by
    rw [heq n]
    exact le_mul_of_one_le_right (dyadicScale_pos _).le (ha n)
  exact (not_lt_of_ge (hmono.trans hle)) hn

end TriplePointC
end
