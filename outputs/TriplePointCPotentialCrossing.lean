import TriplePointCScaleCrossing
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity

noncomputable section
namespace TriplePointC
open Set Filter
open scoped NNReal

/-- Every level crossing on a Lipschitz strip pays its endpoint value differences
    in horizontal distance. No monotonicity of the potential is needed. -/
theorem potential_crossing_margins {f : ℝ → ℝ} {a b y ℓ : ℝ} {K : ℝ≥0}
    (hK : 0 < (K:ℝ)) (h : LipschitzOnWith K f (Icc a b)) (hy : y∈Icc a b) (he : f y=ℓ) :
    (ℓ-f a)/(K:ℝ) ≤ y-a ∧ (f b-ℓ)/(K:ℝ) ≤ b-y := by
  have hab := hy.1.trans hy.2
  have left := h.dist_le_mul y hy a (left_mem_Icc.mpr hab)
  have right := h.dist_le_mul b (right_mem_Icc.mpr hab) y hy
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.1),he] at left
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.2),he] at right
  exact ⟨(div_le_iff₀ hK).mpr (by linarith only [left,le_abs_self (ℓ-f a),mul_comm (K:ℝ) (y-a)]),
    (div_le_iff₀ hK).mpr (by linarith only [right,le_abs_self (f b-ℓ),mul_comm (K:ℝ) (b-y)])⟩

/-- Any strictly intermediate fraction of the guaranteed gap occurs strictly inside
    the strip, with uniform margins also when the actual gap exceeds m. -/
theorem potential_interior_level {f : ℝ → ℝ} {a b m θ : ℝ} {K : ℝ≥0}
    (hab : a≤b) (hK : 0 < (K:ℝ)) (h : LipschitzOnWith K f (Icc a b))
    (hm : 0<m) (hj : m≤f b-f a) (hθ : θ∈Ioo 0 1) :
    ∃ y∈Ioo a b, f y=f a+θ*m ∧ θ*m/(K:ℝ) ≤ y-a ∧ (1-θ)*m/(K:ℝ) ≤ b-y := by
  have hlo : 0<θ*m := mul_pos hθ.1 hm
  have hup : 0<(1-θ)*m := mul_pos (sub_pos.mpr hθ.2) hm
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hab h.continuousOn
    (show f a+θ*m∈Icc (f a) (f b) from ⟨by linarith,by nlinarith only [hj,hup]⟩)
  obtain ⟨hl,hr⟩ := potential_crossing_margins hK h hy he
  have hl' : θ*m/(K:ℝ) ≤ y-a := by simpa using hl
  have hr' : (1-θ)*m/(K:ℝ) ≤ b-y :=
    (div_le_div_of_nonneg_right (by nlinarith only [hj]) hK.le).trans hr
  exact ⟨y,⟨by linarith only [hl',div_pos hlo hK],by linarith only [hr',div_pos hup hK]⟩,he,hl',hr'⟩

/-- Two levels admit crossings in the prescribed order, even for a highly
    nonmonotone potential. Their separation is at least the level difference / K. -/
theorem potential_ordered_crossings {f : ℝ → ℝ} {a b l₁ l₂ : ℝ} {K : ℝ≥0}
    (hab : a≤b) (hK : 0 < (K:ℝ)) (h : LipschitzOnWith K f (Icc a b))
    (ha : f a<l₁) (hl : l₁<l₂) (hb : l₂<f b) :
    ∃ y₁ y₂, a<y₁ ∧ y₁<y₂ ∧ y₂<b ∧ f y₁=l₁ ∧ f y₂=l₂ ∧ (l₂-l₁)/(K:ℝ) ≤ y₂-y₁ := by
  obtain ⟨y₂,hy₂,he₂⟩ := intermediate_value_Icc hab h.continuousOn
    (show l₂∈Icc (f a) (f b) from ⟨(ha.trans hl).le,hb.le⟩)
  have hsub : Icc a y₂ ⊆ Icc a b := Icc_subset_Icc_right hy₂.2
  obtain ⟨y₁,hy₁,he₁⟩ := intermediate_value_Icc hy₂.1 (h.continuousOn.mono hsub)
    (show l₁∈Icc (f a) (f y₂) from ⟨ha.le,he₂ ▸ hl.le⟩)
  have hd := h.dist_le_mul y₂ hy₂ y₁ (hsub hy₁)
  rw [Real.dist_eq,Real.dist_eq,he₂,he₁,abs_of_nonneg (sub_nonneg.mpr hl.le),
    abs_of_nonneg (sub_nonneg.mpr hy₁.2)] at hd
  have hsep : (l₂-l₁)/(K:ℝ) ≤ y₂-y₁ := (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hd)
  refine ⟨y₁,y₂,lt_of_le_of_ne hy₁.1 ?_,by linarith only [hsep,div_pos (sub_pos.mpr hl) hK],
    lt_of_le_of_ne hy₂.2 ?_,he₁,he₂,hsep⟩
  · intro eq
    exact ha.ne (eq ▸ he₁)
  · intro eq
    exact hb.ne (eq ▸ he₂.symm)

/-- Every scale has a crossing with the same interior buffer. The compact cluster
    lemma gives a fixed interior point approached by crossings at unbounded scales. -/
theorem potential_interior_cluster {f : ℕ → ℝ → ℝ} {a b m θ : ℝ} {K : ℝ≥0}
    (hab : a≤b) (hK : 0 < (K:ℝ)) (h : ∀ n, LipschitzOnWith K (f n) (Icc a b))
    (hm : 0<m) (hj : ∀ n, m≤f n b-f n a) (hθ : θ∈Ioo 0 1) :
    ∃ y∈Icc (a+θ*m/(K:ℝ)) (b-(1-θ)*m/(K:ℝ)),
      y∈ScaleCrossing.clusterSet (fun n => {z | z∈Ioo a b ∧ f n z=f n a+θ*m}) := by
  apply ScaleCrossing.compact_hits_cluster isCompact_Icc
  intro n
  obtain ⟨y,hy,he,hl,hr⟩ := potential_interior_level hab hK (h n) hm (hj n) hθ
  exact ⟨y,⟨by linarith only [hl],by linarith only [hr]⟩,hy,he⟩

/-- Choosing a smoothing radius sqrt(d) produces a square-root time modulus
    for 0 ≤ d ≤ 1. Only the coefficient of the linear-time term needs a sign. -/
theorem potential_time_smoothing_modulus {D d A B C : ℝ} (hd : 0≤d) (h₁ : d≤1) (hB : 0≤B)
    (h : D≤A*Real.sqrt d+B*d+C*Real.sqrt d) :
    D≤(A+B+C)*Real.sqrt d := by
  have hr : Real.sqrt d≤1 := by simpa using Real.sqrt_le_sqrt h₁
  have hsmall : d≤Real.sqrt d := by
    nlinarith only [Real.sq_sqrt hd,mul_nonneg (Real.sqrt_nonneg d) (sub_nonneg.mpr hr)]
  linarith only [h,mul_le_mul_of_nonneg_left hsmall hB]

end TriplePointC

