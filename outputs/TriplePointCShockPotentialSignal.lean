import TriplePointShockGap

noncomputable section
namespace TriplePointC
open MeasureTheory Filter Set
open scoped Topology NNReal

/-- Tangential derivative of the row-potential difference from a single trace. -/
def rowPotentialRate (c U Z ΛW ΛZ : ℝ) : ℝ :=
  -(U^2-Z^2+ΛW-ΛZ)/2+c*(U-Z)

/-- The defect in matching the two sides splits exactly into the RH defect
    and a possible jump in progress. -/
theorem potential_sided_defect (c L R Z ΛL ΛR ΛZ : ℝ) :
    rowPotentialRate c L Z ΛL ΛZ-rowPotentialRate c R Z ΛR ΛZ =
      (L-R)*(c-(L+R)/2)-(ΛL-ΛR)/2 := by
  dsimp [rowPotentialRate]
  ring

theorem potential_shock_tangent (L R Z ΛW ΛZ : ℝ) :
    let c := (L+R)/2
    rowPotentialRate c L Z ΛW ΛZ = rowPotentialRate c R Z ΛW ΛZ ∧
    rowPotentialRate c L Z ΛW ΛZ = ((Z-c)^2-(L-R)^2/4-(ΛW-ΛZ))/2 := by
  dsimp [rowPotentialRate]
  constructor <;> ring

/-- Quantitative transfer to a shock curve from an offset Lipschitz path. One needs
    the two endpoint errors and an L¹ error in the tangential trace, without a
    differentiability assumption on the limiting potential along the discontinuity. -/
theorem shifted_potential_endpoint_error {a b M₀ M₁ : ℝ} {K : ℝ≥0}
    (hab : a≤b) (P v g : ℝ → ℝ) (hP : LipschitzOnWith K P (Icc a b))
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt P (v t) t)
    (hg : IntervalIntegrable g volume a b) :
    |M₁-M₀-(∫ t in a..b, g t)| ≤ |M₁-P b|+|P a-M₀|+(∫ t in a..b, |v t-g t|) := by
  obtain ⟨hv,hint⟩ := TriplePoint.lipschitz_path_integral hab hP hm hd
  have he : M₁-M₀-(∫ t in a..b, g t) =
      (M₁-P b)+(P a-M₀)+(∫ t in a..b, v t-g t) := by
    rw [intervalIntegral.integral_sub hv hg,hint]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (intervalIntegral.abs_integral_le_integral_abs hab))

/-- Window signal for a Lipschitz potential trace. The budget may be any integrable
    majorant of the squared speed mismatch minus the signed progress mismatch. -/
theorem shock_potential_window {a b j : ℝ} {K : ℝ≥0} (hab : a≤b) (hj : 0≤j)
    (P v L R Z ΛW ΛZ cost : ℝ → ℝ)
    (hP : LipschitzOnWith K P (Icc a b))
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt P (v t) t)
    (hcost : IntervalIntegrable cost volume a b)
    (hrow : ∀ᵐ t ∂volume.restrict (Ioc a b),
      v t=rowPotentialRate ((L t+R t)/2) (L t) (Z t) (ΛW t) (ΛZ t) ∧
      j≤L t-R t ∧ (Z t-(L t+R t)/2)^2-(ΛW t-ΛZ t)≤cost t) :
    j^2*(b-a)/4 ≤ (∫ t in a..b, cost t)+2*(P a-P b) := by
  obtain ⟨hv,hint⟩ := TriplePoint.lipschitz_path_integral hab hP hm hd
  have hjconst : IntervalIntegrable (fun _ : ℝ => j^2/4) volume a b := intervalIntegrable_const
  have hc : IntervalIntegrable (fun t => cost t- j^2/4) volume a b := hcost.sub hjconst
  have htwo : IntervalIntegrable (fun t => 2*v t) volume a b := hv.const_mul 2
  have cmp : (∫ t in a..b, 2*v t) ≤ (∫ t in a..b, cost t-j^2/4) := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply integral_mono_ae htwo.1 hc.1
    filter_upwards [hrow] with t ht
    obtain ⟨ht,hj',hh⟩ := ht
    have he := (potential_shock_tangent (L t) (R t) (Z t) (ΛW t) (ΛZ t)).2
    linarith only [he,ht,hh,pow_le_pow_left₀ hj hj' 2]
  rw [intervalIntegral.integral_const_mul,hint,intervalIntegral.integral_sub hcost hjconst,
    intervalIntegral.integral_const,smul_eq_mul] at cmp
  linarith only [cmp]

/-- If the observed endpoint potential is already small, the same identity forces
    a positive integrated speed/progress mismatch on the tracked shock. -/
theorem shock_potential_signal_alternative {J C P₀ P₁ : ℝ} (h : J≤C+2*(P₀-P₁)) :
    J/2≤C ∨ J/8≤max |P₀| |P₁| := by
  by_cases hc : J/2≤C
  · exact Or.inl hc
  · right
    linarith only [h,lt_of_not_ge hc,le_abs_self P₀,neg_le_abs P₁,
      le_max_left |P₀| |P₁|,le_max_right |P₀| |P₁|]

theorem late_shock_window_budget :
    (0.00234:ℝ)^2*((1/14:ℝ)-1/16)/8 > 0.00000000611 := by norm_num

/-- Two ordered footpoints straddling a point in the shoulder interval either
    hit that interval or reach distance b from every prescribed reference foot. -/
theorem shock_footpoint_distance {a b h l r : ℝ} (hh : h∈Icc (a-b) (a+b))
    (hl : l≤h) (hr : h≤r) (hlo : l∉Icc (a-b) (a+b)) (hro : r∉Icc (a-b) (a+b))
    (x₀ : ℝ) : b≤|l-x₀| ∨ b≤|r-x₀| := by
  have hleft : l<a-b := lt_of_not_ge fun H => hlo ⟨H,hl.trans hh.2⟩
  have hright : a+b<r := lt_of_not_ge fun H => hro ⟨hh.1.trans hr,H⟩
  rcases le_total x₀ a with hx|hx
  · right
    linarith only [hright,hx,le_abs_self (r-x₀)]
  · left
    linarith only [hleft,hx,neg_le_abs (l-x₀)]

/-- Either the initial-area estimate at an inner foot or the kinetic estimate
    at a far foot yields a lower bound on the maximum available action. -/
theorem shock_footpoint_action {a b h l r x₀ A K err M : ℝ} (F : ℝ → ℝ)
    (hh : h∈Icc (a-b) (a+b)) (hl : l≤h) (hr : h≤r)
    (inner : ∀ x, x=l ∨ x=r → x∈Icc (a-b) (a+b) → A≤F x)
    (far : ∀ x, x=l ∨ x=r → b≤|x-x₀| → K≤F x)
    (compare : max (F l) (F r)-err≤M) : min A K-err≤M := by
  have hmax : min A K≤max (F l) (F r) := by
    by_cases hlin : l∈Icc (a-b) (a+b)
    · exact (min_le_left A K).trans ((inner l (Or.inl rfl) hlin).trans (le_max_left _ _))
    by_cases hrin : r∈Icc (a-b) (a+b)
    · exact (min_le_left A K).trans ((inner r (Or.inr rfl) hrin).trans (le_max_right _ _))
    rcases shock_footpoint_distance hh hl hr hlin hrin x₀ with H|H
    · exact (min_le_right A K).trans ((far l (Or.inl rfl) H).trans (le_max_left _ _))
    · exact (min_le_right A K).trans ((far r (Or.inr rfl) H).trans (le_max_right _ _))
  linarith only [hmax,compare]

theorem shock_footpoint_signal_margin :
    0.0000025 < min (0.00000303:ℝ) 0.00000333-0.00000049 := by norm_num

end TriplePointC

