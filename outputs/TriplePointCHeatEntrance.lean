import TriplePointCModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TriplePointC
open MeasureTheory Set Filter
open scoped Topology

/-- The actual initial velocity is nonnegative everywhere and vanishes upstream. -/
theorem initial_row_sign {d : Data} (hd : IsData d) (y : ℝ) :
    (∀ z, 0 ≤ initialU d (z,y)) ∧ (∀ z, 0 ≤ z → initialU d (z,y)=0) := by
  have zero (z : ℝ) (hz : 0 ≤ z) : initialU d (z,y)=0 := by
    have hnot : (z,y) ∉ tsupport d.seed := fun h => (not_lt_of_ge hz) (hd.2.2.1 h).1
    have hloc := (not_mem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (show Tendsto (fun x : ℝ => (x,y)) (𝓝 z) (𝓝 (z,y)) from
        (continuous_id.prodMk continuous_const).continuousAt)
    have hh : deriv (fun x => d.seed (x,y)) z = 0 := by
      change (fun x => d.seed (x,y)) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) at hloc
      rw [hloc.deriv_eq,deriv_const]
    simp [initialU,planarU,not_lt.mpr hz,sx,hh]
  refine ⟨?_,zero⟩
  intro z
  rcases lt_or_ge z 0 with hz|hz
  · obtain ⟨M,hM,hm⟩ := hd.2.2.2.2.1
    have hlow := (abs_le.mp (hm (z,y))).1
    simp only [initialU,planarU,if_pos hz,zndH]
    linarith only [hM,hlow,Real.sqrt_nonneg (1-d.planarProgress z)]
  · rw [zero _ hz]

private def factor (ν x h z : ℝ) : ℝ := Real.exp (-(2*(x-z)*h+h^2)/(4*ν))

private theorem shifted_kernel (ν x h z : ℝ) :
    heatKernel ν (x+h-z)=factor ν x h z*heatKernel ν (x-z) := by
  unfold heatKernel factor
  rw [← mul_div_assoc,← Real.exp_add]
  congr 2
  ring

/-- The kernel gives a quantitative upstream decrease even for a row whose
    underlying data need not be monotone behind the front. -/
theorem upstream_heat_decay {d : Data} (hd : IsData d) {ν : ℝ} (hν : 0 < ν) (y : ℝ)
    (h0 : 0 < heatRow ν (initialU d) (0,y)) :
    ContinuousOn (fun x => heatRow ν (initialU d) (x,y)) (Ici 0) ∧
    ∀ x h : ℝ, 0 ≤ x → 0 ≤ h →
      heatRow ν (initialU d) (x+h,y) ≤
        Real.exp (-(2*x*h+h^2)/(4*ν))*heatRow ν (initialU d) (x,y) := by
  let J := fun x z : ℝ => heatKernel ν (x-z)*initialU d (z,y)
  obtain ⟨hu,hu0⟩ := initial_row_sign hd y
  have hpos (x z : ℝ) : 0 ≤ J x z := by
    dsimp only [J,heatKernel]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (hu z)
  have hshift (x h z : ℝ) : J (x+h) z=factor ν x h z * J x z := by
    dsimp [J]; rw [shifted_kernel,mul_assoc]
  have hle (x h z : ℝ) (hh : 0 ≤ h) : J (x+h) z ≤ Real.exp (-(2*x*h+h^2)/(4*ν))*J x z := by
    by_cases hz : 0 ≤ z
    · simp [J,hu0 _ hz]
    rw [hshift]
    apply mul_le_mul_of_nonneg_right _ (hpos _ _)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hh]
  have hi : Integrable (J 0) := by
    by_contra h
    exact h0.ne' (integral_undef h)
  have hdom (x z : ℝ) (hx : 0 ≤ x) : J x z ≤ J 0 z := by
    have h := hle 0 x z hx
    simp only [zero_add, mul_zero,zero_mul] at h
    have he : Real.exp (-(x^2)/(4*ν)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact h.trans ((mul_le_mul_of_nonneg_right he (hpos _ _)).trans_eq (one_mul _))
  have hm (x : ℝ) : AEStronglyMeasurable (J x) := by
    have eq : J x=fun z => factor ν 0 x z*J 0 z := by
      funext z
      simpa only [zero_add] using hshift 0 x z
    rw [eq]
    exact (show Continuous (factor ν 0 x) by unfold factor; fun_prop).aestronglyMeasurable.mul hi.1
  have hint (x : ℝ) (hx : 0 ≤ x) : Integrable (J x) := by
    apply hi.mono' (hm x)
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hpos _ _)]; exact hdom x z hx
  constructor
  · refine continuousOn_of_dominated (F:=J) (bound:=J 0) (fun x _ => hm x) ?_ hi ?_
    · intro x hx
      exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hpos _ _)]; exact hdom x z hx
    · apply Eventually.of_forall
      intro z
      exact (show Continuous (fun x => J x z) by dsimp [J,heatKernel]; fun_prop).continuousOn
  · intro x h hx hh
    change (∫ z, J (x+h) z) ≤ _ * ∫ z, J x z
    rw [← integral_const_mul]
    exact integral_mono (hint _ (add_nonneg hx hh)) ((hint _ hx).const_mul _) (fun z => hle x h z hh)

/-- When the smoothed velocity at the initial front exceeds a positive level,
    there is exactly one positive crossing of that level. -/
theorem unique_upstream_heat_level {d : Data} (hd : IsData d) {ν : ℝ} (hν : 0 < ν)
    (y : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hfront : ℓ < heatRow ν (initialU d) (0,y)) :
    ∃! b : ℝ, 0 < b ∧ heatRow ν (initialU d) (b,y)=ℓ := by
  let U := fun x => heatRow ν (initialU d) (x,y)
  change ℓ < U 0 at hfront
  obtain ⟨hc,hdec⟩ := upstream_heat_decay hd hν y (hℓ.trans hfront)
  change ContinuousOn U (Ici 0) at hc
  change ∀ x h : ℝ, 0 ≤ x → 0 ≤ h → U (x+h) ≤ _ * U x at hdec
  let t := U 0 / ℓ
  let R := Real.sqrt (4*ν*t)
  have ht : 0 < t := div_pos (hℓ.trans hfront) hℓ
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hs : R^2=4*ν*t := Real.sq_sqrt (by positivity)
  have hcoef : -(2*0*R+R^2)/(4*ν) = -t := by rw [hs]; field_simp; ring
  have hfar : U R < ℓ := by
    have h := hdec 0 R le_rfl hR.le
    rw [zero_add,hcoef,Real.exp_neg] at h
    apply h.trans_lt
    rw [inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _)]
    have he : t < Real.exp t := lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)
    have he' := mul_lt_mul_of_pos_right he hℓ
    have hcancel : t*ℓ=U 0 := div_mul_cancel₀ _ hℓ.ne'
    linarith only [he',hcancel]
  obtain ⟨b,hb,heq⟩ := intermediate_value_Icc' hR.le (hc.mono (fun _ h => h.1))
    (show ℓ ∈ Icc (U R) (U 0) from ⟨hfar.le,hfront.le⟩)
  have hbpos : 0 < b := lt_of_le_of_ne hb.1 (by rintro rfl; linarith)
  have strict {x z : ℝ} (hx : 0 ≤ x) (hxz : x<z) (hxl : U x=ℓ) : U z<ℓ := by
    have h := hdec x (z-x) hx (sub_nonneg.mpr hxz.le)
    rw [show x+(z-x)=z by ring,hxl] at h
    have hpos : 0 < 2*x*(z-x)+(z-x)^2 := by
      have hp := sub_pos.mpr hxz
      positivity
    have he : Real.exp (-(2*x*(z-x)+(z-x)^2)/(4*ν)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (by positivity))
    exact h.trans_lt ((mul_lt_mul_of_pos_right he hℓ).trans_eq (one_mul _))
  refine ⟨b,⟨hbpos,heq⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  change U z=ℓ at hz'
  rcases lt_trichotomy z b with h|h|h
  · exact False.elim ((strict hz.le h hz').ne heq)
  · exact h
  · exact False.elim ((strict hbpos.le h heq).ne hz')

/-- A finite-viscosity upper bound on the square of the crossing distance. -/
theorem upstream_heat_level_distance {d : Data} (hd : IsData d) {ν : ℝ} (hν : 0 < ν)
    (y : ℝ) {ℓ b : ℝ} (hℓ : 0 < ℓ) (hb : 0 ≤ b)
    (hfront : ℓ < heatRow ν (initialU d) (0,y))
    (hcross : heatRow ν (initialU d) (b,y)=ℓ) :
    b^2 ≤ 4*ν*Real.log (heatRow ν (initialU d) (0,y)/ℓ) := by
  let u := heatRow ν (initialU d) (0,y)
  let t := b^2/(4*ν)
  have h := (upstream_heat_decay hd hν y (hℓ.trans hfront)).2 0 b le_rfl hb
  simp only [zero_add,mul_zero,zero_mul,hcross,neg_div] at h
  change ℓ ≤ Real.exp (-t)*u at h
  have he : Real.exp t*ℓ ≤ u := calc
    _ ≤ Real.exp t*(Real.exp (-t)*u) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have ht := (Real.le_log_iff_exp_le (div_pos (hℓ.trans hfront) hℓ)).mpr ((le_div_iff₀ hℓ).mpr he)
  exact ((div_le_iff₀ (show 0 < 4*ν by positivity)).mp ht).trans_eq (mul_comm _ _)

end TriplePointC
