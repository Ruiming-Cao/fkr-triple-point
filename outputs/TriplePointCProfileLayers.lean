import TriplePointCFanGreen

noncomputable section
namespace TriplePointC.Profile
open Set MeasureTheory

private theorem shock_layer_test {x y p e b : ℝ} (hb : b < 0) :
    x ≤ (-p-e/b)*y ↔ b*(-x-p*y) ≤ e*y := by
  calc
    x ≤ (-p-e/b)*y ↔ (e*y)/b ≤ -x-p*y := by
      rw [sub_mul, div_mul_eq_mul_div, neg_mul]
      constructor <;> intro h <;> linarith
    _ ↔ b*(-x-p*y) ≤ e*y := by rw [div_le_iff_of_neg hb, mul_comm b]

private theorem layer_integral_low {l h w : ℝ} (hlh : l ≤ h) (hw : w ≤ l)
    (d : ℝ → ℝ) : (∫ s in l..h, if s ≤ w then d s else 0) = 0 := by
  rw [intervalIntegral.integral_of_le hlh]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  exact if_neg (not_le.mpr (hw.trans_lt hs.1))

private theorem layer_integral_high {l h w : ℝ} (hlh : l ≤ h) (hw : h ≤ w)
    (d : ℝ → ℝ) : (∫ s in l..h, if s ≤ w then d s else 0) = ∫ s in l..h, d s := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hlh] at hs
  exact if_pos (hs.2.trans hw)

/-- The exact flux layers on the side containing both incoming rays.
The variable layer endpoint is the fan coordinate, including a sonic edge. -/
theorem Configuration.layer_pos {c : Plane} (a : Configuration c) (F : State → ℝ)
    (d : ℝ → ℝ)
    (hprim : ∀ t ∈ Icc a.a3 a.a4, (∫ s in a.a3..t, d s) =
      F (fanState c a.e a.offset t) - F a.q3)
    (z : Plane) (hy : 0 < a.e*z.2) :
    F (a.value z) = F a.q1+
      (if z.1 ≤ (-c.2/2-a.e/a.b12)*z.2 then F a.q2-F a.q1 else 0)+
      (if z.1 ≤ (-c.2/2-a.e/a.b23)*z.2 then F a.q3-F a.q2 else 0)+
      ∫ s in a.a3..a.a4, if z.1 ≤ (-c.2/2-a.e*s)*z.2 then d s else 0 := by
  let t := -z.1-c.2/2*z.2
  let Y := a.e*z.2
  change 0 < Y at hy
  have hshock (b : ℝ) (hb : b<0) : z.1 ≤ (-c.2/2-a.e/b)*z.2 ↔ b*t≤Y := by
    simpa [t,Y,neg_div] using (shock_layer_test (x:=z.1) (y:=z.2) (p:=c.2/2) (e:=a.e) hb)
  have hr (s : ℝ) : z.1 ≤ (-c.2/2-a.e*s)*z.2 ↔ s≤t/Y := by
    rw [le_div_iff₀ hy]
    dsimp [t,Y]
    constructor <;> intro h <;> nlinarith only [h]
  simp only [hshock _ a.lax12.1,hshock _ a.lax23.1,hr]
  unfold Configuration.value
  change F (if t<0 then (if Y<a.b12*t then a.q1 else if Y<a.b23*t then a.q2 else a.q3)
    else if t=0 then (if Y<0 then a.q1 else a.q3) else if Y<a.b14*t then a.q1
    else if a.a4*Y≤t then a.q4 else if a.a3*Y<t then fanState c a.e a.offset (t/Y) else a.q3) = _
  have order := a.fanOpening.le
  by_cases ht : t<0
  · rw [if_pos ht,layer_integral_low order ((div_nonpos_of_nonpos_of_nonneg ht.le hy.le).trans a.fanEdge)]
    have horder := mul_lt_mul_of_neg_right a.incomingOrder ht
    split_ifs <;> linarith
  · have h12 : a.b12*t≤Y := (mul_nonpos_of_nonpos_of_nonneg a.lax12.1.le (le_of_not_gt ht)).trans hy.le
    have h23 : a.b23*t≤Y := (mul_nonpos_of_nonpos_of_nonneg a.lax23.1.le (le_of_not_gt ht)).trans hy.le
    have h14 : a.b14*t≤Y := (mul_nonpos_of_nonpos_of_nonneg (outgoing_slope_negative a).le (le_of_not_gt ht)).trans hy.le
    rw [if_neg ht,if_pos h12,if_pos h23]
    by_cases h0 : t=0
    · rw [if_pos h0, if_neg (not_lt.mpr hy.le), h0, zero_div,layer_integral_low order a.fanEdge]
      ring
    · rw [if_neg h0, if_neg (not_lt.mpr h14)]
      by_cases h4 : a.a4*Y≤t
      · rw [if_pos h4, layer_integral_high order ((le_div_iff₀ hy).mpr h4),
          hprim _ ⟨order,le_rfl⟩,a.edge4]
        ring
      · rw [if_neg h4]
        by_cases h3 : a.a3*Y<t
        · rw [if_pos h3]
          have hi : t/Y ∈ Icc a.a3 a.a4 := ⟨(le_div_iff₀ hy).mpr h3.le,
            (div_le_iff₀ hy).mpr (le_of_not_ge h4)⟩
          have he := intervalIntegral.integral_indicator (f:=d) (μ:=(volume : Measure ℝ)) hi
          change (∫ s in a.a3..a.a4, if s≤t/Y then d s else 0) = _ at he
          rw [he,hprim _ hi]
          ring
        · rw [if_neg h3, layer_integral_low order ((div_le_iff₀ hy).mpr (le_of_not_gt h3))]
          ring

/-- The opposite transverse half-plane contains exactly the outgoing shock. -/
theorem Configuration.layer_neg {c : Plane} (a : Configuration c) (F : State → ℝ)
    (z : Plane) (hy : a.e*z.2<0) :
    F (a.value z) = F a.q1+
      (if z.1 ≤ (-c.2/2-a.e/a.b14)*z.2 then F a.q4-F a.q1 else 0) := by
  let t := -z.1-c.2/2*z.2
  let Y := a.e*z.2
  change Y < 0 at hy
  have hb := outgoing_slope_negative a
  have h : z.1 ≤ (-c.2/2-a.e/a.b14)*z.2 ↔ a.b14*t≤Y := by
    simpa [t,Y,neg_div] using (shock_layer_test (x:=z.1) (y:=z.2) (p:=c.2/2) (e:=a.e) hb)
  simp only [h]
  unfold Configuration.value
  change F (if t<0 then (if Y<a.b12*t then a.q1 else if Y<a.b23*t then a.q2 else a.q3)
    else if t=0 then (if Y<0 then a.q1 else a.q3) else if Y<a.b14*t then a.q1
    else if a.a4*Y≤t then a.q4 else if a.a3*Y<t then fanState c a.e a.offset (t/Y) else a.q3) = _
  by_cases ht : t<0
  · rw [if_pos ht, if_pos (hy.trans (mul_pos_of_neg_of_neg a.lax12.1 ht)),
        if_neg (not_le.mpr (hy.trans (mul_pos_of_neg_of_neg hb ht))),add_zero]
  · rw [if_neg ht]
    by_cases h0 : t=0
    · rw [if_pos h0,if_pos hy,h0,mul_zero,if_neg (not_le.mpr hy),add_zero]
    · rw [if_neg h0]
      have h4 : a.a4*Y≤t := (mul_nonpos_of_nonneg_of_nonpos
        (a.fanEdge.trans a.fanOpening.le) hy.le).trans (le_of_not_gt ht)
      rw [if_pos h4]
      split_ifs <;> linarith

/-- Absolute integrability of each physical test-gradient component. -/
theorem plane_test_component_integrable (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (w : Plane) :
    Integrable (fun z => fderiv ℝ φ z w) planeMeasure := by
  letI : IsFiniteMeasureOnCompacts planeMeasure := by unfold planeMeasure; infer_instance
  exact ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ w)

end TriplePointC.Profile
