import TriplePointCConfigurationBuild

noncomputable section
namespace TriplePointC.Profile

def fourthResidual (x y z w : ℝ) : ℝ :=
  shockDrop x w - shockDrop x y - shockDrop y z - 2*(w^3-z^3)/3

private theorem mean_sq (x y : ℝ) : (phaseMean x y)^2 = (x^2+y^2)/2 :=
  Real.sq_sqrt (by positivity)

private theorem drop_decreases (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    shockDrop x b < shockDrop x a := by
  let s := phaseMean x a
  let t := phaseMean x b
  have hs : s^2 = (x^2+a^2)/2 := mean_sq _ _
  have ht : t^2 = (x^2+b^2)/2 := mean_sq _ _
  have hb := ha.trans_lt hab
  have hsquare := sq_lt_sq' (by linarith : -b<a) hab
  have hst : s<t := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hprod : 0 ≤ t*s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfac : 0 < t^2+t*s+s^2-x^2 := by
    linarith only [hs,ht,hprod,sq_pos_of_pos hb,sq_nonneg a]
  change (x^2-b^2)*t < (x^2-a^2)*s
  have he : (x^2-a^2)*s - (x^2-b^2)*t = 2*(t-s)*(t^2+t*s+s^2-x^2) := by
    linear_combination 2*s*hs - 2*t*ht
  linarith only [he,mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr hst)) hfac]

private theorem drop_gap {x y z : ℝ} (hz : 0 ≤ z) (hzy : z<y) (hyx : y<x) :
    shockDrop x y + shockDrop y z < shockDrop x z := by
  let A := x^2-y^2
  let B := y^2-z^2
  let j := phaseMean x y
  let k := phaseMean y z
  let r := phaseMean x z
  have hA : 0 < A := sub_pos.mpr (sq_lt_sq' (by linarith) hyx)
  have hB : 0 < B := sub_pos.mpr (sq_lt_sq' (by linarith) hzy)
  have hj : 0 ≤ j := Real.sqrt_nonneg _
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : (A+B)*r^2 = A*j^2+B*k^2 := by
    dsimp only [A,B,j,k,r]
    rw [mean_sq,mean_sq,mean_sq]
    ring
  have hd : (j-k)*(j+k) = (A+B)/2 := by
    dsimp only [A,B,j,k]
    linear_combination mean_sq x y - mean_sq y z
  have h := incoming_gap_lower (R:=j+k+r) hA hB hj hk hr (by linarith) (by linarith)
    (by linarith) hs hd
  have hgap : 0 < (A+B)*r-(A*j+B*k) := by
    by_contra! hn
    linarith only [h,mul_pos (mul_pos hA hB) (add_pos hA hB),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 32*(j+k+r)^3 by positivity) hn]
  dsimp only [shockDrop]
  dsimp only [A,B,j,k,r] at hgap
  linarith only [hgap]

/-- Unique outgoing root for prescribed incoming roots, including the sonic endpoint. -/
theorem fourth_root_exists_unique {x y z : ℝ} (hz : 0 ≤ z) (hzy : z<y) (hyx : y<x) :
    ∃! w : ℝ, w ∈ Set.Ioo z y ∧ fourthResidual x y z w = 0 := by
  let F := fourthResidual x y z
  have lo : 0 < F z := by
    dsimp [F,fourthResidual]
    linarith only [drop_gap hz hzy hyx]
  have hy := hz.trans_lt hzy
  have hsq := sq_lt_sq' (by linarith : -y<z) hzy
  have hp : 0 < shockDrop y z := mul_pos (sub_pos.mpr hsq) (Real.sqrt_pos.2 (by positivity))
  have cube {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a^3 < b^3 := by
    have hb := ha.trans_lt hab
    have hpos : 0 < b^2+b*a+a^2 := by positivity
    nlinarith only [mul_pos (sub_pos.mpr hab) hpos]
  have hc := cube hz hzy
  have hi : F y < 0 := by dsimp [F,fourthResidual]; linarith only [hp,hc]
  have cf : Continuous F := by unfold F fourthResidual shockDrop phaseMean; fun_prop
  obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc' hzy.le cf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F y) (F z) from ⟨hi.le,lo.le⟩)
  have hzw := lt_of_le_of_ne hw.1 (by rintro rfl; linarith)
  have hwy := lt_of_le_of_ne hw.2 (by rintro rfl; linarith)
  have dec {a b : ℝ} (ha : 0 ≤ a) (hab : a<b) : F b < F a := by
    dsimp [F,fourthResidual]
    linarith only [drop_decreases x ha hab,cube ha hab]
  refine ⟨w,⟨⟨hzw,hwy⟩,hw0⟩,?_⟩
  rintro v ⟨hv,hv0⟩
  change F v = 0 at hv0
  rcases lt_trichotomy v w with h|h|h
  · linarith only [dec (hz.trans hv.1.le) h,hw0,hv0]
  · exact h
  · linarith only [dec (hz.trans hzw.le) h,hw0,hv0]

/-- Reconstruct all four states from three ordered incoming roots and one transverse datum. -/
theorem configuration_from_incoming_roots (c : Plane) (e w1 x y z : ℝ)
    (he : e=1 ∨ e= -1) (hz : 0≤z) (hzy : z<y) (hyx : y<x) :
    ∃ w : ℝ, w ∈ Set.Ioo z y ∧ ∃ a : Configuration c,
      a.e=e ∧ a.a3=z ∧ a.a4=w ∧ a.q1=angularState c e x w1 ∧
      a.q2=angularState c e y (w1-shockDrop x y) ∧
      a.q3=angularState c e z (w1-shockDrop x y-shockDrop y z) ∧
      a.q4=angularState c e w (w1-shockDrop x w) := by
  obtain ⟨w,⟨hw,h⟩,_⟩ := fourth_root_exists_unique hz hzy hyx
  refine ⟨w,hw,configuration_from_root_closure c e w1 x y z w he hyx hw.2 hw.1 hz ?_⟩
  unfold fourthResidual at h
  linarith only [h]

end TriplePointC.Profile
