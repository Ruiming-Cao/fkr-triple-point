import TriplePointCPhysicalGreen

noncomputable section
namespace TriplePointC.Profile

open Set MeasureTheory

def fanNormalFlux (c : Plane) (e off : ℝ) (F : State → Plane) (s : ℝ) : ℝ :=
  let w := F (fanState c e off (rayParameter c e 1 s))
  w.2-s*w.1

/-- The slope derivative of the normal flux follows from physical divergence.
    Its two ray-parameter derivatives at (1,s) have ratio -s. -/
theorem fan_normal_derivative {c : Plane} {e off s : ℝ} (he : e ≠ 0) (hs : s ≠ 0)
    {F : State → Plane} (hF : Differentiable ℝ F) (hdiv : fanDiv F c e off 1 s=0) :
    HasDerivAt (fanNormalFlux c e off F)
      (-(F (fanState c e off (rayParameter c e 1 s))).1) s := by
  let t := rayParameter c e 1 s
  let W := fun x => F (fanState c e off x)
  let X := fun x => (W x).1
  let Y := fun x => (W x).2
  let d := 1/(e*s^2)
  have hd : e*s ≠ 0 := mul_ne_zero he hs
  have hfan : Differentiable ℝ (fanState c e off) := by unfold fanState; fun_prop
  have hW : Differentiable ℝ W := hF.comp hfan
  have hX : Differentiable ℝ X := hW.fst
  have hY : Differentiable ℝ Y := hW.snd
  have hp : HasDerivAt (fun x => rayParameter c e x s) (-s*d) 1 := by
    unfold rayParameter
    convert (((hasDerivAt_id (1:ℝ)).neg.sub_const _).div_const (e*s)) using 1
    dsimp [d]
    field_simp [he,hs]
    ring
  have hq : HasDerivAt (fun y => rayParameter c e 1 y) d s := by
    unfold rayParameter
    convert (((hasDerivAt_const s (-1:ℝ)).sub ((hasDerivAt_id s).const_mul (c.2/2))).div
      ((hasDerivAt_id s).const_mul e) hd) using 1
    dsimp [d]
    field_simp [he,hs]
    ring
  have hx := (hX t).hasDerivAt.comp (1:ℝ) hp
  have hy := (hY t).hasDerivAt.comp s hq
  have hxs := (hX t).hasDerivAt.comp s hq
  change deriv (X ∘ fun x => rayParameter c e x s) 1+
    deriv (Y ∘ fun y => rayParameter c e 1 y) s=0 at hdiv
  rw [hx.deriv,hy.deriv] at hdiv
  have h := hy.sub ((hasDerivAt_id s).mul hxs)
  convert h using 1
  change -(X t)=deriv Y t*d-(1*X t+s*(deriv X t*d))
  linear_combination -hdiv

private theorem flux_facts {c : Plane} {e off : ℝ} (he : e=1 ∨ e= -1)
    {F : State → Plane} (hf : F=momentumFlux c ∨ F=constraintFlux ∨ F=entropyFlux c) :
    Differentiable ℝ F ∧ ∀ s : ℝ, s ≠ 0 → fanDiv F c e off 1 s=0 := by
  rcases hf with rfl | rfl | rfl
  · exact ⟨by unfold momentumFlux; fun_prop,
      fun s hs => (fan_physical_divergences c off 1 s he hs).1⟩
  · exact ⟨by unfold constraintFlux; fun_prop,
      fun s hs => (fan_physical_divergences c off 1 s he hs).2.1⟩
  · exact ⟨by unfold entropyFlux; fun_prop,
      fun s hs => (fan_physical_divergences c off 1 s he hs).2.2⟩

private theorem strict_affine_between {a b s k m : ℝ} (hm : m ≠ 0)
    (ha : 0 ≤ m+k*a) (hb : 0 ≤ m+k*b) (has : a<s) (hsb : s<b) : 0<m+k*s := by
  rcases lt_trichotomy k 0 with h | h | h
  · linarith only [hb,mul_lt_mul_of_neg_left hsb h]
  · rw [h,zero_mul,add_zero] at ha ⊢
    exact lt_of_le_of_ne ha hm.symm
  · linarith only [ha,mul_lt_mul_of_pos_left has h]

/-- Membership in the closed fan wedge on the physical line (1,s).
    It consists of just two affine inequalities. -/
def Configuration.inFanWedge {c : Plane} (v : Configuration c) (s : ℝ) : Prop :=
  v.a3*(v.e*s) ≤ -1-c.2/2*s ∧ -1-c.2/2*s ≤ v.a4*(v.e*s)

theorem Configuration.fan_on_open_slope_interval {c : Plane} (v : Configuration c)
    {a b : ℝ} (ha : v.inFanWedge a) (hb : v.inFanWedge b) :
    (∀ s ∈ Icc a b, s ≠ 0) ∧ ∀ s ∈ Ioo a b,
      v.value (1,s)=fanState c v.e v.offset (rayParameter c v.e 1 s) := by
  have hlow (s : ℝ) (hs : s ∈ Ioo a b) : v.a3*(v.e*s) < -1-c.2/2*s := by
    have h := strict_affine_between (k := -c.2/2-v.a3*v.e) (m := -1) (by norm_num)
      (by linarith only [ha.1]) (by linarith only [hb.1]) hs.1 hs.2
    linarith only [h]
  have hhigh (s : ℝ) (hs : s ∈ Ioo a b) : -1-c.2/2*s < v.a4*(v.e*s) := by
    have h := strict_affine_between (k := c.2/2+v.a4*v.e) (m := 1) (by norm_num)
      (by linarith only [ha.2]) (by linarith only [hb.2]) hs.1 hs.2
    linarith only [h]
  constructor
  · intro s hs h
    rcases hs.1.eq_or_lt with he | he
    · have hh := ha.1
      rw [he,h] at hh
      norm_num at hh
    rcases hs.2.eq_or_lt with he' | he'
    · have hh := hb.1
      rw [← he',h] at hh
      norm_num at hh
    have hh := hlow s ⟨he,he'⟩
    rw [h] at hh
    norm_num at hh
  · intro s hs
    have hl := hlow s hs
    have hu := hhigh s hs
    have hY : 0<v.e*s := by
      by_contra! hn
      linarith only [hl,hu,mul_le_mul_of_nonpos_right v.fanOpening.le hn]
    have ht := lt_of_le_of_lt (mul_nonneg v.fanEdge hY.le) hl
    have ho := (mul_neg_of_neg_of_pos (outgoing_slope_negative v) ht).trans hY
    unfold Configuration.value
    dsimp only
    rw [if_neg (not_lt.mpr ht.le),if_neg ht.ne',if_neg (not_lt.mpr ho.le),
      if_neg (not_le.mpr hu),if_pos hl]
    rfl

/-- For each of the three physical weak-test fluxes, two endpoint checks
    imply the Green formula on the actual fan sector. Sonic edges are allowed. -/
theorem Configuration.fanCone_green {c : Plane} (v : Configuration c) {F : State → Plane}
    (hf : F=momentumFlux c ∨ F=constraintFlux ∨ F=entropyFlux c) (φ : Plane → ℝ)
    {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) (ha : v.inFanWedge a) (hb : v.inFanWedge b)
    (hφ : ContDiff ℝ 1 φ) (houter : ∀ s ∈ Icc a b, φ (coneChart (R,s))=0) :
    (∫ z in physicalCone R a b, physicalTest (F ∘ v.value) φ z ∂planeMeasure) =
      ∫ ρ in (0:ℝ)..R, fanNormalFlux c v.e v.offset F b*φ (ρ,ρ*b)-
        fanNormalFlux c v.e v.offset F a*φ (ρ,ρ*a) := by
  have he : v.e ≠ 0 := by rcases v.orientation with he | he <;> rw [he] <;> norm_num
  obtain ⟨hF,hdiv⟩ := flux_facts (off := v.offset) v.orientation hf
  obtain ⟨hn,hvalue⟩ := v.fan_on_open_slope_interval ha hb
  let W := fun s => F (fanState c v.e v.offset (rayParameter c v.e 1 s))
  have hpc : ContinuousOn (fun s => rayParameter c v.e 1 s) (Icc a b) := by
    unfold rayParameter
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.div
      (continuous_const.mul continuous_id).continuousOn (fun s hs => mul_ne_zero he (hn s hs))
  have hfan : Continuous (fanState c v.e v.offset) := by unfold fanState; fun_prop
  have hw : ContinuousOn W (Icc a b) := (hF.continuous.comp hfan).comp_continuousOn hpc
  apply v.physicalCone_green hF.continuous (fun s => (W s).1) (fanNormalFlux c v.e v.offset F)
    φ hR hab hw.fst (hw.snd.sub (continuous_id.continuousOn.mul hw.fst)) _ hφ _ houter
  · intro s hs
    exact fan_normal_derivative he (hn s hs) hF (hdiv s (hn s hs))
  · intro s hs
    rw [hvalue s hs]
    unfold fanNormalFlux W
    simp

end TriplePointC.Profile
