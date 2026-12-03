import TriplePointC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

namespace TriplePointC

/-- The actual left/right traces at a regular sheet germ determine its speed. -/
theorem regular_sheet_graph_speed {u v l : Geometry.Point → ℝ}
    {F : Geometry.ChartPoint → Geometry.Space} {t a : ℝ} {q : Geometry.ChartPoint}
    (hs : Geometry.ShockSheet u v l F t a) (hq : q ∈ Geometry.openFace t a)
    {f : Geometry.ChartPoint → ℝ} (hf : Geometry.GraphGerm
      (Geometry.sheetImage F t a) (Geometry.lifted F q) f) :
    let p := Geometry.lifted F q
    let k := fderiv ℝ f (Geometry.yt p) (1,0)
    let s := fderiv ℝ f (Geometry.yt p) (0,1)
    ∃ ul vl ur vr l₀ : ℝ,
      Geometry.SideTrace u v l p {z | z.1.1 < f (Geometry.yt z)} ul vl l₀ ∧
      Geometry.SideTrace u v l p {z | f (Geometry.yt z) < z.1.1} ur vr l₀ ∧
      ur < ul ∧ vr-vl = -k*(ur-ul) ∧ s = (ur+ul)/2+k^2 := by
  dsimp only
  obtain ⟨ul,vl,ur,vr,l₀,hl,hr,hd,hv,hspeed⟩ := hs.2.2.2 q hq f hf
  refine ⟨ul,vl,ur,vr,l₀,hl,hr,hd,hv,?_⟩
  rw [hv] at hspeed
  apply (mul_right_cancel₀ (sub_ne_zero.mpr hd.ne))
  linear_combination hspeed

namespace Profile

/-- This is the physical x-as-a-function-of-y slope of the ray Y=b t
    under the coordinate transform in Profile.Shock. -/
def physicalSlope (c : Plane) (e b : ℝ) : ℝ := -(e+b*(c.2/2))/b

theorem shock_graph_laws {c : Plane} {e b : ℝ} {L R : State}
    (h : Shock c e b L R) :
    b ≠ 0 ∧ R.1 ≠ L.1 ∧
    R.2-L.2 = -(physicalSlope c e b)*(R.1-L.1) ∧
    c.1-physicalSlope c e b*c.2 = (L.1+R.1)/2+(physicalSlope c e b)^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hb : b ≠ 0 := fun hb => by simp [hb] at h₃
  have hd : R.1-L.1 ≠ 0 := fun hd => by simp [hd] at h₃
  let k := physicalSlope c e b
  have hk : b*k = -(e+b*(c.2/2)) := by
    dsimp [k,physicalSlope]
    field_simp
    ring
  have hv : R.2-L.2 = -k*(R.1-L.1) := by
    apply mul_left_cancel₀ hb
    linear_combination h₂ + (R.1-L.1)*hk
  refine ⟨hb,sub_ne_zero.mp hd,hv,?_⟩
  change c.1-k*c.2 = (L.1+R.1)/2+k^2
  apply mul_left_cancel₀ hb
  apply mul_right_cancel₀ hd
  rw [hv] at h₁
  linear_combination -h₁ - (R.1-L.1)*(k+c.2)*hk

/-- The three discontinuities in an allowed configuration have pairwise
    different physical slopes. The rarefaction is needed for the 14/23 case. -/
theorem configuration_three_distinct_slopes {c : Plane} (a : Configuration c) :
    physicalSlope c a.e a.b12 ≠ physicalSlope c a.e a.b23 ∧
    physicalSlope c a.e a.b12 ≠ physicalSlope c a.e a.b14 ∧
    physicalSlope c a.e a.b23 ≠ physicalSlope c a.e a.b14 := by
  obtain ⟨hb₁,_,hv₁,hs₁⟩ := shock_graph_laws a.jump12
  obtain ⟨hb₂,_,_,hs₂⟩ := shock_graph_laws a.jump23
  obtain ⟨_,_,hv₃,hs₃⟩ := shock_graph_laws a.jump14
  have he : a.e ≠ 0 := by rcases a.orientation with he | he <;> rw [he] <;> norm_num
  have hu : a.q1.1 < a.q2.1 := by
    have hj := a.jump12.2.2
    have hb := a.lax12.1
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hb.le (sub_nonpos.mpr h))) hj
  have hf : a.q4.1 < a.q3.1 := by
    have h4 := congrArg Prod.fst a.edge4
    have h3 := congrArg Prod.fst a.edge3
    change sonicValue c-a.a4^2 = a.q4.1 at h4
    change sonicValue c-a.a3^2 = a.q3.1 at h3
    have hs := sq_lt_sq' (by linarith [a.fanOpening,a.fanEdge] : -a.a4 < a.a3) a.fanOpening
    linarith
  refine ⟨?_,?_,?_⟩
  · intro h
    unfold physicalSlope at h
    field_simp [hb₁,hb₂] at h
    have hprod : a.e*(a.b12-a.b23) = 0 := by linear_combination h/4
    exact (mul_ne_zero he (sub_ne_zero.mpr a.incomingOrder.ne')) hprod
  · intro h
    rw [h] at hs₁ hv₁
    have hq : a.q2.1 = a.q4.1 := by linarith
    apply a.distinct24
    apply Prod.ext hq
    rw [hq] at hv₁
    linarith
  · intro h
    rw [h] at hs₂
    linarith

/-- Every nonempty open subinterval of the actual fan curve spans the
    state plane affinely. Four interior samples suffice. -/
theorem fan_observation_rigidity {c : Plane} {e off A B d lo hi : ℝ}
    (he : e ≠ 0) (hi' : lo < hi)
    (h : ∀ t ∈ Set.Ioo lo hi,
      A*(fanState c e off t).1+B*(fanState c e off t).2 = d) :
    A = 0 ∧ B = 0 := by
  let k := (hi-lo)/5
  have hk : 0 < k := by dsimp [k]; linarith
  have hk' : 5*k = hi-lo := by dsimp [k]; ring
  have h₀ := h (lo+k) ⟨by linarith,by linarith⟩
  have h₁ := h (lo+2*k) ⟨by linarith,by linarith⟩
  have h₂ := h (lo+3*k) ⟨by linarith,by linarith⟩
  have h₃ := h (lo+4*k) ⟨by linarith,by linarith⟩
  dsimp [fanState] at h₀ h₁ h₂ h₃
  have hB : B*(e*k^3) = 0 := by linear_combination (h₀-3*h₁+3*h₂-h₃)/4
  have hB' := (mul_eq_zero.mp hB).resolve_right (mul_ne_zero he (pow_ne_zero _ hk.ne'))
  rw [hB'] at h₀ h₁ h₂
  have hA : A*k^2 = 0 := by linear_combination -(h₀-2*h₁+h₂)/2
  exact ⟨(mul_eq_zero.mp hA).resolve_right (pow_ne_zero _ hk.ne'),hB'⟩

/-- Weighted square-mean gap in the two incoming shock strengths.  This
    identity applies in particular to positive weights and nonnegative slopes. -/
theorem incoming_weighted_gap {A B j k r : ℝ} (hw : A+B ≠ 0)
    (hs : (A+B)*r^2 = A*j^2+B*k^2) :
    ((A+B)*r-(A*j+B*k))*(r+(A*j+B*k)/(A+B))*(A+B) = A*B*(j-k)^2 := by
  calc
    _ = (((A+B)*r)^2-(A*j+B*k)^2) := by field_simp [hw]; ring
    _ = _ := by linear_combination (A+B)*hs

end Profile
end TriplePointC
