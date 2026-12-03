import TriplePointCGeometry
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC.FrozenRow
open Filter

/-- Signed branch graph: λ=l is the left incoming graph and λ=−l the right. -/
def graph (x₀ U ε width : ℝ) (h : ℝ → ℝ) (y t : ℝ) : ℝ :=
  x₀+U*t-width*(ε-t*h y)/2

theorem graph_jets (x₀ U ε l y t dh : ℝ) (h : ℝ → ℝ)
    (hd : HasDerivAt h dh y) :
    HasDerivAt (fun Y => graph x₀ U ε l h Y t) (l*t*dh/2) y ∧
    HasDerivAt (fun T => graph x₀ U ε l h y T) (U+l*h y/2) t := by
  unfold graph
  constructor
  · convert (hasDerivAt_const y (x₀+U*t)).sub
      ((((hasDerivAt_const y ε).sub (hd.const_mul t)).const_mul l).div_const 2) using 1
    ring
  · convert (((hasDerivAt_id t).const_mul U).const_add x₀).sub
      ((((hasDerivAt_const t ε).sub ((hasDerivAt_id t).mul_const (h y))).const_mul l).div_const 2)
      using 1
    ring

theorem merger_clock (x₀ U ε l y dh : ℝ) (h : ℝ → ℝ) (hd : HasDerivAt h dh y)
    (hh : h y ≠ 0) :
    graph x₀ U ε l h y (ε/h y)=x₀+U*(ε/h y) ∧
    graph x₀ U ε (-l) h y (ε/h y)=x₀+U*(ε/h y) ∧
    HasDerivAt (fun Y => ε/h Y) (-ε*dh/(h y)^2) y := by
  refine ⟨by simp [graph,hh],by simp [graph,hh],?_⟩
  convert (hasDerivAt_const y ε).div hd hh using 1
  ring

/-- If time parametrizes the merger curve, an inverse-clock derivative
    fixes its transverse velocity. The x component follows the centerline. -/
theorem merger_velocity {ε U x₀ t dh cy : ℝ} (y h : ℝ → ℝ)
    (hh : h (y t) ≠ 0) (hε : ε ≠ 0) (hdy : dh ≠ 0)
    (hd : HasDerivAt h dh (y t)) (hy : HasDerivAt y cy t)
    (clock : (fun s => ε/h (y s)) =ᶠ[nhds t] (fun s => s)) :
    cy= -(h (y t))^2/(ε*dh) ∧ HasDerivAt (fun s : ℝ => x₀+U*s) U t := by
  have hclock := (((merger_clock x₀ U ε 0 (y t) dh h hd hh).2.2.comp t hy))
  have hid : HasDerivAt (fun s : ℝ => s) ((-ε*dh/(h (y t))^2)*cy) t :=
    hclock.congr_of_eventuallyEq clock.symm
  have eqv : (-ε*dh/(h (y t))^2)*cy=1 := hid.deriv.symm.trans (hasDerivAt_id t).deriv
  constructor
  · field_simp [hh] at eqv
    apply (eq_div_iff (mul_ne_zero hε hdy)).2
    linear_combination -eqv
  · simpa using ((hasDerivAt_id t).const_mul U).const_add x₀

/-- The same first jet is added to all graph speeds/slopes while preserving
    longitudinal states. Both incoming speed laws force this jet uniquely. -/
theorem incoming_common_drift_iff (U d k w b : ℝ) (hk : k ≠ 0) :
    ((U+d/2+w=(U+d/2)+(b+k)^2) ∧ (U-d/2+w=(U-d/2)+(b-k)^2)) ↔
    b=0 ∧ w=k^2 := by
  constructor
  · rintro ⟨hp,hm⟩
    have hbk : b*k=0 := by linear_combination (hm-hp)/4
    have hb := (mul_eq_zero.mp hbk).resolve_right hk
    refine ⟨hb,?_⟩
    rw [hb,zero_add] at hp
    linarith only [hp]
  · rintro ⟨rfl,rfl⟩
    simp

/-- The curl jump fixes the middle transverse state, and permits equal
    outer transverse states for these symmetric slopes and jump sizes. -/
theorem transverse_jumps (U d k v : ℝ) :
    (v+k*d)-v= -k*(U-(U+d)) ∧ v-(v+k*d)= -(-k)*((U-d)-U) ∧
    v-v= -(0:ℝ)*((U-d)-(U+d)) := by
  constructor
  · ring
  constructor <;> ring

/-- If the envelope slope is constant, a cubic time displacement enforces
    both incoming speed balances over the entire time interval. Its
    derivative is exactly their common squared slope. -/
theorem cubic_drift (l dh t : ℝ) :
    HasDerivAt (fun s : ℝ => l^2*dh^2*s^3/12) ((l*t*dh/2)^2) t := by
  convert (((hasDerivAt_id t).pow 3).const_mul (l^2*dh^2)).div_const 12 using 1
  dsimp
  ring

/-- The frozen outgoing graph has zero uncorrected slope and speed U.
    Its speed condition is incompatible with the two incoming conditions. -/
theorem outgoing_obstruction (U d k : ℝ) (hk : k ≠ 0) :
    ¬ ∃ w b, (U+d/2+w=(U+d/2)+(b+k)^2 ∧ U-d/2+w=(U-d/2)+(b-k)^2) ∧
      U+w=U+b^2 := by
  rintro ⟨w,b,hin,hout⟩
  obtain ⟨rfl,rfl⟩ := (incoming_common_drift_iff U d k w b hk).1 hin
  nlinarith [sq_pos_of_ne_zero hk]

/-- A locally affine envelope admits an exact source-free incoming patch
    after the outer longitudinal states and the interface itself are both
    corrected. The hypotheses cover either incoming branch a=±l. -/
theorem corrected_incoming_patch (x₀ U ε H d l a x y t : ℝ) (ha : a^2=l^2) :
    let f := fun Y T => x₀+U*T+a*(ε-T*(H+d*Y))/2+l^2*d^2*T^3/6
    let u := fun Y T => U-a*(H+d*Y)+l^2*d^2*T^2/2
    let k := fun T => -a*T*d/2
    let v := fun X Y T => -a*d*(X-f Y T)-k T*(u Y T-U)
    HasDerivAt (fun Y => f Y t) (k t) y ∧
    HasDerivAt (fun T => f y T) ((u y t+U)/2+(k t)^2) t ∧
    v (f y t) y t= -k t*(u y t-U) ∧
    HasDerivAt (fun Y => u Y t) (-a*d) y ∧
    HasDerivAt (fun X => v X y t) (-a*d) x ∧
    HasDerivAt (fun T => u y T) (l^2*d^2*t) t ∧
    HasDerivAt (fun Y => v x Y t) (-(l^2*d^2*t)) y := by
  dsimp only
  have env := ((hasDerivAt_id y).const_mul d).const_add H
  have fy := (((((hasDerivAt_const y ε).sub (env.const_mul t)).const_mul a).div_const 2).const_add
    (x₀+U*t)).add_const (l^2*d^2*t^3/6)
  have uy := ((hasDerivAt_const y U).sub (env.const_mul a)).add_const (l^2*d^2*t^2/2)
  have denv := (((hasDerivAt_id t).pow 3).const_mul (l^2*d^2)).div_const 6
  have ft := ((((hasDerivAt_id t).const_mul U).const_add x₀).add (((((hasDerivAt_const t ε).sub
    ((hasDerivAt_id t).mul_const (H+d*y))).const_mul a).div_const 2))).add denv
  have ut := ((((hasDerivAt_id t).pow 2).const_mul (l^2*d^2)).div_const 2).const_add
    (U-a*(H+d*y))
  refine ⟨?_,?_,by ring,?_,?_,?_,?_⟩
  · convert fy using 1
    ring
  · convert ft using 1
    dsimp
    linear_combination (t^2*d^2/4)*ha
  · convert uy using 1
    ring
  · convert (((hasDerivAt_id x).sub_const _).const_mul (-a*d)).sub_const _ using 1
    ring
  · convert ut using 1
    dsimp
    ring
  · convert (((hasDerivAt_const y x).sub fy).const_mul (-a*d)).sub
      ((uy.sub_const U).const_mul (-a*t*d/2)) using 1
    linear_combination (t*d^2)*ha

end TriplePointC.FrozenRow
