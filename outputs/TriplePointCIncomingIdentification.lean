import TriplePointCFourthRoot

noncomputable section
namespace TriplePointC.Profile

/-- The fourth-root residual is injective on its entire nonnegative branch. -/
theorem fourth_residual_strictAnti (x y z : ℝ) :
    StrictAntiOn (fourthResidual x y z) (Set.Ici 0) := by
  intro a ha b _ hab
  change 0≤a at ha
  have hb := ha.trans_lt hab
  let s := phaseMean x a
  let t := phaseMean x b
  have hs : s^2=(x^2+a^2)/2 := Real.sq_sqrt (by positivity)
  have ht : t^2=(x^2+b^2)/2 := Real.sq_sqrt (by positivity)
  have hst : s<t := Real.sqrt_lt_sqrt (by positivity) (by
    linarith only [sq_lt_sq' (show -b<a by linarith) hab])
  have hprod : 0≤t*s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfac : 0<t^2+t*s+s^2-x^2 := by
    linarith only [hs,ht,hprod,sq_pos_of_pos hb,sq_nonneg a]
  have heq : (x^2-a^2)*s-(x^2-b^2)*t=2*(t-s)*(t^2+t*s+s^2-x^2) := by
    linear_combination 2*s*hs-2*t*ht
  have hd : shockDrop x b<shockDrop x a := by
    change (x^2-b^2)*t<(x^2-a^2)*s
    linarith only [heq,mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr hst)) hfac]
  have hpos : 0<b^2+b*a+a^2 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (mul_nonneg hb.le ha)) (sq_nonneg a)
  have hc : a^3<b^3 := by nlinarith only [mul_pos (sub_pos.mpr hab) hpos]
  unfold fourthResidual
  linarith only [hd,hc]

/-- The actual fan edge belongs to the interval used by the fourth-root
    construction, and solves precisely its matching equation. -/
theorem configuration_fourth_root_data {c : Plane} (A : Configuration c) :
    A.a4 ∈ Set.Ioo A.a3 (root c A.q2) ∧
    fourthResidual (root c A.q1) (root c A.q2) A.a3 A.a4=0 := by
  let x := root c A.q1
  let y := root c A.q2
  let z := A.a3
  let w := A.a4
  have x2 : x^2=sonicValue c-A.q1.1 := Real.sq_sqrt (sub_nonneg.mpr A.hyperbolic1.le)
  have y2 : y^2=sonicValue c-A.q2.1 := Real.sq_sqrt (sub_nonneg.mpr A.hyperbolic2.le)
  have z0 := A.fanEdge
  have w0 := z0.trans A.fanOpening.le
  have e3 := congrArg Prod.fst A.edge3
  have e4 := congrArg Prod.fst A.edge4
  change sonicValue c-z^2=A.q3.1 at e3
  change sonicValue c-w^2=A.q4.1 at e4
  have zroot : root c A.q3=z := by
    unfold root
    rw [← e3,sub_sub_cancel,Real.sqrt_sq z0]
  have hzy : z<y := by rw [← zroot]; exact A.lax23.2.1.trans A.lax23.2.2
  have hyx : y<x := A.lax12.2.1.trans A.lax12.2.2
  have pair (U V : State) (r s : ℝ) (hr : r^2=sonicValue c-U.1)
      (hs : s^2=sonicValue c-V.1) :
      shockDrop r s=(V.1-U.1)*shockMean c U V := by
    unfold shockDrop phaseMean shockMean
    rw [show r^2-s^2=V.1-U.1 by linarith,
      show (r^2+s^2)/2=sonicValue c-(U.1+V.1)/2 by linarith]
  have hres : fourthResidual x y z w=0 := by
    unfold fourthResidual
    rw [pair A.q1 A.q4 x w x2 (by linarith only [e4]),
      pair A.q1 A.q2 x y x2 y2,pair A.q2 A.q3 y z y2 (by linarith only [e3])]
    exact sub_eq_zero.mpr (by linarith only [configuration_fan_closure A])
  obtain ⟨t,⟨ht,ht0⟩,_⟩ := fourth_root_exists_unique z0 hzy hyx
  have hwt : w=t := (fourth_residual_strictAnti x y z).injOn w0
    (z0.trans ht.1.le) (hres.trans ht0.symm)
  have hw : w ∈ Set.Ioo z y := hwt ▸ ht
  exact ⟨hw,hres⟩

private theorem configuration_fields {c : Plane} {A B : Configuration c}
    (e : A.e=B.e) (q1 : A.q1=B.q1) (q2 : A.q2=B.q2) (q3 : A.q3=B.q3)
    (q4 : A.q4=B.q4) (b12 : A.b12=B.b12) (b23 : A.b23=B.b23)
    (b14 : A.b14=B.b14) (a4 : A.a4=B.a4) (a3 : A.a3=B.a3) (o : A.offset=B.offset) :
    A=B := by
  cases A
  cases B
  congr

/-- Two incoming angular slopes, the first longitudinal jump and the first
    transverse velocity determine every field at fixed frame and orientation. -/
theorem configuration_eq_of_incoming_observables {c : Plane} (A B : Configuration c)
    (e : A.e=B.e) (b12 : A.b12=B.b12) (b23 : A.b23=B.b23)
    (jump : A.q2.1-A.q1.1=B.q2.1-B.q1.1) (v1 : A.q1.2=B.q1.2) : A=B := by
  have hA := (shock_inverse_laws A.orientation A.jump12).1
  have hB := (shock_inverse_laws B.orientation B.jump12).1
  rw [b12] at hA
  have u1 : A.q1.1=B.q1.1 := by linarith
  have u2 : A.q2.1=B.q2.1 := by linarith
  have hA' := (shock_inverse_laws A.orientation A.jump23).1
  have hB' := (shock_inverse_laws B.orientation B.jump23).1
  rw [b23] at hA'
  have u3 : A.q3.1=B.q3.1 := by linarith
  have h2 := (shock_graph_laws A.jump12).2.2.1
  have k2 := (shock_graph_laws B.jump12).2.2.1
  rw [e,b12,u1,u2,v1] at h2
  have v2 : A.q2.2=B.q2.2 := by linarith
  have h3 := (shock_graph_laws A.jump23).2.2.1
  have k3 := (shock_graph_laws B.jump23).2.2.1
  rw [e,b23,u2,u3,v2] at h3
  have v3 : A.q3.2=B.q3.2 := by linarith
  have q1 := Prod.ext u1 v1
  have q2 := Prod.ext u2 v2
  have q3 := Prod.ext u3 v3
  have h3a := congrArg Prod.fst A.edge3
  have h3b := congrArg Prod.fst B.edge3
  change sonicValue c-A.a3^2=A.q3.1 at h3a
  change sonicValue c-B.a3^2=B.q3.1 at h3b
  have a3 : A.a3=B.a3 := by nlinarith [A.fanEdge,B.fanEdge]
  have hh := (configuration_fourth_root_data A).2
  rw [q1,q2,a3] at hh
  have a4 : A.a4=B.a4 := (fourth_residual_strictAnti _ _ _).injOn
    (A.fanEdge.trans A.fanOpening.le) (B.fanEdge.trans B.fanOpening.le)
    (hh.trans (configuration_fourth_root_data B).2.symm)
  have offA := congrArg Prod.snd A.edge3
  have offB := congrArg Prod.snd B.edge3
  simp only [fanState] at offA offB
  rw [e,a3,v3] at offA
  have off : A.offset=B.offset := by linarith
  have q4 : A.q4=B.q4 := by rw [← A.edge4,← B.edge4,e,a4,off]
  have hs := negative_shock_mean A.orientation (outgoing_slope_negative A) A.jump14
  have ht := negative_shock_mean B.orientation (outgoing_slope_negative B) B.jump14
  rw [q1,q4] at hs
  have b14 : A.b14=B.b14 := by simpa only [one_div,inv_inj] using hs.trans ht.symm
  exact configuration_fields e q1 q2 q3 q4 b12 b23 b14 a4 a3 off

/-- At fixed frame and orientation, the two incoming ray slopes and only
    the two exterior transverse velocities suffice. -/
theorem configuration_eq_of_exterior_observables {c : Plane} (A B : Configuration c)
    (e : A.e=B.e) (b12 : A.b12=B.b12) (b23 : A.b23=B.b23)
    (v1 : A.q1.2=B.q1.2) (v3 : A.q3.2=B.q3.2) : A=B := by
  have h12 := (shock_inverse_laws A.orientation A.jump12).1
  have h23 := (shock_inverse_laws A.orientation A.jump23).1
  rw [b12] at h12
  rw [b23] at h23
  have hsum : A.q3.1-A.q1.1=B.q3.1-B.q1.1 := by
    linarith only [h12,h23,(shock_inverse_laws B.orientation B.jump12).1,
      (shock_inverse_laws B.orientation B.jump23).1]
  have t12 := (shock_graph_laws A.jump12).2.2.1
  have t23 := (shock_graph_laws A.jump23).2.2.1
  rw [e,b12,v1] at t12
  rw [e,b23,v3] at t23
  have h0 : (physicalSlope c B.e B.b12-physicalSlope c B.e B.b23)*
      ((A.q2.1-A.q1.1)-(B.q2.1-B.q1.1))=0 := by
    linear_combination t12+t23-(shock_graph_laws B.jump12).2.2.1-
      (shock_graph_laws B.jump23).2.2.1-physicalSlope c B.e B.b23*hsum
  exact configuration_eq_of_incoming_observables A B e b12 b23
    (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (sub_ne_zero.mpr (configuration_three_distinct_slopes B).1))) v1

end TriplePointC.Profile
