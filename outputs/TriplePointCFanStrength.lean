import TriplePointCShockDirections

noncomputable section
namespace TriplePointC.Profile

def shockMean (c : Plane) (L R : State) : ℝ :=
  Real.sqrt (sonicValue c - (L.1+R.1)/2)

def transverseState (c : Plane) (e : ℝ) (q : State) : ℝ :=
  e*(q.2-(c.2/2)*q.1)

/-- Both jump equations in the signed inverse ray slope. -/
theorem shock_inverse_laws {c : Plane} {e b : ℝ} {L R : State}
    (he : e = 1 ∨ e = -1) (h : Shock c e b L R) :
    (1/b)^2 = sonicValue c-(L.1+R.1)/2 ∧
    transverseState c e R-transverseState c e L = (1/b)*(R.1-L.1) := by
  obtain ⟨hb,_,hv,hs⟩ := shock_graph_laws h
  have hk : physicalSlope c e b = -e*(1/b)-c.2/2 := by
    unfold physicalSlope
    field_simp [hb]
    ring
  rw [hk] at hs hv
  unfold sonicValue transverseState
  rcases he with he | he <;> subst e <;> constructor
  · linear_combination -hs
  · linear_combination hv
  · linear_combination -hs
  · linear_combination -hv

/-- The outgoing shock also lies on the negative inverse-slope branch;
    its sign follows from compression, the fan edge, and the ray ordering. -/
theorem outgoing_slope_negative {c : Plane} (a : Configuration c) : a.b14 < 0 := by
  have hb := (shock_graph_laws a.jump14).1
  by_contra! h
  have hp : 0 < a.b14 := lt_of_le_of_ne h (Ne.symm hb)
  have ha : 0 < a.a4 := lt_of_le_of_lt a.fanEdge a.fanOpening
  have hx := (lt_div_iff₀ ha).mp a.outgoingOrder
  have hinv : a.a4 < 1/a.b14 := (lt_div_iff₀ hp).mpr (by linarith)
  have hs := sq_lt_sq' (by linarith : -(1/a.b14) < a.a4) hinv
  have hu : a.q4.1 < a.q1.1 := by
    have hj := a.jump14.2.2
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg hp.le (sub_nonneg.mpr hh))) hj
  have hedge := congrArg Prod.fst a.edge4
  change sonicValue c-a.a4^2 = a.q4.1 at hedge
  linarith only [hedge,hu,hs,(shock_inverse_laws a.orientation a.jump14).1]

theorem negative_shock_mean {c : Plane} {e b : ℝ} {L R : State}
    (he : e = 1 ∨ e = -1) (hb : b < 0) (h : Shock c e b L R) :
    1/b = -shockMean c L R := by
  unfold shockMean
  rw [← (shock_inverse_laws he h).1,Real.sqrt_sq_eq_abs,
    abs_of_neg (div_neg_of_pos_of_neg one_pos hb), neg_neg]

/-- Summing transverse jumps around the actual fan closes the scalar
    four-state matching equation, including a sonic third state. -/
theorem configuration_fan_closure {c : Plane} (a : Configuration c) :
    (a.q4.1-a.q1.1)*shockMean c a.q1 a.q4 =
      (a.q2.1-a.q1.1)*shockMean c a.q1 a.q2+
      (a.q3.1-a.q2.1)*shockMean c a.q2 a.q3+2*(a.a4^3-a.a3^3)/3 := by
  have h₁ := (shock_inverse_laws a.orientation a.jump12).2
  have h₂ := (shock_inverse_laws a.orientation a.jump23).2
  have h₃ := (shock_inverse_laws a.orientation a.jump14).2
  rw [negative_shock_mean a.orientation a.lax12.1 a.jump12] at h₁
  rw [negative_shock_mean a.orientation a.lax23.1 a.jump23] at h₂
  rw [negative_shock_mean a.orientation (outgoing_slope_negative a) a.jump14] at h₃
  have fan : transverseState c a.e a.q3-transverseState c a.e a.q4 =
      2*(a.a4^3-a.a3^3)/3 := by
    rw [← a.edge3,← a.edge4]
    unfold transverseState fanState
    rcases a.orientation with he | he <;> rw [he] <;> dsimp only <;> ring
  linear_combination h₃-h₁-h₂+fan

/-- The covariance gap for the two incoming inverse slopes. -/
theorem incoming_gap_lower {A B j k r R : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hr : 0 ≤ r) (hj' : j ≤ R) (hk' : k ≤ R)
    (hr' : r ≤ R) (hs : (A+B)*r^2 = A*j^2+B*k^2)
    (hd : (j-k)*(j+k) = (A+B)/2) :
    A*B*(A+B) ≤ 32*R^3*((A+B)*r-(A*j+B*k)) := by
  let m := (A*j+B*k)/(A+B)
  let G := (A+B)*r-(A*j+B*k)
  have hN := add_pos hA hB
  have hR : 0 ≤ R := hr.trans hr'
  have hm : 0 ≤ m := div_nonneg (add_nonneg (mul_nonneg hA.le hj)
    (mul_nonneg hB.le hk)) hN.le
  have hm' : m ≤ R := (div_le_iff₀ hN).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hj' hA.le,
      mul_le_mul_of_nonneg_left hk' hB.le])
  have hG : G*(r+m)*(A+B) = A*B*(j-k)^2 := incoming_weighted_gap hN.ne' hs
  have he : 4*G*(r+m)*(j+k)^2 = A*B*(A+B) := by
    apply mul_right_cancel₀ hN.ne'
    calc
      _ = 4*(G*(r+m)*(A+B))*(j+k)^2 := by ring
      _ = 4*A*B*((j-k)*(j+k))^2 := by rw [hG]; ring
      _ = _ := by rw [hd]; ring
  have hn : 0 ≤ G := by
    by_contra! hneg
    have hbad := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : 4*G ≤ 0) (add_nonneg hr hm))
      (sq_nonneg (j+k))
    linarith only [he,hbad,mul_pos (mul_pos hA hB) hN]
  have hsq : (j+k)^2 ≤ (2*R)^2 :=
    pow_le_pow_left₀ (add_nonneg hj hk) (by linarith) 2
  have hprod := mul_le_mul (show r+m ≤ 2*R by linarith) hsq
    (sq_nonneg (j+k)) (by linarith : 0 ≤ 2*R)
  change _ ≤ 32*R^3*G
  nlinarith only [he,mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 4*G)]

private theorem mean_sq {c : Plane} {L R : State} (hl : L.1 ≤ sonicValue c)
    (hr : R.1 ≤ sonicValue c) : (shockMean c L R)^2 = sonicValue c-(L.1+R.1)/2 :=
  Real.sq_sqrt (by linarith)

private theorem increasing_across {c : Plane} {e b : ℝ} {L R : State}
    (hb : b < 0) (h : Shock c e b L R) : L.1 < R.1 := by
  by_contra! hh
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hb.le (sub_nonpos.mpr hh))) h.2.2

/-- Quantitative noncollapse of the fan, directly for the states of a
    configuration. Bounding the first root suffices for all the estimates. -/
theorem configuration_fan_strength {c : Plane} (a : Configuration c) {R : ℝ}
    (hR : 0 < R) (hmax : root c a.q1 ≤ R) :
    (a.q2.1-a.q1.1)*(a.q3.1-a.q2.1)*(a.q3.1-a.q1.1)/(64*R^4) ≤ a.q3.1-a.q4.1 := by
  let j := shockMean c a.q1 a.q2
  let k := shockMean c a.q2 a.q3
  let r := shockMean c a.q1 a.q3
  let s := shockMean c a.q1 a.q4
  let A := a.q2.1-a.q1.1
  let B := a.q3.1-a.q2.1
  have h12 := increasing_across a.lax12.1 a.jump12
  have h23 := increasing_across a.lax23.1 a.jump23
  have h14 := increasing_across (outgoing_slope_negative a) a.jump14
  have h₁ := a.hyperbolic1.le
  have h₂ := a.hyperbolic2.le
  have h₃ := a.realBranch3
  have h₄ := a.hyperbolic4.le
  have hj : j^2 = sonicValue c-(a.q1.1+a.q2.1)/2 := mean_sq h₁ h₂
  have hk : k^2 = sonicValue c-(a.q2.1+a.q3.1)/2 := mean_sq h₂ h₃
  have hr : r^2 = sonicValue c-(a.q1.1+a.q3.1)/2 := mean_sq h₁ h₃
  have hs : s^2 = sonicValue c-(a.q1.1+a.q4.1)/2 := mean_sq h₁ h₄
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht := congrArg Prod.fst a.edge3
  have hu := congrArg Prod.fst a.edge4
  change sonicValue c-a.a3^2 = a.q3.1 at ht
  change sonicValue c-a.a4^2 = a.q4.1 at hu
  have hf := a.fanOpening
  have ha := a.fanEdge
  have h43 : a.q4.1 < a.q3.1 := by
    have hh := sq_lt_sq' (by linarith : -a.a4 < a.a3) hf
    linarith only [hu,ht,hh]
  have hrs : r ≤ s := by nlinarith only [hr,hs,hs0,hr0,h43]
  have hS : sonicValue c-a.q1.1 ≤ R^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmax 2
    unfold root at hh
    rwa [Real.sq_sqrt (sub_nonneg.mpr h₁)] at hh
  have hjR : j ≤ R := by nlinarith only [hj,hS,h12,hR]
  have hkR : k ≤ R := by nlinarith only [hk,hS,h12,h23,hR]
  have hrR : r ≤ R := by nlinarith only [hr,hS,h12,h23,hR]
  have haR : a.a4 ≤ R := by nlinarith only [hu,hS,h14,hR]
  have hmean : (A+B)*r^2 = A*j^2+B*k^2 := by
    dsimp [A,B]
    linear_combination (a.q3.1-a.q1.1)*hr-(a.q2.1-a.q1.1)*hj-(a.q3.1-a.q2.1)*hk
  have hdiff : (j-k)*(j+k) = (A+B)/2 := by
    dsimp [A,B]
    linear_combination hj-hk
  have hlo := incoming_gap_lower (sub_pos.mpr h12) (sub_pos.mpr h23)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hr0 hjR hkR hrR hmean hdiff
  change A*B*(A+B) ≤ 32*R^3*((A+B)*r-(A*j+B*k)) at hlo
  have hclose := configuration_fan_closure a
  change (a.q4.1-a.q1.1)*s = A*j+B*k+2*(a.a4^3-a.a3^3)/3 at hclose
  have hfan : 2*(a.a4^3-a.a3^3)/3 ≤ a.a4*(a.q3.1-a.q4.1) := by
    rw [← ht,← hu]
    nlinarith only [mul_nonneg (sq_nonneg (a.a4-a.a3))
      (by linarith only [hf,ha] : 0 ≤ a.a4+2*a.a3)]
  have htel : A+B = a.q3.1-a.q1.1 := by dsimp [A,B]; ring
  have hhi : (A+B)*r-(A*j+B*k) ≤ 2*R*(a.q3.1-a.q4.1) := by
    calc
      _ = r*(a.q3.1-a.q4.1)+(a.q4.1-a.q1.1)*r-(A*j+B*k) := by rw [htel]; ring
      _ ≤ r*(a.q3.1-a.q4.1)+(a.q4.1-a.q1.1)*s-(A*j+B*k) :=
        sub_le_sub_right (add_le_add_left
          (mul_le_mul_of_nonneg_left hrs (sub_nonneg.mpr h14.le)) _) _
      _ = r*(a.q3.1-a.q4.1)+2*(a.a4^3-a.a3^3)/3 := by rw [hclose]; ring
      _ ≤ R*(a.q3.1-a.q4.1)+R*(a.q3.1-a.q4.1) :=
        add_le_add (mul_le_mul_of_nonneg_right hrR (sub_nonneg.mpr h43.le))
          (hfan.trans (mul_le_mul_of_nonneg_right haR (sub_nonneg.mpr h43.le)))
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity : 0 < 64*R^4)).mpr
  change A*B*(a.q3.1-a.q1.1) ≤ _
  rw [← htel]
  nlinarith only [hlo,mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 32*R^3)]

end TriplePointC.Profile
