import TriplePointCFanStrength

noncomputable section
namespace TriplePointC.Profile

/-- Every transverse fibre visits both exterior states on open half-lines.
The variable t is the angular coordinate, not physical time. -/
theorem Configuration.exterior_fibre_tails {c : Plane} (a : Configuration c) (y : ℝ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ t < -R, a.value (-t-c.2/2*y,y) = a.q1) ∧
      (∀ t > R, a.value (-t-c.2/2*y,y) = a.q4) := by
  let Y := a.e*y
  let R := 1 + |Y/a.b12| + |Y/a.b14| + |a.a4*Y|
  have hR : 0 < R := by dsimp [R]; positivity
  have coord (t : ℝ) : -(-t-c.2/2*y)-c.2/2*y = t := by ring
  refine ⟨R,hR,?_,?_⟩
  · intro t ht
    have ht' : t < Y/a.b12 := by
      dsimp [R] at ht
      linarith [neg_abs_le (Y/a.b12), abs_nonneg (Y/a.b14), abs_nonneg (a.a4*Y)]
    have h12 : Y < a.b12*t := by
      simpa only [mul_comm] using (lt_div_iff_of_neg a.lax12.1).mp ht'
    change a.e*y < a.b12*t at h12
    simp only [Configuration.value,coord,if_pos (show t < 0 by linarith),if_pos h12]
  · intro t ht
    have ht' : Y/a.b14 < t := by
      dsimp [R] at ht
      linarith [le_abs_self (Y/a.b14), abs_nonneg (Y/a.b12), abs_nonneg (a.a4*Y)]
    have h14 : a.b14*t < Y := by
      simpa only [mul_comm] using (div_lt_iff_of_neg (outgoing_slope_negative a)).mp ht'
    have h4 : a.a4*Y ≤ t := by
      dsimp [R] at ht
      linarith [le_abs_self (a.a4*Y),abs_nonneg (Y/a.b12),abs_nonneg (Y/a.b14)]
    have hpos : 0 < t := hR.trans ht
    change a.b14*t < a.e*y at h14
    change a.a4*(a.e*y) ≤ t at h4
    simp only [Configuration.value,coord,if_neg (not_lt.mpr hpos.le),if_neg hpos.ne',
      if_neg (not_lt.mpr h14.le),if_pos h4]

/-- A common variance compatible with two different means in the same band. -/
theorem two_means_width {L H u v D : ℝ}
    (hu : D ≤ (H-u)*(u-L)) (hv : D ≤ (H-v)*(v-L)) :
    4*D+(u-v)^2 ≤ (H-L)^2 := by
  nlinarith [sq_nonneg (u+v-H-L)]

end TriplePointC.Profile
end
