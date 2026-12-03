import TriplePointCModel

namespace TriplePointC.CoreJacobian

/-- Determinant of the three-point covariance in coordinates given by
    the two successive jumps (a,b) and (c,d). -/
theorem three_point_det (p q r a b c d : ℝ) (hs : p+q+r=1) :
    (p*q*a^2+q*r*c^2+p*r*(a+c)^2)*(p*q*b^2+q*r*d^2+p*r*(b+d)^2) -
      (p*q*a*b+q*r*c*d+p*r*(a+c)*(b+d))^2 =
    p*q*r*(a*d-b*c)^2 := by
  linear_combination (p*q*r*(a*d-b*c)^2)*hs

/-- The determinant lower bound at entry only needs positive weights, two
    nonzero jumps and distinct graph slopes. -/
theorem entry_rank (p q r a c k l : ℝ) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (ha : 0<a) (hc : 0<c) (hkl : k≠l) :
    0 < p*q*r*(a*(-l*c)-(-k*a)*c)^2/4 := by
  rw [show a*(-l*c)-(-k*a)*c=a*c*(k-l) by ring]
  have hj := mul_ne_zero (mul_ne_zero ha.ne' hc.ne') (sub_ne_zero.mpr hkl)
  exact div_pos (mul_pos (mul_pos (mul_pos hp hq) hr) (sq_pos_of_ne_zero hj)) (by norm_num)

end TriplePointC.CoreJacobian
