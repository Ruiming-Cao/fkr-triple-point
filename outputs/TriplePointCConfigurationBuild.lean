import TriplePointCFanStrength

noncomputable section
namespace TriplePointC.Profile

def phaseMean (x y : ℝ) : ℝ := Real.sqrt ((x^2+y^2)/2)

def shockDrop (x y : ℝ) : ℝ := (x^2-y^2)*phaseMean x y

def angularState (c : Plane) (e x w : ℝ) : State :=
  (sonicValue c-x^2,c.2/2*(sonicValue c-x^2)+e*w)

private theorem mean_between {x y : ℝ} (hy : 0 ≤ y) (h : y < x) :
    y < phaseMean x y ∧ phaseMean x y < x := by
  have hs : (phaseMean x y)^2 = (x^2+y^2)/2 :=
    Real.sq_sqrt (by positivity)
  have hn : 0 ≤ phaseMean x y := Real.sqrt_nonneg _
  have hxy := sq_lt_sq' (by linarith : -x < y) h
  constructor <;> nlinarith

private theorem angular_root (c : Plane) (e w : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    root c (angularState c e x w) = x := by
  unfold root angularState
  dsimp only
  rw [sub_sub_cancel,Real.sqrt_sq hx]

private theorem angular_shock (c : Plane) {e x y w z : ℝ}
    (he : e=1 ∨ e= -1) (hy : 0 ≤ y) (hxy : y<x)
    (hw : z=w-shockDrop x y) :
    Shock c e (-(1/phaseMean x y)) (angularState c e x w) (angularState c e y z) := by
  let M := phaseMean x y
  let b := -(1/M)
  let k := e*M-c.2/2
  let L := angularState c e x w
  let R := angularState c e y z
  have hM : 0 < M := lt_of_le_of_lt hy (mean_between hy hxy).1
  have hMs : M^2=(x^2+y^2)/2 := Real.sq_sqrt (by positivity)
  have hb : b*M = -1 := by dsimp [b]; field_simp
  have hn : e+b*(c.2/2) = -b*k := by
    dsimp only [k]
    linear_combination e*hb
  have hv : R.2-L.2 = -k*(R.1-L.1) := by
    dsimp only [R,L,angularState,k]
    rw [hw]
    unfold shockDrop
    change _ = -(e*phaseMean x y-c.2/2)*_
    ring
  have hg : c.1-k*c.2 = (L.1+R.1)/2+k^2 := by
    dsimp only [L,R,angularState,k,sonicValue]
    rcases he with h | h <;> rw [h] <;> linear_combination -hMs
  have hd : 0 < R.1-L.1 := by
    dsimp only [L,R,angularState]
    linarith only [sq_lt_sq' (by linarith : -x < y) hxy]
  change Shock c e b L R
  unfold Shock
  dsimp only
  rw [hn,hv]
  refine ⟨?_,by ring,mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hM)) hd⟩
  linear_combination -b*(R.1-L.1)*hg

private theorem angular_lax (c : Plane) (e w z : ℝ) {x y : ℝ}
    (hy : 0 ≤ y) (hxy : y<x) :
    let b := -(1/phaseMean x y)
    b < 0 ∧ root c (angularState c e y z) < -(1/b) ∧
      -(1/b) < root c (angularState c e x w) := by
  dsimp only
  rw [angular_root c e z hy,angular_root c e w (hy.trans hxy.le)]
  have h := mean_between hy hxy
  simpa [one_div] using
    And.intro (neg_neg_of_pos (one_div_pos.mpr (lt_of_le_of_lt hy h.1))) h

/-- Construct all the states, slopes, and traces of a configuration from
    its unique scalar matching equation, allowing the third state to be sonic. -/
theorem configuration_from_root_closure (c : Plane) (e w1 r1 r2 r3 r4 : ℝ)
    (he : e=1 ∨ e= -1) (h12 : r2<r1) (h24 : r4<r2) (h43 : r3<r4)
    (h3 : 0≤r3) (hclose : shockDrop r1 r4 = shockDrop r1 r2+shockDrop r2 r3+
      2*(r4^3-r3^3)/3) :
    ∃ a : Configuration c, a.e=e ∧ a.a3=r3 ∧ a.a4=r4 ∧
      a.q1=angularState c e r1 w1 ∧
      a.q2=angularState c e r2 (w1-shockDrop r1 r2) ∧
      a.q3=angularState c e r3 (w1-shockDrop r1 r2-shockDrop r2 r3) ∧
      a.q4=angularState c e r4 (w1-shockDrop r1 r4) := by
  let w2 := w1-shockDrop r1 r2
  let w3 := w2-shockDrop r2 r3
  let w4 := w1-shockDrop r1 r4
  let o := e*(w3+2*r3^3/3)
  have h4 := lt_of_le_of_lt h3 h43
  have h2 := h4.trans h24
  have h1 := h2.trans h12
  have h23 := h43.trans h24
  have h14 := h24.trans h12
  have hM12 := mean_between h2.le h12
  have hM23 := mean_between h3 h23
  have hM14 := mean_between h4.le h14
  have hf (x w : ℝ) (hx : w=w3-2*(x^3-r3^3)/3) :
      fanState c e o x=angularState c e x w := by
    apply Prod.ext
    · rfl
    dsimp [fanState,angularState,o]
    rw [hx]
    ring
  have hq (x y s t : ℝ) (hy : 0 ≤ y) (hxy : y<x) :
      angularState c e x s ≠ angularState c e y t := by
    intro h
    have hh := congrArg Prod.fst h
    change sonicValue c-x^2=sonicValue c-y^2 at hh
    linarith only [sq_lt_sq' (by linarith : -x<y) hxy,hh]
  refine ⟨{
    e := e, orientation := he
    q1 := angularState c e r1 w1, q2 := angularState c e r2 w2
    q3 := angularState c e r3 w3, q4 := angularState c e r4 w4
    b12 := -(1/phaseMean r1 r2), b23 := -(1/phaseMean r2 r3)
    b14 := -(1/phaseMean r1 r4), a4 := r4, a3 := r3, offset := o
    hyperbolic1 := sub_lt_self _ (sq_pos_of_pos h1)
    hyperbolic2 := sub_lt_self _ (sq_pos_of_pos h2)
    realBranch3 := sub_le_self _ (sq_nonneg r3)
    hyperbolic4 := sub_lt_self _ (sq_pos_of_pos h4)
    distinct24 := hq _ _ _ _ h4.le h24
    incomingOrder := neg_lt_neg ((one_div_lt_one_div (lt_of_le_of_lt h2.le hM12.1)
      (lt_of_le_of_lt h3 hM23.1)).mpr (hM23.2.trans hM12.1))
    outgoingOrder := (neg_neg_of_pos (one_div_pos.mpr (h4.trans hM14.1))).trans
      (one_div_pos.mpr h4)
    fanEdge := h3, fanOpening := h43
    jump12 := angular_shock c he h2.le h12 rfl
    jump23 := angular_shock c he h3 h23 rfl
    jump14 := angular_shock c he h4.le h14 rfl
    lax12 := angular_lax c e _ _ h2.le h12
    lax23 := angular_lax c e _ _ h3 h23
    edge4 := hf r4 w4 (by dsimp [w4,w3,w2]; linarith only [hclose])
    edge3 := hf r3 w3 (by ring)
    nonconstantFan := by
      dsimp [angularState]
      linarith only [sq_lt_sq' (by linarith : -r4<r3) h43]
    },rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end TriplePointC.Profile
