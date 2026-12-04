import TriplePointCOuterTraceProjection

namespace TriplePointC.MiddleTransmission

/-- For the positive real branch K = m lam, m² = q₂ + lam. The sign change
of its growth on the 12 ray occurs exactly at lam = A/2. -/
theorem ray_decay_iff {A k m lam : ℝ} (hk : 0 < k) (hm : 0 < m) (hp : 0 < lam)
    (hs : m^2-k^2 = lam-A/2) :
    lam-m*lam/k < 0 ↔ A/2 < lam := by
  have h : lam-m*lam/k < 0 ↔ k < m := by
    rw [sub_neg, lt_div_iff₀ hk, mul_comm m lam, mul_lt_mul_left hp]
  rw [h]
  constructor
  · intro hh
    nlinarith only [hs, mul_pos (sub_pos.mpr hh) (add_pos hm hk)]
  · intro hh
    by_contra! hn
    nlinarith only [hs, hh, mul_nonneg (sub_nonneg.mpr hn) (add_pos hm hk).le]

/-- In the 23 frame the real frequency is lam*(m/ℓ-1). The 12 ray
decays precisely above the threshold A*(k-ℓ)/(2*ℓ). -/
theorem real_frequency_threshold {A k m ℓ lam : ℝ} (hl : 0 < ℓ)
    (hk : ℓ < k) (hm : 0 < m) (hp : 0 < lam) (hs : m^2-k^2=lam-A/2) :
    lam-m*lam/k < 0 ↔ A*(k-ℓ)/(2*ℓ) < lam*(m/ℓ-1) := by
  rw [ray_decay_iff (hl.trans hk) hm hp hs]
  have hfactor : (2*ℓ)*(lam*(m/ℓ-1)-A*(k-ℓ)/(2*ℓ)) =
      2*lam*(m-k) + 2*(k-ℓ)*(lam-A/2) := by field_simp; ring
  have h := (ray_decay_iff (hl.trans hk) hm hp hs)
  constructor
  · intro hh
    have hm' := h.mpr hh
    rw [sub_neg, lt_div_iff₀ (hl.trans hk), mul_comm m lam, mul_lt_mul_left hp] at hm'
    apply sub_pos.mp
    apply pos_of_mul_pos_right (a := 2*ℓ) _ (by positivity)
    nlinarith only [hfactor, mul_pos hp (sub_pos.mpr hm'),
      mul_pos (sub_pos.mpr hk) (sub_pos.mpr hh)]
  · intro hh
    by_contra! hn
    have hm' : m ≤ k := by
      by_contra! hm'
      nlinarith only [hs, hn, mul_pos (sub_pos.mpr hm') (show 0 < m+k by linarith)]
    nlinarith only [hfactor, mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hm'),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk.le) (sub_nonpos.mpr hn),
      mul_pos (show 0 < 2*ℓ by linarith) (sub_pos.mpr hh)]

/-- The first mode involving the third state lies strictly above threshold. -/
theorem prescribed_frequency_gap {q k ℓ A B σ : ℝ}
    (hq : 0 < q) (hl : 0 < ℓ) (hk : ℓ < k) (hA : 0 < A) (hB : 0 < B)
    (hσ : 0 < σ) (h₁ : ℓ^2=q+B/2) (h₂ : k^2-ℓ^2=(A+B)/2)
    (he : σ^2*(q+σ)=((A*k+B*ℓ)/2)^2) :
    A*(k-ℓ)/(2*ℓ) < ((A*k+B*ℓ)/2)/ℓ-σ := by
  let t := (A+B)/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hd := OuterTraceProjection.prescribed_defect (q := q+A+B)
    (show q+A+B-k^2=A/2 by linarith) h₂
  have hpos : 0 < A*B*(k-ℓ)^2/4 := by
    have hdiff := sub_pos.mpr hk
    positivity
  have hlt : σ < t := by
    by_contra! hn
    have hs : t^2*(q+t) ≤ σ^2*(q+σ) := by gcongr
    dsimp [t] at hs
    nlinarith only [hs, he, hd, hpos]
  apply sub_pos.mp
  rw [show ((A*k+B*ℓ)/2)/ℓ-σ-A*(k-ℓ)/(2*ℓ)=t-σ by dsimp [t]; field_simp; ring]
  exact sub_pos.mpr hlt

/-- A norm bound for complex transmission roots. When Re lam ≥ 0 and q₂ ≥ 0,
set x = |lam|, u = |ω| and c = √|q₂+lam|. Then x ≤ c². -/
theorem root_size {x u c ℓ : ℝ} (hl : 0 < ℓ) (hc : 0 ≤ c)
    (hb : x ≤ c^2) (he : x*c ≤ ℓ*(x+u)) : x ≤ max (4*ℓ^2) u := by
  by_contra! h
  have h₁ := lt_of_le_of_lt (le_max_left (4*ℓ^2) u) h
  have h₂ := lt_of_le_of_lt (le_max_right (4*ℓ^2) u) h
  have hx : 0 < x := by nlinarith only [sq_nonneg ℓ, h₁]
  have hg : 2*ℓ < c := by
    by_contra! hn
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2*ℓ+c by linarith), h₁, hb]
  nlinarith only [he, mul_lt_mul_of_pos_left hg hx, mul_lt_mul_of_pos_left h₂ hl]

/-- Exact gain band for a positive real exterior mode in the 23 frame. -/
theorem exterior_gain_band {q δ ℓ σ K : ℝ} (hq : 0 < q)
    (hl : 0 < ℓ) (hs : 0 < σ) (hK : 0 < K)
    (he : ℓ^2=q+δ/2) (hc : σ^2*(q+σ)=K^2) :
    0 < σ-K/ℓ ↔ K < δ*ℓ/2 := by
  let m := Real.sqrt (q+σ)
  have hm : 0 < m := Real.sqrt_pos.2 (add_pos hq hs)
  have hm2 : m^2=q+σ := Real.sq_sqrt (add_pos hq hs).le
  have hme : K=σ*m := by
    have hx : K^2=(σ*m)^2 := by rw [mul_pow, hm2, hc]
    have hf : (K-σ*m)*(K+σ*m)=0 := by nlinarith only [hx]
    rcases mul_eq_zero.mp hf with hz | hz
    · exact sub_eq_zero.mp hz
    · linarith only [hz, hK, mul_pos hs hm]
  rw [hme, sub_pos, div_lt_iff₀ hl, mul_lt_mul_left hs]
  constructor
  · intro h
    have hsd : σ < δ/2 := by
      nlinarith only [hm2, he, mul_pos (sub_pos.mpr h) (add_pos hl hm)]
    nlinarith only [mul_lt_mul_of_pos_left h hs, mul_lt_mul_of_pos_right hsd hl]
  · intro h
    by_contra! hn
    have hds : δ/2 ≤ σ := by
      nlinarith only [hm2, he, mul_nonneg (sub_nonneg.mpr hn) (add_pos hm hl).le]
    nlinarith only [h, mul_le_mul_of_nonneg_left hn hs.le, mul_le_mul_of_nonneg_right hds hl.le]

/-- In the continuous parameter m = √(q + σ), the maximizer of the gain
is interior to its positive band and strictly beats every other m ≥ 0. -/
theorem exterior_unique_max {q ℓ : ℝ} (hq : 0 < q) (hl : 0 < ℓ) (hband : q < ℓ^2) :
    let r := (ℓ + Real.sqrt (ℓ^2+3*q))/3
    0 < r ∧ q < r^2 ∧ r < ℓ ∧
      ∀ m : ℝ, 0 ≤ m → m ≠ r →
        (m^2-q)*(1-m/ℓ) < (r^2-q)*(1-r/ℓ) := by
  let t := Real.sqrt (ℓ^2+3*q)
  let r := (ℓ+t)/3
  change 0 < r ∧ q < r^2 ∧ r < ℓ ∧ _
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t^2=ℓ^2+3*q := Real.sq_sqrt (by positivity)
  have htl : ℓ < t := by
    by_contra! hn
    nlinarith only [hq, ht2, mul_nonneg (sub_nonneg.mpr hn) (add_pos hl ht).le]
  have htu : t < 2*ℓ := by
    by_contra! hn
    nlinarith only [ht2, hband, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ t+2*ℓ by linarith)]
  have hr : 0 < r := by dsimp [r]; positivity
  have hrl : r < ℓ := by dsimp [r]; linarith only [htu]
  have hcrit : 3*r^2-2*ℓ*r=q := by dsimp [r]; nlinarith only [ht2]
  have hp : q < r^2 := by nlinarith only [hcrit, mul_pos hr (sub_pos.mpr hrl)]
  refine ⟨hr, hp, hrl, ?_⟩
  intro m hm hne
  have hb : 0 < m+2*r-ℓ := by dsimp [r]; linarith
  have hid : ℓ*((r^2-q)*(1-r/ℓ)-(m^2-q)*(1-m/ℓ)) =
      (m-r)^2*(m+2*r-ℓ) := by
    rw [← hcrit]
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right (a := ℓ) _ hl.le
  rw [hid]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hb

/-- At equal positive growth parameter s, the gain decreases strictly
even after multiplication by the square of the respective edge speed. -/
private theorem scaled_gain_lt {Q R d s p v : ℝ} (hQ : 0 < Q) (h : Q < R)
    (hd : 0 < d) (hs : 0 < s) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (he : Q*(1-p^2)=d) (hf : R*(1-v^2)=d) :
    R*(s*(1-v)) < Q*(s*(1-p)) := by
  have hR := hQ.trans h
  have ep : d/Q=1-p^2 := (div_eq_iff hQ.ne').2 (by linarith only [he])
  have ev : d/R=1-v^2 := (div_eq_iff hR.ne').2 (by linarith only [hf])
  have hh := div_lt_div_of_pos_left hd hQ h
  rw [ep, ev] at hh
  have hpv : p < v := by
    by_contra! hn
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hp hv)]
  have aux (M y : ℝ) (hy : 0 ≤ y) (e : M*(1-y^2)=d) :
      M*(s*(1-y)) = s*d/(1+y) := by
    apply (eq_div_iff (show 1+y ≠ 0 by linarith)).2
    linear_combination s*e
  rw [aux R v hv hf, aux Q p hp he]
  exact div_lt_div_of_pos_left (mul_pos hs hd) (by linarith) (by linarith)

/-- Comparison at the two continuous maxima for equal half jump δ/2.
The middle state's maximum is less than ℓ²/k² times the outer maximum. -/
theorem scaled_peak_lt {q δ ℓ k : ℝ} (hq : 0 < q) (hd : 0 < δ)
    (hl : 0 < ℓ) (hk : 0 < k) (he : ℓ^2=q+δ/2) (hf : k^2=q+δ+δ/2) :
    let m := (ℓ+Real.sqrt (ℓ^2+3*q))/3
    let n := (k+Real.sqrt (k^2+3*(q+δ)))/3
    k^2*((n^2-(q+δ))*(1-n/k)) < ℓ^2*((m^2-q)*(1-m/ℓ)) := by
  let m := (ℓ+Real.sqrt (ℓ^2+3*q))/3
  let n := (k+Real.sqrt (k^2+3*(q+δ)))/3
  let s := n^2-(q+δ)
  let x := Real.sqrt (q+s)
  change k^2*(s*(1-n/k)) < ℓ^2*((m^2-q)*(1-m/ℓ))
  obtain ⟨_, _, _, hmax⟩ := exterior_unique_max hq hl (by linarith : q < ℓ^2)
  obtain ⟨hn, hns, hnk, _⟩ := exterior_unique_max (add_pos hq hd) hk
    (by linarith : q+δ < k^2)
  change 0 < n at hn
  change q+δ < n^2 at hns
  change n < k at hnk
  have hs : 0 < s := sub_pos.mpr hns
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2=q+s := Real.sq_sqrt (by linarith)
  have hD : 0 < k^2-n^2 := by nlinarith only [mul_pos (sub_pos.mpr hnk) (add_pos hk hn)]
  have e : ℓ^2*(1-(x/ℓ)^2)=k^2-n^2 := by
    rw [show ℓ^2*(1-(x/ℓ)^2)=ℓ^2-x^2 by field_simp]
    dsimp [s] at hx2
    linarith
  have f : k^2*(1-(n/k)^2)=k^2-n^2 := by field_simp
  have bound := scaled_gain_lt (sq_pos_of_pos hl) (show ℓ^2<k^2 by linarith)
    hD hs (div_nonneg hx hl.le) (div_nonneg hn.le hk.le) e f
  apply lt_of_lt_of_le bound
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ℓ)
  rw [show s=x^2-q by linarith only [hx2]]
  by_cases hxm : x=m
  · rw [hxm]
  · exact (hmax x hx hxm).le

end TriplePointC.MiddleTransmission
