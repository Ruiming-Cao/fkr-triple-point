import TriplePoint

namespace TriplePoint
noncomputable section

/-- On a single phase the Rankine--Hugoniot law either has equal states or
    fixes the speed from their mean and the phase slope. -/
theorem phase_jump_speed (a b k c : ℝ) :
    ((a^2-b^2)/2+k^2*(a-b) = c*(a-b)) ↔
      a = b ∨ c = (a+b)/2+k^2 := by
  constructor
  · intro h
    have hprod : (a-b)*((a+b)/2+k^2-c) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hprod with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · right
      linarith
  · rintro (rfl | rfl) <;> ring

/-- A continuous scalar profile cannot switch between the two possible
    states of a fixed quadratic flux level. -/
theorem continuous_phase_level_rigidity (W : ℝ → ℝ) {c : ℝ} (hw : Continuous W)
    (hlevel : ∀ x, (W x-c)^2 = (W 0-c)^2) (x : ℝ) : W x = W 0 := by
  by_contra h
  have he : (W x-W 0)*(W x+W 0-2*c) = 0 := by linear_combination hlevel x
  have hsum := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
  have hmid : c ∈ Set.range W := by
    rcases le_total (W x) (W 0) with hle | hle
    · exact intermediate_value_univ x 0 hw ⟨by linarith,by linarith⟩
    · exact intermediate_value_univ 0 x hw ⟨by linarith,by linarith⟩
  obtain ⟨z,hz⟩ := hmid
  have hzero := hlevel z
  rw [hz,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at hzero
  have hc := pow_eq_zero_iff (n := 2) (by decide) |>.mp hzero.symm
  apply h
  linarith

/-- A differentiable co-moving single-phase profile is constant whenever
    its unforced longitudinal flux derivative vanishes. This includes
    profiles of every period. -/
theorem comoving_phase_rigidity (W dW : ℝ → ℝ) (k c : ℝ)
    (hw : ∀ x, HasDerivAt W (dW x) x)
    (hflux : ∀ x, (W x+k^2-c)*dW x = 0) (x : ℝ) : W x = W 0 := by
  let Q := fun x : ℝ => (W x-(c-k^2))^2
  have hq (z : ℝ) : HasDerivAt Q 0 z := by
    convert ((hw z).sub_const (c-k^2)).pow 2 using 1
    simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
    linear_combination -2*hflux z
  exact continuous_phase_level_rigidity W (c := c-k^2)
    (continuous_iff_continuousAt.mpr fun z => (hw z).continuousAt)
    (fun z => is_const_of_deriv_eq_zero
      (fun t => (hq t).differentiableAt) (fun t => (hq t).deriv) z 0) x

/-- All real unit phases test a constant and its first harmonic. The
    resulting lower bound is sharp and has its factor two intact. -/
theorem harmonic_unit_phase_bound (A B C : ℝ) :
    (∀ x y : ℝ, x^2+y^2 = 1 → 0 ≤ A+2*(B*x+C*y)) ↔
      2*Real.sqrt (B^2+C^2) ≤ A := by
  let R := Real.sqrt (B^2+C^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R^2 = B^2+C^2 := Real.sq_sqrt (by positivity)
  change _ ↔ 2*R ≤ A
  constructor
  · intro h
    by_cases hz : R = 0
    · have h1 := h 1 0 (by norm_num)
      have h2 := h (-1) 0 (by norm_num)
      linarith
    · have hunit : (-B/R)^2+(-C/R)^2 = 1 := by
        field_simp [hz]
        nlinarith only [hsq]
      have hv := h (-B/R) (-C/R) hunit
      have he : B*(-B/R)+C*(-C/R) = -R := by
        field_simp [hz]
        linear_combination R*hsq
      rw [he] at hv
      linarith
  · intro h x y hu
    have he : (B*x+C*y)^2+(B*y-C*x)^2 = R^2 := by
      rw [hsq]
      linear_combination (B^2+C^2)*hu
    have hb : |B*x+C*y| ≤ R := (sq_le_sq₀ (abs_nonneg _) hR).mp (by
      rw [sq_abs]
      linarith only [he,sq_nonneg (B*y-C*x)])
    linarith only [h,hb,neg_le_abs (B*x+C*y)]

end
end TriplePoint
