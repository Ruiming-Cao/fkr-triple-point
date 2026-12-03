import TriplePointShockGap

noncomputable section
namespace TriplePointC.TransverseCorner
open Set MeasureTheory
open scoped NNReal

/-- Integrate the two one-sided spatial slopes of a strip primitive at a
    shock. An integrable perturbation also covers errors in the row traces. -/
theorem corner_of_one_sided_slopes {F p q err : ℝ → ℝ} {x h j K : ℝ}
    {A B : ℝ≥0} (hh : 0 ≤ h)
    (hpL : LipschitzOnWith A (fun s => F (x+s)) (Icc 0 h))
    (hqL : LipschitzOnWith B (fun s => F (x-s)) (Icc 0 h))
    (hp : AEStronglyMeasurable p (volume.restrict (Ioc 0 h)))
    (hq : AEStronglyMeasurable q (volume.restrict (Ioc 0 h)))
    (he : IntervalIntegrable err volume 0 h)
    (hs : ∀ᵐ s ∂volume.restrict (Ioc 0 h),
      HasDerivAt (fun z => F (x+z)) (p s) s ∧
      HasDerivAt (fun z => F (x-z)) (-(q s)) s ∧
      p s - q s ≤ -j + 2*K*s + err s) :
    F (x+h) - 2*F x + F (x-h) ≤ -j*h + K*h^2 + ∫ s in (0 : ℝ)..h, err s := by
  have hr := TriplePoint.lipschitz_path_integral hh hpL hp (hs.mono (fun _ ht => ht.1))
  have hl := TriplePoint.lipschitz_path_integral hh hqL hq.neg (hs.mono (fun _ ht => ht.2.1))
  let a := fun s : ℝ => -j + 2*K*s
  have hc : Continuous a := by dsimp [a]; fun_prop
  have ha : (∫ s in (0 : ℝ)..h, a s) = -j*h + K*h^2 := by
    have deriv (s : ℝ) : HasDerivAt (fun z : ℝ => -j*z+K*z^2) (a s) s := by
      convert (((hasDerivAt_id s).const_mul (-j)).add
        (((hasDerivAt_id s).pow 2).const_mul K)) using 1
      dsimp [a]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s) (hc.intervalIntegrable _ _)]
    ring
  have hle : (∫ s in (0 : ℝ)..h, p s + (-q) s) ≤ ∫ s in (0 : ℝ)..h, a s + err s := by
    rw [intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
    exact integral_mono_ae (hr.1.add hl.1).1 ((hc.intervalIntegrable _ _).add he).1
      (hs.mono (fun s ht => by simpa [a, sub_eq_add_neg] using ht.2.2))
  rw [intervalIntegral.integral_add hr.1 hl.1, intervalIntegral.integral_add (hc.intervalIntegrable _ _) he,
    hr.2, hl.2, ha] at hle
  simp only [add_zero,sub_zero] at hle
  linarith

theorem late_shock_corner {d h K : ℝ} (hd : 234/100000 ≤ d)
    (hh : h=1/20000) (hK : K ≤ 86/5) :
    -d*h+K*h^2 ≤ -(74/1000000000 : ℝ) := by
  subst h
  linarith

theorem late_shock_strip_energy :
    (316 / 10^23 : ℝ) <
      (1/20000)^3 * (234/100000 - (86/5)*(1/20000))^2 / (24*(18/5)) := by
  norm_num

end TriplePointC.TransverseCorner
end
