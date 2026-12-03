import TriplePointCModel

noncomputable section
namespace TriplePointC.WeakDefectCost
open Set MeasureTheory

def density (ν : ℝ) (U : Flow) (φ : Point → ℝ) (p : Point) :=
  U.u p*dt φ p+((U.u p)^2+U.progress p)/2*dx φ p+U.v p*dy φ p+ν*U.u p*dx (dx φ) p

def velocityError (U W : Flow) (p : Point) :=
  |W.u p-U.u p|+(W.u p-U.u p)^2+|W.v p-U.v p|

def progressCost (U W : Flow) (φ : Point → ℝ) (p : Point) :=
  |W.progress p-U.progress p| *(|dx φ p|/2)

theorem density_difference (ν : ℝ) (U W : Flow) (φ : Point → ℝ) (p : Point) :
    density ν W φ p-density ν U φ p=
      (W.u p-U.u p)*(dt φ p+U.u p*dx φ p+ν*dx (dx φ) p)+
      (W.u p-U.u p)^2*(dx φ p/2)+(W.v p-U.v p)*dy φ p+
      (W.progress p-U.progress p)*(dx φ p/2) := by
  unfold density; ring

private theorem scalar_cost (w z l A B D C : ℝ)
    (hA : |A|≤C) (hB : |B|≤C) (hD : |D|≤C) :
    |w*A+w^2*B+z*D+l*B| ≤ C*(|w|+w^2+|z|)+|l| * |B| := by
  have hw := mul_le_mul_of_nonneg_left hA (abs_nonneg w)
  have hq := mul_le_mul_of_nonneg_left hB (sq_nonneg w)
  have hz := mul_le_mul_of_nonneg_left hD (abs_nonneg z)
  calc _ ≤ (|w*A|+|w^2*B|+|z*D|)+|l*B| :=
        (abs_add_le _ _).trans (add_le_add_right
          ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
       _ ≤ _ := by simp only [abs_mul,abs_of_nonneg (sq_nonneg w)]; linarith only [hw,hq,hz]

/-- A single test of the exact weak equation cancels the exact solution's
    density. No strong derivatives of either flow occur. -/
theorem test_cost {T ν : ℝ} (U W : Flow) (φ : Point → ℝ) (hm : Momentum T ν W)
    (ht : TestOn {p : Point | p.2 ∈ Ioo 0 T} φ)
    (hi : IntegrableOn (density ν U φ) (cylinder T)) :
    |∫ p in cylinder T, density ν U φ p| ≤
      ∫ p in cylinder T, |density ν W φ p-density ν U φ p| := by
  obtain ⟨ht₀,hx,hy,hxx,hzero⟩ := hm φ ht
  have he : IntegrableOn (density ν W φ) (cylinder T) := ((ht₀.add hx).add hy).add hxx
  change (∫ p in cylinder T, density ν W φ p)=0 at hzero
  have h := abs_integral_le_integral_abs (μ:=volume.restrict (cylinder T))
    (f:=fun p => density ν W φ p-density ν U φ p)
  rwa [integral_sub he hi,hzero,zero_sub,abs_neg] at h

/-- A residual lower bound costs localized mismatch in the two velocities.
    The progress contribution is accounted for independently. Bounds on U
    enter only through its explicitly tested coefficient; no bound on W is required. -/
theorem local_velocity_cost {T ν : ℝ} (U W : Flow) (φ : Point → ℝ) (hm : Momentum T ν W)
    (ht : TestOn {p : Point | p.2 ∈ Ioo 0 T} φ)
    (hi : IntegrableOn (density ν U φ) (cylinder T))
    (K : Set Point) (hK : MeasurableSet K) (C : ℝ)
    (hcoeff : ∀ p ∈ K, |dt φ p+U.u p*dx φ p+ν*dx (dx φ) p|≤C ∧
      |dx φ p|/2≤C ∧ |dy φ p|≤C)
    (hout : ∀ p ∉ K, dt φ p+ν*dx (dx φ) p=0 ∧ dx φ p=0 ∧ dy φ p=0)
    (hv : IntegrableOn (velocityError U W) (K ∩ cylinder T))
    (hp : IntegrableOn (progressCost U W φ) (K ∩ cylinder T)) :
    |∫ p in cylinder T, density ν U φ p| ≤
      C*(∫ p in K ∩ cylinder T, velocityError U W p)+
        (∫ p in K ∩ cylinder T, progressCost U W φ p) := by
  classical
  let F := fun p => C*velocityError U W p+progressCost U W φ p
  have hF : Integrable (K.indicator F) (volume.restrict (cylinder T)) := by
    apply (integrable_indicator_iff hK).2
    unfold IntegrableOn
    rw [Measure.restrict_restrict hK]
    exact (hv.const_mul C).add hp
  have hW := hm φ ht
  have he : IntegrableOn (density ν W φ) (cylinder T) :=
    ((hW.1.add hW.2.1).add hW.2.2.1).add hW.2.2.2.1
  have cmp (p : Point) : |density ν W φ p-density ν U φ p|≤K.indicator F p := by
    rw [density_difference]
    by_cases h : p∈K
    · rw [indicator_of_mem h]
      obtain ⟨hA,hB,hD⟩ := hcoeff p h
      simpa [F,velocityError,progressCost,abs_div] using
        scalar_cost (W.u p-U.u p) (W.v p-U.v p) (W.progress p-U.progress p)
          _ (dx φ p/2) _ C hA (by simpa [abs_div] using hB) hD
    · obtain ⟨hA,hB,hD⟩ := hout p h
      simp [indicator_of_not_mem h,hA,hB,hD]
  have h := (test_cost U W φ hm ht hi).trans (integral_mono ((he.sub hi).abs) hF cmp)
  rw [integral_indicator hK,Measure.restrict_restrict hK] at h
  change _ ≤ ∫ p in K ∩ cylinder T, C*velocityError U W p+progressCost U W φ p at h
  rwa [integral_add (hv.const_mul C) hp,integral_const_mul] at h

/-- An actual viscous solution must pay the excess over any independently
    controlled progress budget. The estimate uses only moments on the test window. -/
theorem viscous_velocity_floor {d : Data} {T ν : ℝ} (U W : Flow) (φ : Point → ℝ)
    (hw : IsViscous d T ν W) (ht : TestOn {p : Point | p.2 ∈ Ioo 0 T} φ)
    (hi : IntegrableOn (density ν U φ) (cylinder T))
    (K : Set Point) (hK : MeasurableSet K) (C h P : ℝ) (hC : 0<C)
    (hcoeff : ∀ p ∈ K, |dt φ p+U.u p*dx φ p+ν*dx (dx φ) p|≤C ∧
      |dx φ p|/2≤C ∧ |dy φ p|≤C)
    (hout : ∀ p ∉ K, dt φ p+ν*dx (dx φ) p=0 ∧ dx φ p=0 ∧ dy φ p=0)
    (hv : IntegrableOn (velocityError U W) (K ∩ cylinder T))
    (hp : IntegrableOn (progressCost U W φ) (K ∩ cylinder T))
    (hres : h ≤ |∫ p in cylinder T, density ν U φ p|)
    (hprog : (∫ p in K ∩ cylinder T, progressCost U W φ p) ≤ P) :
    (h-P)/C ≤ ∫ p in K ∩ cylinder T, velocityError U W p := by
  have bound := local_velocity_cost U W φ hw.2.2.2.2.1 ht hi K hK C hcoeff hout hv hp
  apply (div_le_iff₀ hC).2
  linarith only [hres,bound,hprog]

end TriplePointC.WeakDefectCost

