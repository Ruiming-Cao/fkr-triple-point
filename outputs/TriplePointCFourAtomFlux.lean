import TriplePointCEntropyFlux

noncomputable section
namespace TriplePointC.Profile

/-- Equal-weight average over the two low-state and two high-state corners.
The two conditional transverse widths need not coincide. -/
def fourAtomMean (U V d lo hi : ℝ) (g : State → ℝ) : ℝ :=
  (g (U-d,V-lo) + g (U-d,V+lo) + g (U+d,V-hi) + g (U+d,V+hi)) / 4

def fourAtomFlux (U V d lo hi : ℝ) (F : State → Plane) : Plane :=
  (fourAtomMean U V d lo hi (fun q => (F q).1),
   fourAtomMean U V d lo hi (fun q => (F q).2))

/-- The barycenter is prescribed, but the longitudinal variance is positive. -/
theorem fourAtom_moments (U V d lo hi : ℝ) (hd : 0 < d) :
    fourAtomMean U V d lo hi Prod.fst = U ∧
    fourAtomMean U V d lo hi Prod.snd = V ∧
    fourAtomMean U V d lo hi (fun q => (q.1-U)^2) = d^2 ∧
    0 < fourAtomMean U V d lo hi (fun q => (q.1-U)^2) ∧
    fourAtomMean U V d lo hi (fun q => q.1^2/2) = U^2/2+d^2/2 := by
  have var : fourAtomMean U V d lo hi (fun q => (q.1-U)^2) = d^2 := by
    dsimp [fourAtomMean]; ring
  refine ⟨?_, ?_, var, var.symm ▸ sq_pos_of_pos hd, ?_⟩ <;> dsimp [fourAtomMean] <;> ring

/-- Each additive error is constant across space for fixed `c`, `C`, and `d`.
The fluxes are exactly those of the moving physical weak-entropy predicate. -/
theorem fourAtom_moving_fluxes (c : Plane) (U V d lo hi C : ℝ)
    (hw : (lo^2 + hi^2)/2 = C + 2*d^2*U) :
    fourAtomFlux U V d lo hi (momentumFlux c) = momentumFlux c (U,V) + (d^2/2,0) ∧
    fourAtomFlux U V d lo hi constraintFlux = constraintFlux (U,V) ∧
    fourAtomFlux U V d lo hi (entropyFlux c) = entropyFlux c (U,V) +
      (-C/2-c.1*d^2/2, -c.2*d^2/2) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext <;> dsimp [fourAtomFlux, fourAtomMean, momentumFlux] <;> ring
  · apply Prod.ext <;> dsimp [fourAtomFlux, fourAtomMean, constraintFlux] <;> ring
  · apply Prod.ext
    · dsimp [fourAtomFlux, fourAtomMean, entropyFlux]
      linear_combination (-1/2:ℝ)*hw
    · dsimp [fourAtomFlux, fourAtomMean, entropyFlux]; ring

/-- A concrete choice of conditional widths from the same constant `C`.
With the optional cubic splitting the two-state conditional variance
identity is satisfied as well. -/
theorem fourAtom_widths (U d C : ℝ) (hd : 0 < d)
    (hC : 2*d^3/3 ≤ C+2*d^2*U) :
    let lo := Real.sqrt (C+2*d^2*U+2*d^3/3)
    let hi := Real.sqrt (C+2*d^2*U-2*d^3/3)
    (lo^2+hi^2)/2 = C+2*d^2*U ∧ lo^2-hi^2 = (2*d)^3/6 := by
  dsimp only
  have hp : 0 ≤ 2*d^3/3 := by positivity
  rw [Real.sq_sqrt (by linarith : 0 ≤ C+2*d^2*U+2*d^3/3),
      Real.sq_sqrt (sub_nonneg.mpr hC)]
  constructor <;> ring

end TriplePointC.Profile
end
