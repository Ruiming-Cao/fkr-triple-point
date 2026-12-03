import TriplePointCFourAtomFlux
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace TriplePointC.Profile

/-- Rows are the constraint, momentum and entropy. Columns are time, x and y. -/
def laminateMatrix (c : Plane) (q : State) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => match i.val, j.val with
    | 0, 0 => 0
    | 0, 1 => (constraintFlux q).1
    | 0, _ => (constraintFlux q).2
    | 1, 0 => q.1
    | 1, 1 => (momentumFlux c q).1
    | 1, _ => (momentumFlux c q).2
    | _, 0 => q.1^2/2
    | _, 1 => (entropyFlux c q).1
    | _, _ => (entropyFlux c q).2

abbrev FluxMatrix := Matrix (Fin 3) (Fin 3) ℝ

def matrixMid (P Q : FluxMatrix) : FluxMatrix := fun i j => (P i j+Q i j)/2

def transversePair (c : Plane) (u V w : ℝ) : FluxMatrix :=
  matrixMid (laminateMatrix c (u,V-w)) (laminateMatrix c (u,V+w))

/-- Each midpoint splits into different matrices connected by a nonzero normal.
For square matrices a nonzero right kernel is equivalent to determinant zero. -/
inductive EqualLaminate (c : Plane) : ℕ → FluxMatrix → Prop
  | leaf (q : State) : EqualLaminate c 0 (laminateMatrix c q)
  | split {n : ℕ} {P Q : FluxMatrix} : EqualLaminate c n P → EqualLaminate c n Q →
      P ≠ Q → (Q-P).det = 0 → EqualLaminate c (n+1) (matrixMid P Q)

theorem transversePair_inner_det (c : Plane) (u V w : ℝ) :
    (laminateMatrix c (u,V+w) - laminateMatrix c (u,V-w)).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [Matrix.sub_apply, laminateMatrix, constraintFlux, momentumFlux, entropyFlux]

theorem transversePair_outer_det (c : Plane) (U V d lo hi : ℝ) :
    (transversePair c (U+d) V hi - transversePair c (U-d) V lo).det =
      -(2*d)^2*((2*d)^3/12-(hi^2-lo^2)/2) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.sub_apply, transversePair, matrixMid, laminateMatrix,
    constraintFlux, momentumFlux, entropyFlux]
  ring

theorem transversePair_outer_singular_iff (c : Plane) (U V d lo hi : ℝ) (hd : d ≠ 0) :
    (transversePair c (U+d) V hi - transversePair c (U-d) V lo).det = 0 ↔
    hi^2-lo^2 = (2*d)^3/6 := by
  rw [transversePair_outer_det, mul_eq_zero]
  have hn : -(2*d)^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) hd))
  simp only [hn, false_or]
  constructor <;> intro h <;> linarith

private theorem transversePair_laminate (c : Plane) (u V w : ℝ) (hw : 0 < w) :
    EqualLaminate c 1 (transversePair c u V w) := by
  apply EqualLaminate.split (.leaf _) (.leaf _) _ (transversePair_inner_det c u V w)
  intro h
  have hh := congrArg (fun M : FluxMatrix => M 0 1) h
  change V-w=V+w at hh
  linarith

/-- A depth-two equal-weight laminate with distinct children at every node. -/
theorem fourAtom_equalLaminate (c : Plane) (U V d lo hi : ℝ)
    (hd : 0 < d) (hl : 0 < lo) (hh : 0 < hi) (hs : hi^2-lo^2=(2*d)^3/6) :
    EqualLaminate c 2 (matrixMid (transversePair c (U-d) V lo)
      (transversePair c (U+d) V hi)) := by
  apply EqualLaminate.split (transversePair_laminate _ _ _ _ hl)
    (transversePair_laminate _ _ _ _ hh) _
    ((transversePair_outer_singular_iff _ _ _ _ _ _ hd.ne').2 hs)
  intro h
  have he := congrArg (fun M : FluxMatrix => M 1 0) h
  change ((U-d)+(U-d))/2=((U+d)+(U+d))/2 at he
  linarith

theorem fourAtom_explicit_laminate (c : Plane) :
    EqualLaminate c 2 (matrixMid (transversePair c (-3) 0 8)
      (transversePair c 3 0 10)) := by
  convert fourAtom_equalLaminate c 0 0 3 8 10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  norm_num

theorem fourAtom_split_sign_conflict (d lo hi : ℝ)
    (hOld : lo^2-hi^2=(2*d)^3/6) (hNew : hi^2-lo^2=(2*d)^3/6) : d = 0 := by
  by_contra hd
  exact (pow_ne_zero 3 (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hd))
    (by linarith : (2*d)^3=0)

/-- Exchanging the conditional variances preserves all three mean physical fluxes. -/
theorem fourAtom_swap_fluxes (c : Plane) (U V d lo hi : ℝ) :
    fourAtomFlux U V d lo hi (momentumFlux c) = fourAtomFlux U V d hi lo (momentumFlux c) ∧
    fourAtomFlux U V d lo hi constraintFlux = fourAtomFlux U V d hi lo constraintFlux ∧
    fourAtomFlux U V d lo hi (entropyFlux c) = fourAtomFlux U V d hi lo (entropyFlux c) := by
  let C := (lo^2+hi^2)/2-2*d^2*U
  have h := fourAtom_moving_fluxes c U V d lo hi C (by dsimp [C]; ring)
  have h' := fourAtom_moving_fluxes c U V d hi lo C (by dsimp [C]; ring)
  exact ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩

end TriplePointC.Profile
end
