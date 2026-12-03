import TriplePointCGraphTraceMoments
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace TriplePointC.ShockCauchy

/-- Tangential differentiation at fixed flattened coordinate X=x−f(q).
    The variable q may be y or t, with the other coordinate held fixed. -/
theorem flattened_slice {F : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {X q df : ℝ}
    (hF : DifferentiableAt ℝ F (X+f q,q)) (hf : HasDerivAt f df q) :
    let L := fderiv ℝ F (X+f q,q)
    HasDerivAt (fun z => F (z+f q,q)) (L (1,0)) X ∧
    HasDerivAt (fun s => F (X+f s,s)) (L (0,1)+df*L (1,0)) q := by
  let L := fderiv ℝ F (X+f q,q)
  have hx := hF.hasFDerivAt.comp_hasDerivAt (f:=fun z => (z+f q,q)) X
    (((hasDerivAt_id X).add_const (f q)).prodMk (hasDerivAt_const X q))
  have ht := hF.hasFDerivAt.comp_hasDerivAt (f:=fun s => (X+f s,s)) q
    ((hf.const_add X).prodMk (hasDerivAt_id q))
  have hvec : ((df,1):ℝ×ℝ)=(0,1)+df • ((1,0):ℝ×ℝ) := by ext <;> simp
  exact ⟨hx, by
    change HasDerivAt _ (L (0,1)+df*L (1,0)) q
    have he : L (df,1)=L (0,1)+df*L (1,0) := by rw [hvec,map_add,map_smul]; rfl
    rw [← he]
    exact ht⟩

/-- Matrix of normal derivatives, in momentum, curl and progress order. -/
def normalMatrix (u σ k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => match i.val, j.val with
    | 0, 0 => u-σ
    | 0, 1 => -k
    | 1, 0 => k
    | 1, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

theorem normal_determinant (u σ k : ℝ) : (normalMatrix u σ k).det=u-σ+k^2 := by
  rw [Matrix.det_fin_three]
  simp [normalMatrix]
  ring

/-- U_T−σU_X and V_Y−kV_X are the physical time and transverse
    derivatives. The equivalence also retains the actual progress-row sign. -/
theorem normal_advance (u σ k R ut uy vy ux vx lx : ℝ) (hn : u-σ+k^2 ≠ 0) :
    ((ut-σ*ux)+u*ux+(vy-k*vx)=R/2 ∧ vx=uy-k*ux ∧ lx = -R) ↔
    let ux' := (R/2-ut-vy+k*uy)/(u-σ+k^2)
    ux=ux' ∧ vx=uy-k*ux' ∧ lx = -R := by
  dsimp only
  constructor
  · rintro ⟨hm,hv,hl⟩
    rw [hv] at hm
    have hx : ux=(R/2-ut-vy+k*uy)/(u-σ+k^2) := (eq_div_iff hn).2 (by
      linear_combination hm)
    exact ⟨hx,hx ▸ hv,hl⟩
  · rintro ⟨hx,hv,hl⟩
    rw [← hx] at hv
    refine ⟨?_,hv,hl⟩
    rw [hv]
    linear_combination (eq_div_iff hn).1 hx

/-- Relative to the inner state, the nontrivial outer scalar state is the
    other root of the physical normal momentum equation. -/
def conjugateU (σ k ui : ℝ) : ℝ := 2*(σ-k^2)-ui

def conjugateV (σ k ui vi : ℝ) : ℝ := vi-k*(conjugateU σ k ui-ui)

/-- Given continuous progress, the two physical flux conditions determine
    the nontrivial partner uniquely. Both directions use the true fluxes. -/
theorem normal_flux_iff (σ k ui vi uo vo progress : ℝ) (hjump : uo ≠ ui) :
    (graphCurl k uo vo=graphCurl k ui vi ∧
      graphMom σ k uo vo+progress/2=graphMom σ k ui vi+progress/2) ↔
    uo=conjugateU σ k ui ∧ vo=conjugateV σ k ui vi := by
  constructor
  · rintro ⟨hc,hm⟩
    unfold graphCurl at hc
    unfold graphMom at hm
    have hh : (uo-ui)*(uo-conjugateU σ k ui)=0 := by
      unfold conjugateU
      linear_combination 2*hm+2*k*hc
    have hu := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hjump))
    refine ⟨hu,?_⟩
    unfold conjugateV
    rw [← hu]
    linarith only [hc]
  · rintro ⟨rfl,rfl⟩
    unfold graphCurl graphMom conjugateV conjugateU
    constructor <;> ring

/-- The two normal determinants are opposite signed half-jumps.
    The oriented entropy-flux jump has the usual cubic sign. -/
theorem conjugate_determinants_entropy (σ k ui vi : ℝ) :
    let uo := conjugateU σ k ui
    let vo := conjugateV σ k ui vi
    (normalMatrix uo σ k).det=(uo-ui)/2 ∧
    (normalMatrix ui σ k).det=(ui-uo)/2 ∧
    graphEnt σ k uo vo-graphEnt σ k ui vi=(uo-ui)^3/12 := by
  dsimp only
  rw [normal_determinant,normal_determinant]
  unfold conjugateU conjugateV graphEnt
  unfold conjugateU
  constructor
  · ring
  constructor <;> ring

/-- In the corrected affine patch, D'(t)=b and each squared slope is b/2.
    The common state U is on the right of the left incoming shock and on the
    left of the right incoming shock. The strict inequalities certify both
    compressions and make the two outer Cauchy directions noncharacteristic. -/
theorem incoming_wings (U j b kL kR : ℝ) (hb : 0 ≤ b) (hj : b < j)
    (hL : kL^2=b/2) (hR : kR^2=b/2) :
    let σL := U+j/2+b
    let σR := U-j/2+b
    let uL := conjugateU σL kL U
    let uR := conjugateU σR kR U
    uL=U+j+b ∧ uR=U-j+b ∧ uR<U ∧ U<uL ∧
    (normalMatrix uR σR kR).det < 0 ∧ 0 < (normalMatrix uL σL kL).det := by
  dsimp only
  rw [normal_determinant,normal_determinant]
  unfold conjugateU
  rw [hL,hR]
  refine ⟨by ring,by ring,?_,?_,?_,?_⟩ <;> linarith

/-- A common edge frame assigns the mean longitudinal velocity F(k) to each
    shock slope. The failure to average linearly is the weighted variance. -/
theorem frame_variance (cx cy k₁ k₂ w : ℝ) :
    let F := fun k => cx-cy*k-k^2
    F (w*k₁+(1-w)*k₂)-w*F k₁-(1-w)*F k₂=w*(1-w)*(k₁-k₂)^2 := by
  dsimp only
  ring

/-- Telescoping the two curl jumps fixes the outgoing slope uniquely.
    Positive strengths and unequal incoming slopes then force a strictly
    positive defect in the edge-frame mean. -/
theorem strength_weighted_frame_defect (cx cy A B k₁ k₂ k : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hneq : k₁ ≠ k₂) (hcurl : (A+B)*k=A*k₁+B*k₂) :
    let F := fun s => cx-cy*s-s^2
    F k-(A*F k₁+B*F k₂)/(A+B)=A*B*(k₁-k₂)^2/(A+B)^2 ∧
      0 < F k-(A*F k₁+B*F k₂)/(A+B) := by
  let F := fun s : ℝ => cx-cy*s-s^2
  have hpos := add_pos hA hB
  have hk : k=(A*k₁+B*k₂)/(A+B) := (eq_div_iff hpos.ne').2 (by simpa [mul_comm] using hcurl)
  have eqv : F k-(A*F k₁+B*F k₂)/(A+B)=A*B*(k₁-k₂)^2/(A+B)^2 := by
    rw [hk]
    dsimp [F]
    field_simp [hpos.ne']
    ring
  refine ⟨eqv,?_⟩
  change 0 < F k-(A*F k₁+B*F k₂)/(A+B)
  rw [eqv]
  exact div_pos (mul_pos (mul_pos hA hB) (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)))
    (sq_pos_of_pos hpos)

end TriplePointC.ShockCauchy
