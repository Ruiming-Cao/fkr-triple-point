import TriplePointCTwoStateFlux

/-! Finite splittings for the three physical normal fluxes augmented by the
transverse momentum row. Its spatial coefficients may vary arbitrarily. -/
namespace TriplePointC.AugmentedRigidity
noncomputable section
open TriplePointC.TwoStateFlux

abbrev Normal := ℝ × ℝ × ℝ
abbrev Flux := Normal → ℝ × ℝ × ℝ × ℝ

/-- The last time component is the actual transverse velocity. Allowing any
spatial coefficients includes the frame drift and the hidden transverse flux. -/
def physical (a b u v X Y : ℝ) : Flux := fun n =>
  (curl u v n.2.1 n.2.2, momentum u v a b n.1 n.2.1 n.2.2,
   entropy u v a b n.1 n.2.1 n.2.2, v*n.1+X*n.2.1+Y*n.2.2)

def Compatible (F G : Flux) : Prop :=
  ∃ t x y : ℝ, ¬(t=0 ∧ x=0 ∧ y=0) ∧ F (t,x,y) = G (t,x,y)

theorem compatible_same_velocity {a b u v U V X Y X' Y' : ℝ}
    (h : Compatible (physical a b u v X Y) (physical a b U V X' Y')) :
    u=U ∧ v=V := by
  obtain ⟨t,x,y,hn,he⟩ := h
  have hc : curl U V x y = curl u v x y := congrArg Prod.fst he.symm
  have hm : momentum U V a b t x y = momentum u v a b t x y :=
    congrArg (fun q => q.2.1) he.symm
  have he' : entropy U V a b t x y = entropy u v a b t x y :=
    congrArg (fun q => q.2.2.1) he.symm
  have h4 : V*t+X'*x+Y'*y = v*t+X*x+Y*y := congrArg (fun q => q.2.2.2) he.symm
  have hu : U=u := by
    by_contra hneq
    exact hn (common_zero hneq hc hm he')
  subst U
  refine ⟨rfl, ?_⟩
  by_contra hv
  have hd := sub_ne_zero.mpr (Ne.symm hv)
  have hx : x=0 := (mul_eq_zero.mp (show (V-v)*x=0 by
    unfold curl at hc; linarith only [hc])).resolve_left hd
  have hy : y=0 := (mul_eq_zero.mp (show (V-v)*y=0 by
    unfold momentum at hm; linarith only [hm])).resolve_left hd
  subst x; subst y
  have ht : t=0 := (mul_eq_zero.mp (show (V-v)*t=0 by
    linarith only [h4])).resolve_left hd
  exact hn ⟨ht,rfl,rfl⟩

def mix (w : ℝ) (F G : Flux) : Flux := fun n =>
  let f := F n
  let g := G n
  ((1-w)*f.1+w*g.1, (1-w)*f.2.1+w*g.2.1,
   (1-w)*f.2.2.1+w*g.2.2.1, (1-w)*f.2.2.2+w*g.2.2.2)

theorem mix_same_velocity (w a b u v X Y X' Y' : ℝ) :
    mix w (physical a b u v X Y) (physical a b u v X' Y') =
      physical a b u v ((1-w)*X+w*X') ((1-w)*Y+w*Y') := by
  funext n
  apply Prod.ext
  · dsimp [mix, physical]; ring
  · apply Prod.ext
    · dsimp [mix, physical]; ring
    · apply Prod.ext <;> dsimp [mix, physical] <;> ring

/-- The set index records exactly the velocity labels on the leaves of a
finite binary splitting tree. Each internal node has a nonzero normal
annihilating the difference of its two child barycenters. -/
inductive Laminate (a b : ℝ) : Flux → Set (ℝ × ℝ) → Prop where
  | leaf (u v X Y : ℝ) : Laminate a b (physical a b u v X Y) {(u,v)}
  | split {F G : Flux} {S T : Set (ℝ × ℝ)} (left : Laminate a b F S)
      (right : Laminate a b G T) (w : ℝ) (weight : 0<w ∧ w<1)
      (normal : Compatible F G) : Laminate a b (mix w F G) (S ∪ T)

/-- All leaf velocities of any finite-order augmented laminate coincide, and
its barycenter is again a physical symbol with this same velocity. -/
theorem finite_laminate_velocity_pure {a b : ℝ} {F : Flux} {S : Set (ℝ × ℝ)}
    (h : Laminate a b F S) :
    ∃ u v X Y : ℝ, S = {(u,v)} ∧ F = physical a b u v X Y := by
  induction h with
  | leaf u v X Y => exact ⟨u,v,X,Y,rfl,rfl⟩
  | split left right w weight normal ihL ihR =>
    obtain ⟨u,v,X,Y,rfl,rfl⟩ := ihL
    obtain ⟨U,V,X',Y',rfl,rfl⟩ := ihR
    obtain ⟨rfl,rfl⟩ := compatible_same_velocity normal
    exact ⟨u,v,(1-w)*X+w*X',(1-w)*Y+w*Y',Set.union_self _,
      mix_same_velocity w a b u v X Y X' Y'⟩

end
end TriplePointC.AugmentedRigidity
