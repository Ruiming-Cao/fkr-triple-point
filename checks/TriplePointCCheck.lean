import TriplePointC

open MeasureTheory TriplePointC

-- Verify that the profile and the blow-up use the same Lebesgue measures.
example : Profile.planeMeasure = (volume : Measure Space) := rfl
example : Profile.spaceTimeMeasure = (volume : Measure Point) := rfl

example (T : ℝ) (p : Point) : p ∈ Geometry.cylinder T ↔ p ∈ cylinder T := by
  constructor
  · rintro ⟨hy, hy', ht, ht'⟩
    exact ⟨⟨hy, hy'⟩, ht, ht'⟩
  · rintro ⟨⟨hy, hy'⟩, ht, ht'⟩
    exact ⟨hy, hy', ht, ht'⟩

example (W : Flow) (p : Point) (c : Vel) (r : ℝ) :
    blowup W p c r ((0,0),0) = (W.u p, W.v p) := by
  rcases p with ⟨⟨x,y⟩,t⟩
  simp [blowup]

-- One explicitly compressive shock in the normalized chart, with nonzero
-- jumps in both velocity components. This tests the moving normal's sign.
example : Profile.Shock (0,0) 1 (-1) (-(3/2),0) (-(1/2),-1) := by
  norm_num [Profile.Shock]

-- The nonemptiness requirement can be recovered from the statement itself.
example (h : FinalConjecture) : ∃ (d : Data) (T : ℝ),
    IsData d ∧ 0 < T ∧ ∃ W : Flow, IsSelected d T W := by
  obtain ⟨d,T,hd,hT,hex,_⟩ := h
  exact ⟨d,T,hd,hT,hex⟩

set_option pp.fullNames true in
#check (TriplePointC.FinalConjecture : Prop)
#print axioms TriplePointC.FinalConjecture
