import TriplePointCBlowupBound
import Mathlib.Tactic.Linarith

noncomputable section
namespace TriplePointC.TemporalCone
open Filter
open scoped Topology

/-- T, S and B are the normalized temporal frequency, spatial frequency,
and inhomogeneous low-frequency weight. X, P and E are Fourier amplitudes. -/
theorem frequency_budget {T S B X P E : ℝ}
    (unit : T^2 + S^2 + B^2 = 1) (ht : 0 ≤ T) (hx : 0 ≤ X)
    (hs : 0 ≤ S) (hp : 0 ≤ P) (he : 0 ≤ E)
    (evolution : T*X ≤ S*P+E) :
    X^2 ≤ (B*X)^2 + (S*X)^2 + S*X*P + X*E := by
  have ht1 : T ≤ 1 := by nlinarith [sq_nonneg S, sq_nonneg B]
  have h := mul_le_mul_of_nonneg_left evolution (mul_nonneg ht hx)
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht1 hx)
    (add_nonneg (mul_nonneg hs hp) he)
  nlinarith only [h,h',congrArg (fun a : ℝ => a*X^2) unit]

/-- Once the integrated frequency estimate is available, a bounded temporal
flux transfers strong longitudinal control to the transverse component. -/
theorem vanishing_of_budget {V B S E : ℕ → ℝ} {C : ℝ}
    (hv : ∀ n, 0 ≤ V n)
    (h : ∀ᶠ n in atTop, V n ≤ B n^2 + S n^2 + C*S n + C*E n)
    (hb : Tendsto B atTop (𝓝 0)) (hs : Tendsto S atTop (𝓝 0))
    (he : Tendsto E atTop (𝓝 0)) : Tendsto V atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall hv) h
  simpa using (((hb.pow 2).add (hs.pow 2)).add (hs.const_mul C)).add (he.const_mul C)

/-- Even an unbounded temporal flux budget is allowed if its product with
the spatial derivative defect vanishes after localization. -/
theorem vanishing_of_mixed_budget {V B S P E : ℕ → ℝ} {C : ℝ}
    (hv : ∀ n, 0 ≤ V n)
    (h : ∀ᶠ n in atTop, V n ≤ B n^2 + S n^2 + S n*P n + C*E n)
    (hb : Tendsto B atTop (𝓝 0)) (hs : Tendsto S atTop (𝓝 0))
    (hp : Tendsto (fun n => S n*P n) atTop (𝓝 0))
    (he : Tendsto E atTop (𝓝 0)) : Tendsto V atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall hv) h
  simpa using (((hb.pow 2).add (hs.pow 2)).add hp).add (he.const_mul C)

end TriplePointC.TemporalCone
end
