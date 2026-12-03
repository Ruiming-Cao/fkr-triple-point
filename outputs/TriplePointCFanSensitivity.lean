import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace TriplePointC.FanSensitivity

private theorem monomial_jet (n : ℕ) (A : ℝ) :
    iteratedDeriv n (fun t : ℝ => A*t^n) 0=A*(n.factorial : ℝ) := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ => A*t^(n+1)) = fun t => (A*((n:ℝ)+1))*t^n := by
      funext t
      have h := ((hasDerivAt_id t).pow (n+1) |>.const_mul A).deriv
      simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at h
      rw [h]
      ring
    rw [hd,ih,Nat.factorial_succ]
    push_cast
    ring

/-- Both characteristic modes are normalized by n!, so evaluating the
    n-th derivative on a ray yields its amplitude without a factorial. -/
def modes (n : ℕ) (Kp Km A B ξ η : ℝ) : ℝ × ℝ :=
  ((A*(ξ-Kp*η)^n+B*(ξ-Km*η)^n)/(n.factorial : ℝ),
   (-Kp*A*(ξ-Kp*η)^n-Km*B*(ξ-Km*η)^n)/(n.factorial : ℝ))

theorem modes_ray_jet (n : ℕ) (Kp Km A B s : ℝ) :
    iteratedDeriv n (fun t => (modes n Kp Km A B (s*t) t).1) 0=
      A*(s-Kp)^n+B*(s-Km)^n ∧
    iteratedDeriv n (fun t => (modes n Kp Km A B (s*t) t).2) 0=
      -Kp*A*(s-Kp)^n-Km*B*(s-Km)^n := by
  have f1 : (fun t => (modes n Kp Km A B (s*t) t).1) =
      fun t : ℝ => ((A*(s-Kp)^n+B*(s-Km)^n)/(n.factorial : ℝ))*t^n := by
    funext t
    dsimp [modes]
    rw [← sub_mul,← sub_mul,mul_pow,mul_pow]
    ring
  have f2 : (fun t => (modes n Kp Km A B (s*t) t).2) =
      fun t : ℝ => ((-Kp*A*(s-Kp)^n-Km*B*(s-Km)^n)/(n.factorial : ℝ))*t^n := by
    funext t
    dsimp [modes]
    rw [← sub_mul,← sub_mul,mul_pow,mul_pow]
    ring
  rw [f1,f2,monomial_jet,monomial_jet]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  constructor <;> field_simp [hn]

def response (n : ℕ) (l r : ℝ) : ℝ := (l-r)^2/r*(2*r/(l+r))^n

/-- Eliminate the plus mode by taking v+Kp*u in the prescribed reflected
    jet. Only the minus mode contributes to a positive-order ray jet on Kp. -/
theorem reflection_to_ray (n : ℕ) (hn : 0<n) (p l r J A B b : ℝ)
    (hr : r ≠ 0) (hs : l+r ≠ 0) (hj : J=2*(l^2-r^2))
    (hu : A*(l-r)^n+B*(l+r)^n= -4*l*b)
    (hv : -(-p+r)*A*(l-r)^n-(-p-r)*B*(l+r)^n=(-J+4*(-p+l)*l)*b) :
    iteratedDeriv n (fun t => (modes n (-p+r) (-p-r) A B ((-p+r)*t) t).1) 0 =
      response n l r*b := by
  rw [(modes_ray_jet n (-p+r) (-p-r) A B (-p+r)).1,sub_self,zero_pow hn.ne',
    mul_zero,zero_add,show -p+r-(-p-r)=2*r by ring]
  have hproj : B*(l+r)^n=((l-r)^2/r)*b := by
    rw [div_mul_eq_mul_div,eq_div_iff hr]
    rw [hj] at hv
    linear_combination (hv+(-p+r)*hu)/2
  unfold response
  rw [div_pow]
  field_simp [hr,hs] at hproj ⊢
  linear_combination (2*r)^n*hproj

/-- The reflected longitudinal and transverse jet data can be imposed
    simultaneously when the incident ray is distinct from both modes. -/
theorem reflection_solvable (n : ℕ) (p l r b : ℝ)
    (hr : r ≠ 0) (hp : l-r ≠ 0) (hm : l+r ≠ 0) :
    ∃ A B : ℝ, A*(l-r)^n+B*(l+r)^n= -4*l*b ∧
      -(-p+r)*A*(l-r)^n-(-p-r)*B*(l+r)^n=(-2*(l^2-r^2)+4*(-p+l)*l)*b := by
  let Y := ((l-r)^2/r)*b
  refine ⟨(-4*l*b-Y)/(l-r)^n,Y/(l+r)^n,?_,?_⟩
  · rw [div_mul_cancel₀ _ (pow_ne_zero n hp),div_mul_cancel₀ _ (pow_ne_zero n hm)]
    ring
  · rw [mul_assoc (-(-p+r)) _ ((l-r)^n),mul_assoc (-p-r) _ ((l+r)^n),
      div_mul_cancel₀ _ (pow_ne_zero n hp), div_mul_cancel₀ _ (pow_ne_zero n hm)]
    dsimp [Y]
    field_simp [hr]
    ring

/-- For n-th derivative jets, varying the edge (n+1)-jet g changes the
    derivative of the leading fan by −D*g/(n+1). -/
theorem endpoint_transfer (n : ℕ) (D g B P : ℝ) (hchar : B+D*g=0)
    (hmatch : B=P-D*g/((n:ℝ)+1)) : P=(n:ℝ)/((n:ℝ)+1)*B := by
  have hp : (n:ℝ)+1≠0 := by positivity
  field_simp [hp] at hmatch ⊢
  linear_combination -hmatch + hchar

/-- A real free graph jet has a unique value cancelling any one scalar
    defect at every positive order. No uniform estimate in n is required. -/
theorem unique_endpoint_adjustment (n : ℕ) (hn : 0<n) (l r J C : ℝ)
    (hl : l<0) (hr : 0<r) (hJ : 0<J) (hj : J=2*(l^2-r^2)) :
    let S := (n:ℝ)/((n:ℝ)+1)*response n l r
    S ≠ 0 ∧ ∃! b : ℝ, C+S*b=0 := by
  let S := (n:ℝ)/((n:ℝ)+1)*response n l r
  have hgap : 0 < r-l := by linarith
  have hs : l+r<0 := by
    by_contra! h
    nlinarith [mul_nonneg hgap.le h]
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hS : S ≠ 0 := by
    dsimp [S,response]
    exact mul_ne_zero (div_ne_zero hnr (by positivity))
      (mul_ne_zero (div_ne_zero (pow_ne_zero 2 (by linarith)) hr.ne')
        (pow_ne_zero n (div_ne_zero (mul_ne_zero (by norm_num) hr.ne') hs.ne)))
  refine ⟨hS,-C/S,?_,?_⟩
  · change C+S*(-C/S)=0
    field_simp [hS]
    ring
  · intro b hb
    change C+S*b=0 at hb
    apply (eq_div_iff hS).2
    linarith only [hb,show b*S=S*b by ring]

end TriplePointC.FanSensitivity
