import TriplePointCModel
import Mathlib.Analysis.MeanInequalities

noncomputable section
namespace TriplePointC
open MeasureTheory Set Filter
open scoped Topology

private theorem tail_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (F G : α → ℝ) {p q : ℝ} (hp : p.HolderConjugate q)
    (hf : AEStronglyMeasurable F (μ.restrict s)) (hg : AEStronglyMeasurable G (μ.restrict s))
    (hF : ∀ x, 0≤F x) (hG : ∀ x, 0≤G x)
    (hfi : IntegrableOn (fun x => F x ^ p) s μ)
    (hgi : IntegrableOn (fun x => G x ^ q) s μ) :
    (∫ x in s, F x*G x ∂μ) ≤ (∫ x in s, F x^p ∂μ)^(1/p) * (∫ x in s, G x^q ∂μ)^(1/q) := by
  apply integral_mul_le_Lp_mul_Lq_of_nonneg hp (ae_of_all _ hF) (ae_of_all _ hG)
  · apply (integrable_norm_rpow_iff hf (ENNReal.ofReal_ne_zero_iff.mpr hp.left_pos) ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hF _), ENNReal.toReal_ofReal hp.left_pos.le] using hfi
  · apply (integrable_norm_rpow_iff hg (ENNReal.ofReal_ne_zero_iff.mpr hp.right_pos) ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hG _), ENNReal.toReal_ofReal hp.right_pos.le] using hgi

/-- Local absolute mixed moments on an arbitrary bad set. The tail masses
    on the right are those of X at exponent 4, Z at 2 and Y at 8/3. -/
theorem critical_mixed_tail_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (X Y Z : α → ℝ)
    (hx : AEStronglyMeasurable X (μ.restrict s))
    (hy : AEStronglyMeasurable Y (μ.restrict s))
    (hz : AEStronglyMeasurable Z (μ.restrict s))
    (h4 : IntegrableOn (fun t => |X t|^4) s μ)
    (h8 : IntegrableOn (fun t => |Y t|^(8/3:ℝ)) s μ)
    (h2 : IntegrableOn (fun t => |Z t|^2) s μ) :
    (∫ t in s, |X t|^2*|Z t| ∂μ) ≤
      (∫ t in s, |X t|^4 ∂μ)^(1/2:ℝ)*(∫ t in s, |Z t|^2 ∂μ)^(1/2:ℝ) ∧
    (∫ t in s, |X t| * |Y t|^2 ∂μ) ≤
      (∫ t in s, |X t|^4 ∂μ)^(1/4:ℝ)*(∫ t in s, |Y t|^(8/3:ℝ) ∂μ)^(3/4:ℝ) := by
  have hxx (t : α) : (|X t|^2)^(2:ℝ)=|X t|^4 := by
    norm_cast
    ring
  have hyy (t : α) : (|Y t|^2)^(4/3:ℝ)=|Y t|^(8/3:ℝ) := by
    calc
      _ = (|Y t|^(2:ℝ))^(4/3:ℝ) := by rw [Real.rpow_two]
      _ = _ := by rw [← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hx2 : AEStronglyMeasurable (fun t => |X t|^2) (μ.restrict s) := by
    simpa only [sq,Real.norm_eq_abs] using hx.norm.mul hx.norm
  have hy2 : AEStronglyMeasurable (fun t => |Y t|^2) (μ.restrict s) := by
    simpa only [sq,Real.norm_eq_abs] using hy.norm.mul hy.norm
  have hfour (t : α) : |X t|^(4:ℝ)=|X t|^4 := by norm_cast
  constructor
  · apply le_trans (tail_holder μ s (fun t => |X t|^2) (fun t => |Z t|)
      (p:=2) (q:=2) (by constructor <;> norm_num)
      hx2 hz.norm (fun t => sq_nonneg _) (fun t => abs_nonneg _)
      (by simpa only [hxx] using h4) (by simpa using h2))
    simp only [hxx,Real.rpow_two,le_refl]
  · have h := tail_holder μ s (fun t => |X t|) (fun t => |Y t|^2)
      (p:=4) (q:=4/3) (by constructor <;> norm_num)
      hx.norm hy2 (fun t => abs_nonneg _) (fun t => sq_nonneg _)
      (by simpa only [hfour] using h4) (by simpa only [hyy] using h8)
    simpa only [hfour,hyy,show (1:ℝ)/(4/3)=3/4 by norm_num] using h

/-- A shrinking block with mass r^-8 has unit critical moments and unit
    mixed moments. Bounded total moments alone do not imply vanishing tails. -/
theorem critical_block_masses (r : ℝ) (hr : 0<r) :
    let p := 1/r^8
    let X := r^2
    let Y := r^3
    let Z := r^4
    p*X^4=1 ∧ p*Y^(8/3:ℝ)=1 ∧ p*Z^2=1 ∧ p*X^2*Z=1 ∧ p*X*Y^2=1 := by
  dsimp
  have hy : (r^3)^(8/3:ℝ)=r^8 := by
    calc
      _ = (r^(3:ℝ))^(8/3:ℝ) := by norm_cast
      _ = r^(8:ℝ) := by rw [← Real.rpow_mul hr.le]; norm_num
      _ = _ := by norm_cast
  rw [hy]
  constructor <;> repeat' constructor
  all_goals field_simp [hr.ne'] <;> ring

/-- The weak L² bad-set estimate exactly absorbs one power of the cutoff
    derivative; only the local L² tail of the transverse speed remains. -/
theorem cutoff_bad_set_energy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (v : α → ℝ) {L K : ℝ} (hL : 0<L) (hK : 0≤K)
    (hs : μ s<⊤) (hsize : μ.real s ≤ K^2/L^2)
    (hv : AEStronglyMeasurable v (μ.restrict s))
    (he : IntegrableOn (fun t => |v t|^2) s μ) :
    L*(∫ t in s, |v t| ∂μ) ≤ K*Real.sqrt (∫ t in s, |v t|^2 ∂μ) := by
  have hb := tail_holder μ s (fun _ => 1) (fun t => |v t|)
    (p:=2) (q:=2) (by constructor <;> norm_num)
    aestronglyMeasurable_const hv.norm (fun _ => zero_le_one) (fun _ => abs_nonneg _)
    (by simpa using (integrableOn_const (μ:=μ) (s:=s) (C:=(1:ℝ))).mpr (Or.inr hs))
    (by simpa using he)
  simp only [one_mul,Real.one_rpow,Real.rpow_two,one_pow,setIntegral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow] at hb
  have hm := (le_div_iff₀ (sq_pos_of_pos hL)).mp hsize
  have hab : L*Real.sqrt (μ.real s)≤K := by
    nlinarith only [hm, hK, sq_nonneg (L*Real.sqrt (μ.real s)-K),
      mul_nonneg hL.le (Real.sqrt_nonneg (μ.real s)),
      show (L*Real.sqrt (μ.real s))^2=(μ.real s)*L^2 by
        rw [mul_pow,Real.sq_sqrt measureReal_nonneg]; ring]
  calc
    _ ≤ L*(Real.sqrt (μ.real s)*Real.sqrt (∫ t in s, |v t|^2 ∂μ)) :=
      mul_le_mul_of_nonneg_left hb hL.le
    _ = (L*Real.sqrt (μ.real s))*Real.sqrt (∫ t in s, |v t|^2 ∂μ) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)

/-- Subtracting the midpoint times momentum makes the temporal entropy
    equal on both wells, with the exact quadratic error at any other value. -/
theorem two_well_temporal_entropy (a b u v : ℝ) :
    u^2/2-(a+b)/2*u+a*b/2=(u-a)*(u-b)/2 ∧
    (u^2/2-(a+b)/2*u)-(v^2/2-(a+b)/2*v)=(u-v)*(u+v-a-b)/2 := by
  constructor <;> ring

/-- Raw moments of u,v,z are denoted by their variable letters and powers.
    The potential covariance identity uz-u*z = vv-v² cancels the mean
    longitudinal contribution. No finite-support assumption enters the expansion. -/
theorem centered_burgers_potential_moments
    (u uu uuu uuuu v vv uv uvv z uz uuz : ℝ)
    (h : uz-u*z=vv-v^2) :
    let varU := uu-u^2
    let fourthU := uuuu-4*u*uuu+6*u^2*uu-3*u^4
    let shear := uvv-u*vv-2*v*uv+2*u*v^2
    let primitive := uuz-uu*z-2*u*(uz-u*z)
    (uuuu-u*uuu)/3-(uuuu-uu^2)/4+
      (uvv-v*uv)-(uvv-u*vv)/2-(uuz-uu*z)/2 =
      fourthU/12+varU^2/4+shear/2-primitive/2 := by
  dsimp
  linear_combination -u*h

end TriplePointC
