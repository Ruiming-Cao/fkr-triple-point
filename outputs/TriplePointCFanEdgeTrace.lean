import TriplePointCFanCommutation
import TriplePoint

noncomputable section
namespace TriplePointC
open MeasureTheory Filter Profile

/-- Normal constraint residual at the reference state (k²,2k³/3) on T=kY. -/
def fanEdgeConstraint (k q w : ℝ) : ℝ := (w-2*k^3/3)-k*(q-k^2)

/-- Normal momentum residual at the same state, with the same conormal. -/
def fanEdgeMomentum (k q w : ℝ) : ℝ := q^2/2-k^4/2-k*(w-2*k^3/3)

def fanEdgeEntropy (k q w : ℝ) : ℝ :=
  wedgeRelativeT q w (k^2) (2*k^3/3)-k*wedgeRelativeY q w (k^2) (2*k^3/3)

theorem fan_edge_normal_forms (k q w : ℝ) :
    fanEdgeEntropy k q w = (fanEdgeConstraint k q w)^2/2+(q-k^2)^3/3 ∧
    (q-k^2)^2=2*(fanEdgeMomentum k q w+k*fanEdgeConstraint k q w) := by
  dsimp [fanEdgeEntropy,fanEdgeConstraint,fanEdgeMomentum,wedgeRelativeT,wedgeRelativeY]
  constructor <;> ring

/-- The exact longitudinal mean-square residual requires only integrability of
    the two conservation residuals, and allows errors of either sign. -/
theorem fan_edge_second_moment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (k : ℝ) (q w : α → ℝ)
    (hc : Integrable (fun x => fanEdgeConstraint k (q x) (w x)) μ)
    (hm : Integrable (fun x => fanEdgeMomentum k (q x) (w x)) μ) :
    Integrable (fun x => (q x-k^2)^2) μ ∧
    (∫ x, (q x-k^2)^2 ∂μ)=2*((∫ x, fanEdgeMomentum k (q x) (w x) ∂μ)+
      k*∫ x, fanEdgeConstraint k (q x) (w x) ∂μ) := by
  have hkc : Integrable (fun x => k*fanEdgeConstraint k (q x) (w x)) μ := hc.const_mul k
  have hf : (fun x => (q x-k^2)^2) =
      (fun x => 2*(fanEdgeMomentum k (q x) (w x)+k*fanEdgeConstraint k (q x) (w x))) :=
    funext fun x => (fan_edge_normal_forms k (q x) (w x)).2
  rw [hf]
  exact ⟨(hm.add hkc).const_mul 2,by rw [integral_const_mul,integral_add hm hkc,integral_const_mul]⟩

/-- Two weak conservation conditions determine the full longitudinal law, including
    at the sonic ray k=0. No transverse entropy sign is required here. -/
theorem fan_edge_longitudinal_trace {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (k : ℝ) (q w : α → ℝ)
    (hc : Integrable (fun x => fanEdgeConstraint k (q x) (w x)) μ)
    (hm : Integrable (fun x => fanEdgeMomentum k (q x) (w x)) μ)
    (hc0 : (∫ x, fanEdgeConstraint k (q x) (w x) ∂μ)=0)
    (hm0 : (∫ x, fanEdgeMomentum k (q x) (w x) ∂μ)=0) :
    ∀ᵐ x ∂μ, q x=k^2 := by
  obtain ⟨hi,h⟩ := fan_edge_second_moment k q w hc hm
  rw [hc0,hm0] at h
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (q x-k^2)) hi).mp (by simpa using h)
  filter_upwards [he] with x hx
  change (q x-k^2)^2=0 at hx
  by_contra hn
  exact (pow_ne_zero 2 (sub_ne_zero.mpr hn)) hx

/-- With the nonpositive relative entropy trace in this orientation, transverse
    oscillations also vanish. This holds for any measure with integrable fluxes. -/
theorem fan_edge_full_trace {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (k : ℝ) (q w : α → ℝ)
    (hc : Integrable (fun x => fanEdgeConstraint k (q x) (w x)) μ)
    (hm : Integrable (fun x => fanEdgeMomentum k (q x) (w x)) μ)
    (hc0 : (∫ x, fanEdgeConstraint k (q x) (w x) ∂μ)=0)
    (hm0 : (∫ x, fanEdgeMomentum k (q x) (w x) ∂μ)=0)
    (hi : Integrable (fun x => fanEdgeEntropy k (q x) (w x)) μ)
    (hs : (∫ x, fanEdgeEntropy k (q x) (w x) ∂μ) ≤ 0) :
    ∀ᵐ x ∂μ, q x=k^2 ∧ w x=2*k^3/3 := by
  have hq := fan_edge_longitudinal_trace k q w hc hm hc0 hm0
  have heq : (fun x => fanEdgeEntropy k (q x) (w x)) =ᵐ[μ]
      (fun x => (w x-2*k^3/3)^2/2) := by
    filter_upwards [hq] with x hx
    rw [(fan_edge_normal_forms k (q x) (w x)).1]
    simp [fanEdgeConstraint,hx]
  have hpos : 0 ≤ᵐ[μ] (fun x => fanEdgeEntropy k (q x) (w x)) := by
    filter_upwards [heq] with x hx
    rw [hx]
    positivity
  have he := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp
    (le_antisymm hs (integral_nonneg_of_ae hpos))
  filter_upwards [hq,heq,he] with x hx hform hz
  refine ⟨hx,?_⟩
  change fanEdgeEntropy k (q x) (w x)=0 at hz
  rw [hform] at hz
  by_contra h
  exact (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h)) (by norm_num)) hz

/-- Convert reduced-state traces to equality of both physical velocity components
    in the actual fan, for either orientation and any transverse offset. -/
theorem fan_edge_physical_velocity {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : Plane) (e off k : ℝ) (q w : α → ℝ)
    (h : ∀ᵐ x ∂μ, q x=k^2 ∧ w x=2*k^3/3) :
    ∀ᵐ x ∂μ, ((sonicValue c-q x,c.2/2*(sonicValue c-q x)-e*w x+off) : State)=
      fanState c e off k := by
  filter_upwards [h] with x hx
  rw [hx.1,hx.2]
  dsimp [fanState]
  congr 1
  ring

/-- The displacement of the adjoint quadratic weight leaves only a first-order
    error in the dilation parameter. -/
theorem fan_adjoint_weight_remainder (T Y δ E : ℝ) (hY : Y≠0) :
    (T+δ)^2*E-(T/Y)^2*(Y^2*E)=(2*δ*T+δ^2)*E := by
  field_simp
  <;> ring

theorem fan_adjoint_riccati_lower {I dI J K err : ℝ} (hK : 0<K)
    (hcs : I^2 ≤ 2*K*J) (hdiv : J ≤ dI+err) :
    I^2/(2*K)-err ≤ dI := by
  have h := ((div_le_iff₀ (show 0<2*K by positivity)).mpr
    (by linarith only [hcs] : I^2 ≤ J*(2*K))).trans hdiv
  linarith

/-- A bounded differentiable adjoint pairing on the entire real line has a
    two-sided pointwise cap under uniform one-sided divergence error. -/
theorem fan_adjoint_entire_line_cap (I dI J err : ℝ → ℝ) {K M ε : ℝ}
    (hK : 0<K) (hI : ∀ t, HasDerivAt I (dI t) t) (hb : ∀ t, |I t|≤M)
    (hcs : ∀ t, (I t)^2≤2*K*J t) (hdiv : ∀ t, J t≤dI t+err t)
    (herr : ∀ t, err t≤ε) (t : ℝ) : (I t)^2≤2*K*ε := by
  have h := TriplePoint.bounded_row_riccati_cap I dI (ν := K) (A := K*ε) (c := 0)
    hK hI (M := M) (fun z => by simpa using hb z)
    (fun z => by
      rw [sub_zero]
      nlinarith only [hcs z,mul_le_mul_of_nonneg_left (hdiv z) hK.le,
        mul_le_mul_of_nonneg_left (herr z) hK.le]) t
  simpa [mul_assoc] using h

end TriplePointC

