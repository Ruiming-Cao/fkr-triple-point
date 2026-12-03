import TriplePointCMomentCompactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace TriplePointC
open Set MeasureTheory Filter
open scoped Topology

/-- For the absolutely continuous representative use its integral increment formula.
    The bound is uniform up to both closed endpoints and requires only L¹ variation. -/
theorem ac_energy_le_mean_variation {a b : ℝ} (hab : a<b) (m g : ℝ → ℝ)
    (hm : IntervalIntegrable m volume a b) (hg : IntervalIntegrable g volume a b)
    (hac : ∀ s∈Icc a b, ∀ t∈Icc a b, s≤t → m t-m s=∫ x in s..t, g x)
    {t : ℝ} (ht : t∈Icc a b) :
    m t ≤ (∫ x in a..b, m x)/(b-a) + ∫ x in a..b, |g x| := by
  let V := ∫ x in a..b, |g x|
  have hga : IntervalIntegrable (fun x => |g x|) volume a b := hg.norm
  have osc {s t : ℝ} (hs : s∈Icc a b) (ht : t∈Icc a b) (hst : s≤t) : |m t-m s|≤V := by
    rw [hac s hs t ht hst]
    exact (intervalIntegral.abs_integral_le_integral_abs hst).trans
      (intervalIntegral.integral_mono_interval hs.1 hst ht.2 (Eventually.of_forall fun x => abs_nonneg _) hga)
  have pt (s : ℝ) (hs : s∈Icc a b) : m t-V≤m s := by
    rcases le_total s t with h|h
    · linarith only [osc hs ht h,le_abs_self (m t-m s)]
    · linarith only [osc ht hs h,neg_le_abs (m s-m t)]
  have cmp := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hm pt
  rw [intervalIntegral.integral_const,smul_eq_mul] at cmp
  have h := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith only [cmp] :
    (m t-V)*(b-a) ≤ ∫ x in a..b, m x)
  change m t≤_+V
  linarith only [h]

/-- Vanishing L¹ mass and variation imply uniform smallness for nonnegative energies,
    for all times and with a single index even for graphs varying with the index. -/
theorem ac_energy_uniform_decay {a b : ℝ} (hab : a<b) (m g : ℕ → ℝ → ℝ)
    (hm : ∀ n, IntervalIntegrable (m n) volume a b) (hg : ∀ n, IntervalIntegrable (g n) volume a b)
    (hac : ∀ n, ∀ s∈Icc a b, ∀ t∈Icc a b, s≤t → m n t-m n s=∫ x in s..t, g n x)
    (hm0 : Tendsto (fun n => ∫ t in a..b, m n t) atTop (𝓝 0))
    (hg0 : Tendsto (fun n => ∫ t in a..b, |g n t|) atTop (𝓝 0)) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ t∈Icc a b, m n t<ε := by
  have hlim := (hm0.div_const (b-a)).add hg0
  simp only [zero_div,zero_add] at hlim
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with n hn t ht
  exact (ac_energy_le_mean_variation hab (m n) (g n) (hm n) (hg n) (hac n) ht).trans_lt hn

/-- Spatial one-dimensional graph sampling from squared bulk mass and derivative
    energy. The interpolation parameter is independent of graph position. -/
theorem row_graph_square {a b ε : ℝ} (hab : a<b) (hε : 0<ε) (w dw : ℝ → ℝ)
    (hw : ∀ x∈Icc a b, HasDerivAt w (dw x) x)
    (hw2 : IntervalIntegrable (fun x => (w x)^2) volume a b)
    (hd2 : IntervalIntegrable (fun x => (dw x)^2) volume a b)
    (hp : IntervalIntegrable (fun x => 2*w x*dw x) volume a b)
    {x : ℝ} (hx : x∈Icc a b) :
    (w x)^2 ≤ (1/(b-a)+1/ε)*(∫ z in a..b, (w z)^2)+ε*(∫ z in a..b, (dw z)^2) := by
  have ac (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b) (hst : s≤t) :
      (w t)^2-(w s)^2=∫ z in s..t, 2*w z*dw z := by
    have hpi := hp.mono_set (show uIcc s t ⊆ uIcc a b by rw [uIcc_of_le hst,uIcc_of_le hab.le]; exact Icc_subset_Icc hs.1 ht.2)
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hpi
    intro z hz
    rw [uIcc_of_le hst] at hz
    convert (hw z ⟨hs.1.trans hz.1,hz.2.trans ht.2⟩).pow 2 using 1
    ring
  have hv := ac_energy_le_mean_variation hab (fun z => (w z)^2) (fun z => 2*w z*dw z) hw2 hp ac hx
  have h1 : IntervalIntegrable (fun z => (1/ε)*(w z)^2) volume a b := hw2.const_mul _
  have h2 : IntervalIntegrable (fun z => ε*(dw z)^2) volume a b := hd2.const_mul _
  have hl := intervalIntegral.integral_mono_on hab.le hp.norm (h1.add h2)
    (fun z _ => show ‖2*w z*dw z‖ ≤ (1/ε)*(w z)^2+ε*(dw z)^2 by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      have hh := sq_nonneg (|w z|-ε*|dw z|)
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
      calc
        _ ≤ ((w z)^2+ε^2*(dw z)^2)/ε := (le_div_iff₀ hε).mpr (by nlinarith only [hh])
        _ = _ := by field_simp; ring)
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hl
  simp only [Real.norm_eq_abs] at hl
  calc
    _ ≤ _ := hv
    _ ≤ _ := add_le_add_left hl _
    _ = _ := by ring

/-- Integration in the transverse variable permits a different graph location on
    each row. The assumed row estimates can use spatial Sobolev representatives. -/
theorem moving_graph_trace_energy {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (w : Y → ℝ → ℝ) (S E D : Y → ℝ) (a b ε : ℝ)
    (hi : Integrable (fun y => (w y (S y))^2) μ) (hE : Integrable E μ) (hD : Integrable D μ)
    (hrow : ∀ᵐ y ∂μ, (w y (S y))^2 ≤ (1/(b-a)+1/ε)*E y+ε*D y) :
    (∫ y, (w y (S y))^2 ∂μ) ≤ (1/(b-a)+1/ε)*(∫ y, E y ∂μ)+ε*(∫ y, D y ∂μ) := by
  have h1 : Integrable (fun y => (1/(b-a)+1/ε)*E y) μ := hE.const_mul _
  have h2 : Integrable (fun y => ε*D y) μ := hD.const_mul _
  have hp := integral_mono_ae hi (h1.add h2) hrow
  simpa only [Pi.add_apply,integral_add h1 h2,integral_const_mul] using hp

/-- The one-sided slab average has an exact triangular-kernel error, at the level
    of a fixed tangential test pairing F and its normal derivative g. -/
theorem graph_slab_triangular_error {h : ℝ} (hh : 0<h) (F g : ℝ → ℝ)
    (hd : ∀ s, HasDerivAt F (g s) s) (hg : Continuous g) :
    (∫ s in (0:ℝ)..h, F s)/h-F 0=(∫ s in (0:ℝ)..h, (h-s)*g s)/h := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hi : IntervalIntegrable (fun s => (h-s)*g s) volume 0 h :=
    ((continuous_const.sub continuous_id).mul hg).intervalIntegrable 0 h
  have he (s : ℝ) : HasDerivAt (fun t => (h-t)*F t) ((h-s)*g s-F s) s := by
    convert (((hasDerivAt_const s h).sub (hasDerivAt_id s)).mul (hd s)) using 1
    simp [id_eq]
    ring
  have hh' := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (hi.sub (hc.intervalIntegrable _ _))
  rw [intervalIntegral.integral_sub hi (hc.intervalIntegrable _ _)] at hh'
  field_simp
  linarith only [hh']

/-- Uniform convergence in time and uniformly over every member of an arbitrary
    family of moving graphs, once bulk energy vanishes and derivative energy is bounded. -/
theorem moving_graph_uniform_decay {ι : Type*} (E : ℕ → ℝ) (Q : ℕ → ι → ℝ)
    {L B : ℝ} (hB : 0≤B) (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ n i, ∀ ε>0, Q n i ≤ (L+1/ε)*E n+ε*B) :
    ∀ δ>0, ∀ᶠ n in atTop, ∀ i, Q n i < δ := by
  intro δ hδ
  let ε := δ/(2*(B+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  have hsmall : ε*B<δ := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith only [hδ,mul_nonneg hδ.le hB]
  have ht : Tendsto (fun n => (L+1/ε)*E n+ε*B) atTop (𝓝 (ε*B)) := by
    simpa using (hE.const_mul (L+1/ε)).add_const (ε*B)
  filter_upwards [ht.eventually_lt_const hsmall] with n hn i
  exact (h n i ε hε).trans_lt hn

/-- Uniformly bounded tangential test residual gives an O(h) error with the
    sharp triangular-kernel factor 1/2. -/
theorem graph_slab_test_bound {h B : ℝ} (hh : 0<h) (F g : ℝ → ℝ)
    (hd : ∀ s, HasDerivAt F (g s) s) (hg : Continuous g)
    (hb : ∀ s∈Icc 0 h, |g s|≤B) :
    |(∫ s in (0:ℝ)..h, F s)/h-F 0| ≤ h*B/2 := by
  rw [graph_slab_triangular_error hh F g hd hg,abs_div,abs_of_pos hh]
  apply (div_le_iff₀ hh).mpr
  apply (intervalIntegral.abs_integral_le_integral_abs hh.le).trans
  have ci : Continuous (fun s : ℝ => (h-s)*g s) := (continuous_const.sub continuous_id).mul hg
  have cb : Continuous (fun s : ℝ => (h-s)*B) := (continuous_const.sub continuous_id).mul continuous_const
  have hp := intervalIntegral.integral_mono_on (μ := volume) hh.le (ci.abs.intervalIntegrable 0 h) (cb.intervalIntegrable 0 h)
    (fun s hs => show |(h-s)*g s|≤(h-s)*B by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (hb s hs) (sub_nonneg.mpr hs.2))
  refine hp.trans (le_of_eq ?_)
  have primitive (s : ℝ) : HasDerivAt (fun t : ℝ => (h*t-t^2/2)*B) ((h-s)*B) s := by
    convert ((((hasDerivAt_id s).const_mul h).sub (((hasDerivAt_id s).pow 2).div_const 2)).mul_const B) using 1
    simp [id_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => primitive s) (cb.intervalIntegrable _ _)]
  ring

/-- Pointwise jet identity for E=v²/2+F(u), F'=f. The terms on the left
    are the time derivative, the transverse and longitudinal flux derivatives,
    and the derivative of the viscous energy flux. -/
theorem local_hamilton_energy_jet
    (f fp v z prog R ν ux uy vx vy zx zy px py uxx vxx ut vt : ℝ)
    (hu : ut= -fp*ux-vy+R/2+ν*uxx)
    (hv : vt= -fp*uy-zy-py/2+ν*vxx)
    (hxy : uy=vx) (hz : vy=zx) (hp : px= -R) :
    v*vt+f*ut +
      (vy*(f+z+prog/2)+v*(fp*uy+zy+py/2)) +
      (f*fp*ux-z*zx-(px*z+prog*zx)/2) -
      ν*(vx^2+v*vxx+fp*ux^2+f*uxx) =
      (f+z)*R/2-ν*(fp*ux^2+vx^2) := by
  rw [hu,hv,hxy,hz,hp]
  ring

end TriplePointC

