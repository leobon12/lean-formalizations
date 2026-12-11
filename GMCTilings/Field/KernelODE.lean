import GMCTilings.Field.Kernel

/-!
# The linear ODE of the moving-average variance (the analytic half of (I1), moving-average side)

`A(t) = ∫_0^∞ q(u) K(u+t) du`, `Ψ = 2A - 1`, `J(t) = ∫_0^∞ q(u) q(u+t) du`. For `t > 0`: `Ψ' = 2J` and
`sinh t · Ψ'(t) = (d-2) (cosh t · Ψ(t) - sinh t)`. The proof integrates `(K(u) K(u+t))' ` over `(0,∞)` and uses
`q(s) (e^{2s} - 1) = (d-2) K(s)` (no series, no Gamma function).

Then `E(x) = ∫ q(v) |x - v| dv` has derivative `2K(x) - 1` on `x > 0`, and `φ(τ) = ∫ q(u) (E(u+τ) - E(u)) du` has derivative `Ψ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace GMCTilings

variable {d : ℕ}

/-- `A(t) = ∫_0^∞ q(u) K(u+t) du`. -/
noncomputable def maA (d : ℕ) (t : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), qd d u * Kd d (u + t)

/-- `Ψ = 2A - 1`, the derivative of the variance of the moving average on `t > 0`. -/
noncomputable def maPsi (d : ℕ) (t : ℝ) : ℝ := 2 * maA d t - 1

/-- `J(t) = ∫_0^∞ q(u) q(u+t) du`. -/
noncomputable def maJ (d : ℕ) (t : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), qd d u * qd d (u + t)

lemma abs_Kd_add_le (hd : 3 ≤ d) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) : |Kd d (u + t)| ≤ 1 := by
  rw [abs_of_nonneg (Kd_nonneg (by linarith))]; exact Kd_le_one hd (by linarith)

lemma integrableOn_qd_mul_Kd_add (hd : 3 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => qd d u * Kd d (u + t)) (Ioi 0) :=
  integrableOn_qd_mul hd (C := 1) (N := 0)
    ((continuous_Kd hd).comp (by fun_prop)).aestronglyMeasurable
    (fun u hu => by simpa using abs_Kd_add_le hd ht hu)

lemma integrableOn_qd_mul_qd_add (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => qd d u * qd d (u + t)) (Ioi 0) :=
  integrableOn_qd_mul hd (C := qdConst d t) (N := 0)
    (measurable_qd.comp (by fun_prop)).aestronglyMeasurable
    (fun u hu => by
      rw [abs_of_pos (qd_pos hd (by linarith))]
      simpa using qd_le_const hd ht (by linarith))

lemma integrableOn_Kd_mul_qd_add (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => Kd d u * qd d (u + t)) (Ioi 0) := by
  have hb := (exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 2 by norm_num)).const_mul (qdConst d t)
  refine Integrable.mono' hb
    (((continuous_Kd hd).measurable.mul (measurable_qd.comp (by fun_prop))).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
  have hu0 : (0 : ℝ) < u := hu
  rw [norm_mul, Real.norm_of_nonneg (Kd_nonneg hu0.le),
    Real.norm_of_nonneg (qd_pos hd (by linarith)).le]
  have h1 := qd_le_of_le hd ht (show t ≤ u + t by linarith)
  have h2 : exp (-2 * (u + t)) ≤ exp (-2 * u) := exp_le_exp.2 (by linarith)
  have h3 := qdConst_pos hd ht
  have h4 := Kd_le_one (d := d) hd hu0.le
  have h5 := Kd_nonneg (d := d) hu0.le
  have h6 := qd_pos hd (show 0 < u + t by linarith)
  calc Kd d u * qd d (u + t) ≤ 1 * qd d (u + t) := mul_le_mul_of_nonneg_right h4 h6.le
    _ ≤ qdConst d t * exp (-2 * u) := by
        rw [one_mul]; exact h1.trans (mul_le_mul_of_nonneg_left h2 h3.le)

/-- The FTC for `K(u) K(u+t)`: `∫ q(u) K(u+t) + ∫ K(u) q(u+t) = 1`. -/
lemma maA_add (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    maA d t + ∫ u in Ioi (0 : ℝ), Kd d u * qd d (u + t) = 1 := by
  have hi1 := integrableOn_qd_mul_Kd_add hd ht.le
  have hi2 := integrableOn_Kd_mul_qd_add hd ht
  have hder : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u => Kd d u * Kd d (u + t))
      (qd d u * Kd d (u + t) + Kd d u * qd d (u + t)) u := fun u hu => by
    have hu0 : (0 : ℝ) < u := hu
    have h2 : HasDerivAt (fun u => Kd d (u + t)) (qd d (u + t)) u := by
      simpa using (hasDerivAt_Kd (d := d) (show 0 < u + t by linarith)).comp_add_const u t
    exact (hasDerivAt_Kd hu0).mul h2
  have hc : ContinuousWithinAt (fun u => Kd d u * Kd d (u + t)) (Ici 0) 0 :=
    ((continuous_Kd hd).mul ((continuous_Kd hd).comp (by fun_prop))).continuousWithinAt
  have hl : Tendsto (fun u => Kd d u * Kd d (u + t)) atTop (𝓝 1) := by
    have h1 := tendsto_Kd_atTop (d := d)
    have h2 := tendsto_Kd_atTop (d := d) |>.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
    simpa using h1.mul h2
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc hder (hi1.add hi2) hl
  rw [integral_add hi1 hi2] at this
  rw [Kd_zero hd, zero_mul, sub_zero] at this
  exact this

/-- `(d-2) A = e^{2t} (d-2) (1 - A) + (e^{2t} - 1) J`. -/
lemma maA_relation (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    ((d : ℝ) - 2) * maA d t =
      exp (2 * t) * (((d : ℝ) - 2) * (1 - maA d t)) + (exp (2 * t) - 1) * maJ d t := by
  have hi1 := integrableOn_qd_mul_Kd_add hd ht.le
  have hi2 := integrableOn_Kd_mul_qd_add hd ht
  have hi3 := integrableOn_qd_mul_qd_add hd ht
  have hC : ∫ u in Ioi (0 : ℝ), Kd d u * qd d (u + t) = 1 - maA d t := by
    linarith [maA_add hd ht]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ((d : ℝ) - 2) * (qd d u * Kd d (u + t)) =
      exp (2 * t) * ((d : ℝ) - 2) * (Kd d u * qd d (u + t)) +
        (exp (2 * t) - 1) * (qd d u * qd d (u + t)) := fun u hu => by
    have hu0 : (0 : ℝ) < u := hu
    have e1 := qd_mul_exp_sub_one (d := d) hu0
    have e2 := qd_mul_exp_sub_one (d := d) (show 0 < u + t by linarith)
    have e3 : exp (2 * (u + t)) = exp (2 * u) * exp (2 * t) := by
      rw [← exp_add]; ring_nf
    rw [e3] at e2
    linear_combination (-qd d u) * e2 + (exp (2 * t) * qd d (u + t)) * e1
  have := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpt
  rw [integral_const_mul,
    integral_add (hi2.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul, hC] at this
  unfold maA maJ
  unfold maA at this
  linarith

/-- The derivative of `A` is `J`. -/
lemma hasDerivAt_maA (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) : HasDerivAt (maA d) (maJ d t) t := by
  have hs : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hq := integrableOn_qd hd
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t u => qd d u * Kd d (u + t)) (F' := fun t u => qd d u * qd d (u + t)) (x₀ := t)
    (bound := fun u => qd d u * qdConst d (t / 2)) hs
    (Eventually.of_forall fun x =>
      (measurable_qd.mul ((continuous_Kd hd).comp (by fun_prop)).measurable).aestronglyMeasurable)
    (integrableOn_qd_mul_Kd_add hd ht.le)
    ((measurable_qd.mul (measurable_qd.comp (by fun_prop))).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu x hx => ?_))
    (hq.mul_const _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu x hx => ?_))
  · exact this.2
  · have hu0 : (0 : ℝ) < u := hu
    have hx0 : t / 2 < x := hx
    have ht2 : 0 < t / 2 := by linarith
    rw [norm_mul, Real.norm_of_nonneg (qd_pos hd hu0).le,
      Real.norm_of_nonneg (qd_pos hd (by linarith)).le]
    exact mul_le_mul_of_nonneg_left (qd_le_const hd ht2 (by linarith)) (qd_pos hd hu0).le
  · have hu0 : (0 : ℝ) < u := hu
    have hx0 : t / 2 < x := hx
    have h2 : HasDerivAt (fun x => Kd d (u + x)) (qd d (u + x)) x := by
      simpa using (hasDerivAt_Kd (d := d) (show 0 < u + x by linarith)).comp_const_add u x
    exact h2.const_mul _

lemma hasDerivAt_maPsi (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (maPsi d) (2 * maJ d t) t := by
  unfold maPsi
  exact ((hasDerivAt_maA hd ht).const_mul 2).sub_const 1

lemma maA_nonneg (hd : 3 ≤ d) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ maA d t := by
  refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  exact mul_nonneg (qd_pos hd hu0).le (Kd_nonneg (by linarith))

lemma maA_le_one (hd : 3 ≤ d) {t : ℝ} (ht : 0 ≤ t) : maA d t ≤ 1 := by
  rw [← integral_qd hd]
  refine setIntegral_mono_on (integrableOn_qd_mul_Kd_add hd ht) (integrableOn_qd hd)
    measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  have := Kd_le_one (d := d) hd (show 0 ≤ u + t by linarith)
  nlinarith [qd_pos hd hu0]

lemma abs_maPsi_le (hd : 3 ≤ d) {t : ℝ} (ht : 0 ≤ t) : |maPsi d t| ≤ 1 := by
  have h0 := maA_nonneg hd ht
  have h1 := maA_le_one hd ht
  unfold maPsi
  rw [abs_le]; constructor <;> linarith

/-- **The ODE of the moving average**: `sinh t · Ψ' = (d-2) (cosh t · Ψ - sinh t)`, with `Ψ' = 2J`. -/
lemma maPsi_ode (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    sinh t * (2 * maJ d t) = ((d : ℝ) - 2) * (cosh t * maPsi d t - sinh t) := by
  have hrel := maA_relation hd ht
  have hx := exp_pos t
  have e2 : exp (2 * t) = exp t * exp t := by rw [← exp_add]; ring_nf
  have en : exp (-t) = (exp t)⁻¹ := exp_neg t
  rw [e2] at hrel
  rw [Real.sinh_eq, Real.cosh_eq, en]
  unfold maPsi
  have hxne := hx.ne'
  have e3 : (exp t - (exp t)⁻¹) / 2 * (2 * maJ d t) = (exp t * exp t - 1) * maJ d t * (exp t)⁻¹ := by
    field_simp
  rw [e3]
  have e4 : ((d : ℝ) - 2) * ((exp t + (exp t)⁻¹) / 2 * (2 * maA d t - 1) - (exp t - (exp t)⁻¹) / 2) =
      (((d : ℝ) - 2) * (maA d t * (exp t * exp t + 1) - exp t * exp t)) * (exp t)⁻¹ := by
    field_simp
    ring
  rw [e4]
  congr 1
  linear_combination (-1 : ℝ) * hrel

/-! ### `E` and the variance function `φ` -/

/-- `E(x) = ∫_0^∞ q(v) |x - v| dv`. -/
noncomputable def maE (d : ℕ) (x : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), qd d v * |x - v|

/-- `φ(τ) = ∫_0^∞ q(u) (E(u+τ) - E(u)) du`, the variance of the moving average at `τ ≥ 0`. -/
noncomputable def phiMA (d : ℕ) (τ : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), qd d u * (maE d (u + τ) - maE d u)

lemma integrableOn_qd_mul_abs_sub (hd : 3 ≤ d) (x : ℝ) :
    IntegrableOn (fun v => qd d v * |x - v|) (Ioi 0) :=
  integrableOn_qd_mul hd (C := 1 + |x|) (N := 1) (Measurable.aestronglyMeasurable (by fun_prop))
    (fun v hv => by
      have hv0 : (0 : ℝ) < v := hv
      rw [abs_abs, pow_one]
      have h1 : |x - v| ≤ |x| + |v| := abs_sub _ _
      rw [abs_of_pos hv0] at h1
      nlinarith [abs_nonneg x])

lemma abs_maE_sub_le (hd : 3 ≤ d) (x y : ℝ) : |maE d x - maE d y| ≤ |x - y| := by
  unfold maE
  rw [← integral_sub (integrableOn_qd_mul_abs_sub hd x) (integrableOn_qd_mul_abs_sub hd y)]
  have hb : ∀ v ∈ Ioi (0 : ℝ), ‖qd d v * |x - v| - qd d v * |y - v|‖ ≤ qd d v * |x - y| := fun v hv => by
    have hv0 : (0 : ℝ) < v := hv
    have hq := qd_pos hd hv0
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hq.le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    have := abs_abs_sub_abs_le_abs_sub (x - v) (y - v)
    simpa using this
  have := norm_integral_le_of_norm_le ((integrableOn_qd hd).mul_const |x - y|)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hb))
  rw [integral_mul_const, integral_qd hd, one_mul] at this
  simpa using this

lemma continuous_maE (hd : 3 ≤ d) : Continuous (maE d) := by
  have : LipschitzWith 1 (maE d) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using abs_maE_sub_le hd x y
  exact this.continuous

/-- The partial first moment `m(x) = ∫_0^x v q(v) dv`. -/
noncomputable def maMom (d : ℕ) (x : ℝ) : ℝ := ∫ v in Ioc (0 : ℝ) x, v * qd d v

/-- The first moment `∫_0^∞ v q(v) dv`. -/
noncomputable def maMomInf (d : ℕ) : ℝ := ∫ v in Ioi (0 : ℝ), v * qd d v

lemma integrableOn_id_mul_qd (hd : 3 ≤ d) : IntegrableOn (fun v => v * qd d v) (Ioi 0) := by
  refine (integrableOn_qd_mul hd (g := fun v => v) (C := 1) (N := 1)
    measurable_id.aestronglyMeasurable (fun v hv => ?_)).congr
    (ae_of_all _ fun v => mul_comm _ _)
  have hv0 : (0 : ℝ) < v := hv
  rw [abs_of_pos hv0]; linarith

lemma integral_Ioi_qd (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    ∫ v in Ioi x, qd d v = 1 - Kd d x := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (a := x) (g := Kd d) (g' := qd d) (l := 1)
    (continuous_Kd hd).continuousWithinAt
    (fun v hv => hasDerivAt_Kd (hx.trans hv)) (fun v hv => (qd_pos hd (hx.trans hv)).le)
    tendsto_Kd_atTop
  exact this

lemma integral_Ioc_qd (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    ∫ v in Ioc 0 x, qd d v = Kd d x := by
  have h := integral_qd hd
  rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((integrableOn_qd hd).mono_set Ioc_subset_Ioi_self)
    ((integrableOn_qd hd).mono_set (Ioi_subset_Ioi hx.le)), integral_Ioi_qd hd hx] at h
  linarith

/-- The closed form `E(x) = x (2K(x) - 1) + m_∞ - 2 m(x)` on `x > 0`. -/
lemma maE_eq (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    maE d x = x * (2 * Kd d x - 1) + maMomInf d - 2 * maMom d x := by
  have hq := integrableOn_qd hd
  have hm := integrableOn_id_mul_qd hd
  have hq1 : IntegrableOn (qd d) (Ioc 0 x) := hq.mono_set Ioc_subset_Ioi_self
  have hq2 : IntegrableOn (qd d) (Ioi x) := hq.mono_set (Ioi_subset_Ioi hx.le)
  have hm1 : IntegrableOn (fun v => v * qd d v) (Ioc 0 x) := hm.mono_set Ioc_subset_Ioi_self
  have hm2 : IntegrableOn (fun v => v * qd d v) (Ioi x) := hm.mono_set (Ioi_subset_Ioi hx.le)
  have hsplit : maMomInf d = maMom d x + ∫ v in Ioi x, v * qd d v := by
    unfold maMomInf maMom
    rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hm1 hm2]
  have hi := integrableOn_qd_mul_abs_sub hd x
  unfold maE
  rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hx.le))]
  have h1 : ∫ v in Ioc 0 x, qd d v * |x - v| = x * Kd d x - maMom d x := by
    have : ∀ v ∈ Ioc 0 x, qd d v * |x - v| = x * qd d v - v * qd d v := fun v hv => by
      rw [abs_of_nonneg (by linarith [hv.2])]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc this, integral_sub (hq1.const_mul x) hm1,
      integral_const_mul, integral_Ioc_qd hd hx]
    rfl
  have h2 : ∫ v in Ioi x, qd d v * |x - v| =
      (∫ v in Ioi x, v * qd d v) - x * (1 - Kd d x) := by
    have : ∀ v ∈ Ioi x, qd d v * |x - v| = v * qd d v - x * qd d v := fun v hv => by
      have hv0 : x < v := hv
      rw [abs_of_neg (by linarith)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_sub hm2 (hq2.const_mul x),
      integral_const_mul, integral_Ioi_qd hd hx]
  rw [h1, h2, hsplit]
  ring

lemma hasDerivAt_maMom (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) : HasDerivAt (maMom d) (x * qd d x) x := by
  have hint : ∀ y, 0 < y → maMom d y = ∫ v in (0 : ℝ)..y, v * qd d v := fun y hy => by
    rw [intervalIntegral.integral_of_le hy.le]; rfl
  have hm := integrableOn_id_mul_qd hd
  have h1 : IntervalIntegrable (fun v => v * qd d v) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact hm.mono_set Ioc_subset_Ioi_self
  have hc : ContinuousAt (fun v => v * qd d v) x :=
    continuousAt_id.mul (continuousOn_qd.continuousAt (Ioi_mem_nhds hx))
  have hm' : StronglyMeasurableAtFilter (fun v => v * qd d v) (𝓝 x) :=
    (measurable_id.mul measurable_qd).stronglyMeasurable.stronglyMeasurableAtFilter
  have := intervalIntegral.integral_hasDerivAt_right h1 hm' hc
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using hint y hy

/-- `E' = 2K - 1` on `x > 0`. -/
lemma hasDerivAt_maE (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (maE d) (2 * Kd d x - 1) x := by
  have h1 : HasDerivAt (fun y => y * (2 * Kd d y - 1) + maMomInf d - 2 * maMom d y)
      (1 * (2 * Kd d x - 1) + x * (2 * qd d x) - 2 * (x * qd d x)) x :=
    (((hasDerivAt_id x).mul (((hasDerivAt_Kd hx).const_mul 2).sub_const 1)).add_const _).sub
      ((hasDerivAt_maMom hd hx).const_mul 2)
  have h2 : HasDerivAt (fun y => y * (2 * Kd d y - 1) + maMomInf d - 2 * maMom d y)
      (2 * Kd d x - 1) x := by
    convert h1 using 1; ring
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using maE_eq hd hy

lemma abs_two_Kd_sub_one_le (hd : 3 ≤ d) {x : ℝ} (hx : 0 ≤ x) : |2 * Kd d x - 1| ≤ 1 := by
  have h0 := Kd_nonneg (d := d) hx
  have h1 := Kd_le_one hd hx
  rw [abs_le]; constructor <;> linarith

lemma integrableOn_qd_mul_maE_add (hd : 3 ≤ d) (τ : ℝ) :
    IntegrableOn (fun u => qd d u * maE d (u + τ)) (Ioi 0) :=
  integrableOn_qd_mul hd (C := |maE d τ| + |maE d 0| + (|τ| + 1) * 2 + 1) (N := 1)
    (((continuous_maE hd).comp (by fun_prop)).aestronglyMeasurable)
    (fun u hu => by
      have hu0 : (0 : ℝ) < u := hu
      have h1 := abs_maE_sub_le (d := d) hd (u + τ) τ
      have h2 : |u + τ - τ| = u := by simp [abs_of_pos hu0]
      rw [h2] at h1
      have h3 : |maE d (u + τ)| ≤ |maE d τ| + u := by
        have := abs_sub_abs_le_abs_sub (maE d (u + τ)) (maE d τ)
        linarith
      rw [pow_one]
      nlinarith [abs_nonneg (maE d τ), abs_nonneg (maE d 0), abs_nonneg τ])

lemma phiMA_eq_sub (hd : 3 ≤ d) (τ : ℝ) :
    phiMA d τ = (∫ u in Ioi (0 : ℝ), qd d u * maE d (u + τ)) -
      ∫ u in Ioi (0 : ℝ), qd d u * maE d (u + 0) := by
  unfold phiMA
  rw [← integral_sub (integrableOn_qd_mul_maE_add hd τ) (integrableOn_qd_mul_maE_add hd 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [add_zero]; ring

lemma phiMA_zero : phiMA d 0 = 0 := by
  simp [phiMA]

/-- `φ' = Ψ` on `τ > 0`. -/
lemma hasDerivAt_phiMA (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (phiMA d) (maPsi d τ) τ := by
  have hq := integrableOn_qd hd
  have hs : Ioi (τ / 2) ∈ 𝓝 τ := Ioi_mem_nhds (by linarith)
  have hmE := (continuous_maE (d := d) hd)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t u => qd d u * maE d (u + t)) (F' := fun t u => qd d u * (2 * Kd d (u + t) - 1))
    (x₀ := τ) (bound := fun u => qd d u) hs
    (Eventually.of_forall fun x =>
      (measurable_qd.mul (hmE.comp (by fun_prop)).measurable).aestronglyMeasurable)
    (integrableOn_qd_mul_maE_add hd τ)
    ((measurable_qd.mul (((continuous_Kd hd).comp (by fun_prop)).measurable.const_mul 2
      |>.sub_const 1)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu x hx => ?_))
    hq
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu x hx => ?_))
  · have h2 := this.2
    have e : ∫ u in Ioi (0 : ℝ), qd d u * (2 * Kd d (u + τ) - 1) = maPsi d τ := by
      have hi := (integrableOn_qd_mul_Kd_add hd hτ.le).const_mul 2
      have : ∀ u ∈ Ioi (0 : ℝ), qd d u * (2 * Kd d (u + τ) - 1) =
          2 * (qd d u * Kd d (u + τ)) - qd d u := fun u _ => by ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, integral_sub hi hq, integral_const_mul,
        integral_qd hd]
      rfl
    rw [e] at h2
    have hsub : HasDerivAt (fun t => (∫ u in Ioi (0 : ℝ), qd d u * maE d (u + t)) -
        ∫ u in Ioi (0 : ℝ), qd d u * maE d (u + 0)) (maPsi d τ) τ := h2.sub_const _
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun t => phiMA_eq_sub hd t)
  · have hu0 : (0 : ℝ) < u := hu
    have hx0 : τ / 2 < x := hx
    rw [norm_mul, Real.norm_of_nonneg (qd_pos hd hu0).le, Real.norm_eq_abs]
    have := abs_two_Kd_sub_one_le (d := d) hd (show 0 ≤ u + x by linarith)
    nlinarith [qd_pos hd hu0]
  · have hu0 : (0 : ℝ) < u := hu
    have hx0 : τ / 2 < x := hx
    have h2 : HasDerivAt (fun x => maE d (u + x)) (2 * Kd d (u + x) - 1) x := by
      simpa using (hasDerivAt_maE (d := d) hd (show 0 < u + x by linarith)).comp_const_add u x
    exact h2.const_mul _

lemma abs_phiMA_sub_le (hd : 3 ≤ d) (τ τ' : ℝ) : |phiMA d τ - phiMA d τ'| ≤ |τ - τ'| := by
  rw [phiMA_eq_sub hd, phiMA_eq_sub hd]
  have e : ∀ a b c : ℝ, a - c - (b - c) = a - b := fun _ _ _ => by ring
  rw [e, ← integral_sub (integrableOn_qd_mul_maE_add hd τ) (integrableOn_qd_mul_maE_add hd τ')]
  have hb : ∀ u ∈ Ioi (0 : ℝ), ‖qd d u * maE d (u + τ) - qd d u * maE d (u + τ')‖ ≤
      qd d u * |τ - τ'| := fun u hu => by
    have hu0 : (0 : ℝ) < u := hu
    have hq := qd_pos hd hu0
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hq.le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    have := abs_maE_sub_le (d := d) hd (u + τ) (u + τ')
    simpa using this
  have := norm_integral_le_of_norm_le ((integrableOn_qd hd).mul_const |τ - τ'|)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hb))
  rw [integral_mul_const, integral_qd hd, one_mul] at this
  simpa using this

lemma continuous_phiMA (hd : 3 ≤ d) : Continuous (phiMA d) := by
  have : LipschitzWith 1 (phiMA d) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using abs_phiMA_sub_le hd x y
  exact this.continuous

end GMCTilings
