import GMCTilings.Field.Moments

/-!
# Integrals of the kernel `q_d` over intervals

Elementary facts used for the Wiener integrals of Theorem 7.3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open GMCTilings (Kd qd)

namespace OddDimQuantumCones.Wi

variable {d : ℕ}

/-! ### Integrals of `q_d` -/

lemma integral_qd_Ioi (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) : ∫ v in Ioi a, qd d v = 1 - Kd d a :=
  integral_Ioi_of_hasDerivAt_of_nonneg (GMCTilings.continuous_Kd hd).continuousWithinAt
    (fun _ hu => GMCTilings.hasDerivAt_Kd (lt_of_le_of_lt ha hu))
    (fun _ hu => GMCTilings.qd_nonneg_of_pos hd (lt_of_le_of_lt ha hu)) GMCTilings.tendsto_Kd_atTop

lemma integrableOn_qd_Ioi (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) : IntegrableOn (qd d) (Ioi a) :=
  (GMCTilings.integrableOn_qd hd).mono_set (Ioi_subset_Ioi ha)

lemma integral_qd_Ioc (hd : 3 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ v in Ioc a b, qd d v = Kd d b - Kd d a := by
  have h := setIntegral_union (f := qd d) (μ := volume) (s := Ioc a b) (t := Ioi b)
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi ((integrableOn_qd_Ioi hd ha).mono_set Ioc_subset_Ioi_self)
    (integrableOn_qd_Ioi hd (ha.trans hab))
  rw [Ioc_union_Ioi_eq_Ioi hab, integral_qd_Ioi hd ha, integral_qd_Ioi hd (ha.trans hab)] at h
  linarith

lemma integrableOn_qd_linear (hd : 3 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun v => qd d (r + v) * (1 + v)) (Ioi 0) := by
  have h1 : IntegrableOn (fun v => qd d v * (1 + v)) (Ioi 0) :=
    GMCTilings.integrableOn_qd_mul hd (C := 1) (N := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      fun u hu => by rw [abs_of_nonneg (by linarith)]; simp
  have h2 : IntegrableOn (fun v => qd d (v + r) * (1 + (v + r))) (Ioi 0) := by
    have := (measurePreserving_add_right volume r).integrableOn_comp_preimage
      (Homeomorph.addRight r).measurableEmbedding (f := fun v => qd d v * (1 + v)) (s := Ioi r)
    have e : (fun v => v + r) ⁻¹' Ioi r = Ioi (0 : ℝ) := by ext v; simp
    rw [e] at this
    exact this.2 (h1.mono_set (Ioi_subset_Ioi hr))
  refine h2.mono' (((GMCTilings.measurable_qd.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
  have hv' : (0 : ℝ) < v := hv
  have hq := GMCTilings.qd_nonneg_of_pos (d := d) hd (show 0 < v + r by linarith)
  rw [add_comm r v, norm_mul, Real.norm_of_nonneg hq, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) hq

lemma integrable_qd_window (hd : 3 ≤ d) {u r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun v => qd d (r + u - v)) (Ioc 0 u) := by
  have h := (integrableOn_qd_Ioi (d := d) hd hr)
  have := ((Measure.measurePreserving_sub_left volume (r + u)).integrableOn_comp_preimage
      (Homeomorph.subLeft (r + u)).measurableEmbedding (f := qd d) (s := Ici r)).2
      ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 h)
  refine IntegrableOn.mono_set this fun v hv => ?_
  show r ≤ r + u - v
  linarith [hv.2]

lemma integral_qd_window (hd : 3 ≤ d) {u r s : ℝ} (hr : 0 ≤ r) (hsu : s ≤ u) :
    ∫ v in Ioc s u, qd d (r + u - v) = Kd d (r + u - s) - Kd d r := by
  rw [← intervalIntegral.integral_of_le hsu, intervalIntegral.integral_comp_sub_left (fun v => qd d v) (r + u),
    show r + u - u = r by ring, intervalIntegral.integral_of_le (by linarith), integral_qd_Ioc hd hr (by linarith)]

end OddDimQuantumCones.Wi
