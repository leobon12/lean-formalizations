import ThickPoints.StatementCheckKernel

/-! # Step F9a, part 1: the overlap function `q` and its logarithmic integral

`prof K w u = (q(w/u) - 1_{u ≥ 1}) / u`, `far K w u` is its part `u ≥ 1`. For `w ≠ 0` both are integrable on `(0,∞)`, and `∫ prof K w = c - log ‖w‖` (`exists_integral_prof`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Ne

variable {d : ℕ} {K : Space d → ℝ}

theorem overlap_comp (hK : IsBandKernel K) (U : Space d ≃ₗᵢ[ℝ] Space d) (v : Space d) : overlap K (U v) = overlap K v := by
  unfold overlap
  rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hK.radial (U y) y (U.norm_map y), ← map_add, hK.radial (U (y + v)) (y + v) (U.norm_map _)]

theorem overlap_eq_of_norm_eq (hK : IsBandKernel K) {v w : Space d} (h : ‖v‖ = ‖w‖) : overlap K v = overlap K w := by
  have h1 := overlap_comp hK ((ℝ ∙ (v - w))ᗮ.reflection) v
  rw [Submodule.reflection_sub h] at h1
  exact h1.symm

theorem overlap_eq_zero (hK : IsBandKernel K) {v : Space d} (h : 2 < ‖v‖) : overlap K v = 0 := by
  unfold overlap
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.zero_apply]
  rcases lt_or_ge 1 ‖y‖ with h1 | h1
  · rw [hK.support y h1, zero_mul]
  · have h2 : ‖v‖ ≤ ‖y + v‖ + ‖y‖ := by
      have := norm_sub_le (y + v) y
      rwa [add_sub_cancel_left] at this
    rw [hK.support (y + v) (by linarith), mul_zero]

theorem measurable_overlap (hK : IsBandKernel K) : Measurable (overlap K) := by
  have h : Measurable fun p : Space d × Space d => K p.2 * K (p.2 + p.1) :=
    (hK.measurable.comp measurable_snd).mul (hK.measurable.comp (measurable_snd.add measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Space d)))).measurable

theorem exists_modulus (hK : IsBandKernel K) : ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ v, 1 - overlap K v ≤ C * ‖v‖ ^ (2 * ν) := by
  obtain ⟨ν, C, hν, -, hC⟩ := hK.modulus
  refine ⟨ν, max C 0, hν, le_max_right _ _, fun v => ?_⟩
  have h1 := hC v
  rw [← ST.two_mul_one_sub_overlap hK v] at h1
  have h0 : 0 ≤ ‖v‖ ^ (2 * ν) := by positivity
  have h2 : C * min 1 (‖v‖ ^ (2 * ν)) ≤ max C 0 * ‖v‖ ^ (2 * ν) :=
    mul_le_mul (le_max_left _ _) (min_le_right _ _) (le_min zero_le_one h0) (le_max_right _ _)
  have h3 := ST.overlap_le_one hK v
  linarith

variable (K) in
/-- `(q(w/u) - 1_{u ≥ 1}) / u`. -/
def prof (w : Space d) (u : ℝ) : ℝ := (overlap K (u⁻¹ • w) - if 1 ≤ u then 1 else 0) / u

variable (K) in
/-- The part `u ≥ 1` of `prof`. -/
def far (w : Space d) (u : ℝ) : ℝ := if 1 ≤ u then (overlap K (u⁻¹ • w) - 1) / u else 0

variable (K) in
/-- `A(w) = ∫_1^∞ (q(w/u) - 1) du/u`. -/
def farInt (w : Space d) : ℝ := ∫ u in Ioi (0 : ℝ), far K w u

theorem measurable_far (hK : IsBandKernel K) : Measurable fun p : Space d × ℝ => far K p.1 p.2 := by
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ measurable_const
  exact (((measurable_overlap hK).comp (measurable_snd.inv.smul measurable_fst)).sub_const 1).div measurable_snd

theorem measurable_prof (hK : IsBandKernel K) (w : Space d) : Measurable (prof K w) := by
  refine (((measurable_overlap hK).comp (measurable_id.inv.smul measurable_const)).sub ?_).div measurable_id
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem far_nonpos (hK : IsBandKernel K) (w : Space d) (u : ℝ) : far K w u ≤ 0 := by
  unfold far
  split_ifs with h
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [ST.overlap_le_one hK (u⁻¹ • w)]) (by linarith)
  · exact le_rfl

/-- `|prof| = prof - 2 far` on `(0,∞)`. -/
theorem abs_prof (hK : IsBandKernel K) (w : Space d) {u : ℝ} (hu : 0 < u) : |prof K w u| = prof K w u - 2 * far K w u := by
  have h1 := far_nonpos hK w u
  unfold prof
  unfold far at h1 ⊢
  split_ifs with h
  · rw [ite_eq_left h] at h1; rw [abs_of_nonpos h1]; ring
  · rw [sub_zero, abs_of_nonneg (div_nonneg (ST.overlap_nonneg hK _) hu.le)]; ring

theorem exists_far_bound (hK : IsBandKernel K) : ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ (∀ w, IntegrableOn (far K w) (Ioi 0)) ∧ ∀ w, |farInt K w| ≤ C * ‖w‖ ^ (2 * ν) := by
  obtain ⟨ν, C, hν, hC0, hC⟩ := exists_modulus hK
  set D : ℝ → ℝ := (Ici (1 : ℝ)).indicator fun u => u ^ (-1 - 2 * ν) with hD
  have hDi : Integrable D := by
    rw [hD, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hD0 : ∀ u, 0 ≤ D u := fun u => indicator_nonneg (fun v hv => Real.rpow_nonneg (zero_le_one.trans hv) _) u
  have hb : ∀ w u, ‖far K w u‖ ≤ C * ‖w‖ ^ (2 * ν) * D u := fun w u => by
    by_cases h : 1 ≤ u
    · have hu : 0 < u := by linarith
      rw [Real.norm_eq_abs, abs_of_nonpos (far_nonpos hK w u), hD, indicator_of_mem (mem_Ici.2 h)]
      unfold far
      rw [ite_eq_left h, ← neg_div, div_le_iff₀ hu]
      have h1 := hC (u⁻¹ • w)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu), Real.mul_rpow (inv_pos.2 hu).le (norm_nonneg w), Real.inv_rpow hu.le] at h1
      have h2 : u ^ (-1 - 2 * ν) * u = (u ^ (2 * ν))⁻¹ := by
        rw [← Real.rpow_neg hu.le, ← Real.rpow_add_one hu.ne']; congr 1; ring
      calc -(overlap K (u⁻¹ • w) - 1) ≤ C * ((u ^ (2 * ν))⁻¹ * ‖w‖ ^ (2 * ν)) := by linarith
        _ = _ := by rw [mul_assoc, h2]; ring
    · unfold far
      rw [ite_eq_right h, norm_zero]
      exact mul_nonneg (by positivity) (hD0 u)
  have hm : ∀ w, Measurable (far K w) := fun w => (measurable_far hK).comp (measurable_const.prodMk measurable_id)
  refine ⟨ν, C * ∫ u in Ioi (0 : ℝ), D u, hν, mul_nonneg hC0 (integral_nonneg fun u => hD0 u), fun w => ?_, fun w => ?_⟩
  · exact ((hDi.const_mul _).integrableOn).mono' (hm w).aestronglyMeasurable (Eventually.of_forall (hb w))
  · have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ))) (hDi.const_mul (C * ‖w‖ ^ (2 * ν))).integrableOn (Eventually.of_forall (hb w))
    rw [integral_const_mul] at h1
    refine h1.trans (le_of_eq ?_)
    ring

theorem integrableOn_far (hK : IsBandKernel K) (w : Space d) : IntegrableOn (far K w) (Ioi 0) := by
  obtain ⟨_, _, _, _, h, _⟩ := exists_far_bound hK
  exact h w

theorem measurable_farInt (hK : IsBandKernel K) : Measurable (farInt K) :=
  ((measurable_far hK).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem integrableOn_prof (hK : IsBandKernel K) {w : Space d} (hw : w ≠ 0) : IntegrableOn (prof K w) (Ioi 0) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : IntegrableOn (fun u => prof K w u - far K w u) (Ioi 0) := by
    have hb : ∀ u ∈ Ioi (0 : ℝ), ‖prof K w u - far K w u‖ ≤ (Ioc (0 : ℝ) 1).indicator (fun _ => 2 / ‖w‖) u := fun u hu => by
      have hu0 : (0 : ℝ) < u := hu
      unfold prof far
      by_cases h : 1 ≤ u
      · rw [ite_eq_left h, ite_eq_left h, sub_self, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) u
      · rw [ite_eq_right h, ite_eq_right h, indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu0, (not_le.1 h).le⟩), sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ST.overlap_nonneg hK _) hu0.le)]
        rcases lt_or_ge 2 ‖u⁻¹ • w‖ with h2 | h2
        · rw [overlap_eq_zero hK h2, zero_div]; positivity
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu0), inv_mul_le_iff₀ hu0] at h2
          rw [div_le_div_iff₀ hu0 hw0]
          nlinarith [ST.overlap_le_one hK (u⁻¹ • w), ST.overlap_nonneg hK (u⁻¹ • w)]
    refine Integrable.mono' (g := (Ioc (0 : ℝ) 1).indicator fun _ => 2 / ‖w‖) ?_ ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
    · exact ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn
    · exact ((measurable_prof hK w).sub ((measurable_far hK).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have h2 := h1.add (integrableOn_far hK w)
  refine h2.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply, sub_add_cancel]

/-- `∫ (1_{1 ≤ sv} - 1_{1 ≤ v}) dv/v = log s`. -/
theorem integral_cutoff {s : ℝ} (hs : 0 < s) :
    ∫ v in Ioi (0 : ℝ), ((if 1 ≤ s * v then (1 : ℝ) else 0) - if 1 ≤ v then 1 else 0) / v = Real.log s := by
  rcases le_total 1 s with h | h
  · have e : ∀ v ∈ Ioi (0 : ℝ), ((if 1 ≤ s * v then (1 : ℝ) else 0) - if 1 ≤ v then 1 else 0) / v = (Ico s⁻¹ 1).indicator (fun v => v⁻¹) v := fun v hv => by
      have hv0 : (0 : ℝ) < v := hv
      by_cases h1 : 1 ≤ v
      · rw [ite_eq_left h1, ite_eq_left (by nlinarith), sub_self, zero_div, indicator_of_notMem fun h2 => (not_lt.2 h1) h2.2]
      · by_cases h2 : 1 ≤ s * v
        · rw [ite_eq_left h2, ite_eq_right h1, sub_zero, one_div, indicator_of_mem (show v ∈ Ico s⁻¹ 1 from ⟨by rwa [inv_le_iff_one_le_mul₀' hs], not_le.1 h1⟩)]
        · rw [ite_eq_right h2, ite_eq_right h1, sub_self, zero_div, indicator_of_notMem fun h3 => h2 (by rw [← inv_le_iff_one_le_mul₀' hs]; exact h3.1)]
    have h0 : 0 < s⁻¹ := inv_pos.2 hs
    rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ico, inter_eq_right.2 (show Ico s⁻¹ 1 ⊆ Ioi 0 from fun v hv => h0.trans_le hv.1), integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (inv_le_one_of_one_le₀ h), integral_inv_of_pos h0 one_pos, one_div, inv_inv]
  · have h0 : 0 < s⁻¹ := inv_pos.2 hs
    have e : ∀ v ∈ Ioi (0 : ℝ), ((if 1 ≤ s * v then (1 : ℝ) else 0) - if 1 ≤ v then 1 else 0) / v = -(Ico 1 s⁻¹).indicator (fun v => v⁻¹) v := fun v hv => by
      have hv0 : (0 : ℝ) < v := hv
      by_cases h1 : 1 ≤ s * v
      · rw [ite_eq_left h1, ite_eq_left (by nlinarith), sub_self, zero_div, indicator_of_notMem fun h2 => (not_le.2 h2.2) (by rwa [inv_le_iff_one_le_mul₀' hs]), neg_zero]
      · have h3 : v < s⁻¹ := by rw [← not_le, inv_le_iff_one_le_mul₀' hs]; exact h1
        by_cases h2 : 1 ≤ v
        · rw [ite_eq_right h1, ite_eq_left h2, indicator_of_mem (show v ∈ Ico 1 s⁻¹ from ⟨h2, h3⟩), zero_sub, neg_div, one_div]
        · rw [ite_eq_right h1, ite_eq_right h2, sub_self, zero_div, indicator_of_notMem fun h4 => h2 h4.1, neg_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_neg, setIntegral_indicator measurableSet_Ico, inter_eq_right.2 (show Ico 1 s⁻¹ ⊆ Ioi 0 from fun v hv => one_pos.trans_le hv.1), integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (one_le_inv₀ hs |>.2 h), integral_inv_of_pos one_pos h0, div_one, Real.log_inv, neg_neg]

/-- **`∫_0^∞ (q(w/u) - 1_{u ≥ 1}) du/u = c - log ‖w‖`**. -/
theorem exists_integral_prof (hK : IsBandKernel K) : ∃ c : ℝ, ∀ w : Space d, w ≠ 0 → ∫ u in Ioi (0 : ℝ), prof K w u = c - Real.log ‖w‖ := by
  by_cases hex : ∃ e : Space d, ‖e‖ = 1
  · obtain ⟨e, he⟩ := hex
    have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; exact zero_ne_one he
    refine ⟨∫ u in Ioi (0 : ℝ), prof K e u, fun w hw => ?_⟩
    have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
    set s := ‖w‖ with hsdef
    have h1 := integral_comp_mul_left_Ioi (prof K w) 0 hs
    rw [mul_zero, smul_eq_mul] at h1
    have h2 : ∀ v ∈ Ioi (0 : ℝ), s * prof K w (s * v) = prof K e v - ((if 1 ≤ s * v then (1 : ℝ) else 0) - if 1 ≤ v then 1 else 0) / v := fun v hv => by
      have hv0 : (0 : ℝ) < v := hv
      have h3 : overlap K ((s * v)⁻¹ • w) = overlap K (v⁻¹ • e) := by
        refine overlap_eq_of_norm_eq hK ?_
        rw [norm_smul, norm_smul, he, ← hsdef, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hs hv0)), abs_of_pos (inv_pos.2 hv0)]
        field_simp
      unfold prof
      rw [h3]
      field_simp
      ring
    have h4 : ∫ u in Ioi (0 : ℝ), prof K w u = ∫ v in Ioi (0 : ℝ), s * prof K w (s * v) := by
      rw [integral_const_mul, h1, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    have hi1 : IntegrableOn (fun v => s * prof K w (s * v)) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (prof K w) 0 hs).2 (by rw [mul_zero]; exact integrableOn_prof hK hw)
      exact this.const_mul s
    have hi2 : IntegrableOn (fun v : ℝ => ((if 1 ≤ s * v then (1 : ℝ) else 0) - if 1 ≤ v then 1 else 0) / v) (Ioi 0) := by
      refine ((integrableOn_prof hK he0).sub hi1).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_))
      simp only [Pi.sub_apply]
      rw [h2 v hv]; ring
    rw [h4, setIntegral_congr_fun measurableSet_Ioi h2, integral_sub (integrableOn_prof hK he0) hi2, integral_cutoff hs]
  · refine ⟨0, fun w hw => (hex ⟨‖w‖⁻¹ • w, ?_⟩).elim⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

end ThickPoints.Ne
