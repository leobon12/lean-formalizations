import ThickPoints.SkelRT2
import ThickPoints.StatementCheckKernel

/-!
# G8, part (b): averaging a Lipschitz function

The weights of `avgOp K s` are nonnegative, have total mass one and live on `‖x - y‖ < 2s`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Ok

variable {d : ℕ} {K : Space d → ℝ}

/-- `K` is integrable: it is square integrable and has bounded support. -/
theorem integrable_kernel (hK : IsBandKernel K) : Integrable K := by
  have h1 : IntegrableOn K (Metric.closedBall 0 1) := by
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space d) 1)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact ((ST.memLp_kernel hK).restrict _).integrable (by norm_num)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hx (hK.support x (not_le.1 h))

/-- `∫ K > 0`. -/
theorem integral_kernel_pos (hK : IsBandKernel K) : 0 < ∫ y, K y := by
  refine lt_of_le_of_ne (integral_nonneg hK.nonneg) fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg hK.nonneg (integrable_kernel hK)).1 h.symm
  have h2 : ∫ x, K x ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1] with x hx
    rw [hx]; simp
  rw [hK.norm_sq] at h2
  exact one_ne_zero h2

/-- The weight of `avgOp` at the scale `u`. -/
def wt (K : Space d → ℝ) (u : ℝ) (x y : Space d) : ℝ := (u ^ d)⁻¹ * K (u⁻¹ • (x - y))

theorem wt_nonneg (hK : IsBandKernel K) {u : ℝ} (hu : 0 < u) (x y : Space d) : 0 ≤ wt K u x y :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hu.le _)) (hK.nonneg _)

theorem wt_eq_zero (hK : IsBandKernel K) {u : ℝ} (hu : 0 < u) {x y : Space d} (h : u < ‖x - y‖) : wt K u x y = 0 := by
  rw [wt, hK.support _ ?_, mul_zero]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.le), inv_mul_eq_div, one_lt_div hu]
  exact h

theorem integrable_wt (hK : IsBandKernel K) {u : ℝ} (hu : 0 < u) (x : Space d) : Integrable (wt K u x) :=
  (((integrable_kernel hK).comp_smul (inv_ne_zero hu.ne')).comp_sub_left x).const_mul _

theorem integral_wt (K : Space d → ℝ) {u : ℝ} (hu : 0 < u) (x : Space d) : ∫ y, wt K u x y = ∫ y, K y := by
  unfold wt
  rw [integral_const_mul, integral_sub_left_eq_self (fun y => K (u⁻¹ • y)) volume x, Measure.integral_comp_smul]
  have h : u ^ d ≠ 0 := pow_ne_zero _ hu.ne'
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hu d), smul_eq_mul, inv_mul_cancel_left₀ h]

theorem measurable_wt (hK : IsBandKernel K) (x : Space d) : Measurable fun p : ℝ × Space d => wt K p.1 x p.2 :=
  (measurable_fst.pow_const _).inv.mul (hK.measurable.comp (measurable_fst.inv.smul (measurable_const.sub measurable_snd)))

theorem avgOp_eq (K : Space d → ℝ) (s : ℝ) (φ : Space d → ℝ) (x : Space d) :
    RT2.avgOp K s φ x = (Real.log 2 * ∫ y, K y)⁻¹ * ∫ u in Ioo s (2 * s), (∫ y, wt K u x y * φ y) / u := rfl

/-- `∫_s^{2s} du/u = log 2`. -/
theorem integral_inv_slab {s : ℝ} (hs : 0 < s) : ∫ u in Ioo s (2 * s), u⁻¹ = Real.log 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), integral_inv_of_pos hs (by linarith), mul_div_assoc, div_self hs.ne', mul_one]

/-- **`avgOp K s φ x` depends only on `φ` on the closed ball of radius `2s`.** -/
theorem avgOp_eq_zero (hK : IsBandKernel K) {s : ℝ} (hs : 0 < s) {φ : Space d → ℝ} {x : Space d} (h : ∀ y, ‖y - x‖ ≤ 2 * s → φ y = 0) :
    RT2.avgOp K s φ x = 0 := by
  rw [avgOp_eq, setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioo fun u hu => ?_, integral_zero, mul_zero]
  have h0 : ∀ y, wt K u x y * φ y = 0 := fun y => by
    by_cases hy : ‖y - x‖ ≤ 2 * s
    · rw [h y hy, mul_zero]
    · rw [wt_eq_zero hK (hs.trans hu.1), zero_mul]
      rw [norm_sub_rev]; exact hu.2.trans (not_le.1 hy)
  simp only [h0, integral_zero, zero_div]

/-- Averages of a function which is within `δ` of `φ x` on the ball of radius `2s`. -/
theorem abs_avgOp_sub_le (hK : IsBandKernel K) {s δ : ℝ} (hs : 0 < s) {φ : Space d → ℝ} (hφ : Measurable φ) {x : Space d}
    (h : ∀ y, ‖x - y‖ ≤ 2 * s → |φ y - φ x| ≤ δ) : |RT2.avgOp K s φ x - φ x| ≤ δ := by
  have hI := integral_kernel_pos hK
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h x (by simp [hs.le]))
  set I := ∫ y, K y with hIdef
  -- one scale
  have key : ∀ u ∈ Ioo s (2 * s), |(∫ y, wt K u x y * φ y) - I * φ x| ≤ I * δ := by
    intro u hu
    have hu0 : 0 < u := hs.trans hu.1
    have hb : ∀ y, |wt K u x y * (φ y - φ x)| ≤ wt K u x y * δ := fun y => by
      rw [abs_mul, abs_of_nonneg (wt_nonneg hK hu0 x y)]
      by_cases hy : ‖x - y‖ ≤ 2 * s
      · exact mul_le_mul_of_nonneg_left (h y hy) (wt_nonneg hK hu0 x y)
      · rw [wt_eq_zero hK hu0 (hu.2.trans (not_le.1 hy)), zero_mul, zero_mul]
    have hw := integrable_wt hK hu0 x
    have hi : Integrable fun y => wt K u x y * (φ y - φ x) :=
      (hw.mul_const δ).mono' (hw.1.mul (hφ.sub measurable_const).aestronglyMeasurable) (Eventually.of_forall hb)
    have e : (∫ y, wt K u x y * φ y) - I * φ x = ∫ y, wt K u x y * (φ y - φ x) := by
      have h1 : ∀ y, wt K u x y * φ y = wt K u x y * (φ y - φ x) + wt K u x y * φ x := fun y => by ring
      simp only [h1]
      rw [integral_add hi (hw.mul_const _), integral_mul_const, integral_wt K hu0, hIdef]; ring
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hw.mul_const δ) (Eventually.of_forall hb)).trans_eq ?_
    rw [integral_mul_const, integral_wt K hu0]
  have hinv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo s (2 * s)) := HigherDimLFPP.integrableOn_inv_Ioo hs _
  have hmeas : AEStronglyMeasurable (fun u => ((∫ y, wt K u x y * φ y) - I * φ x) / u) (volume.restrict (Ioo s (2 * s))) := by
    have h1 : StronglyMeasurable fun u : ℝ => ∫ y, wt K u x y * φ y :=
      StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × Space d => wt K p.1 x p.2 * φ p.2)
        ((measurable_wt hK x).mul (hφ.comp measurable_snd)).stronglyMeasurable
    exact ((h1.measurable.sub measurable_const).div measurable_id).aestronglyMeasurable
  have hbd : ∀ᵐ u ∂volume.restrict (Ioo s (2 * s)), ‖((∫ y, wt K u x y * φ y) - I * φ x) / u‖ ≤ I * δ * u⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hs.trans hu.1
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hu0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (key u hu) (inv_nonneg.2 hu0.le)
  have hint := (hinv.const_mul (I * δ)).mono' hmeas hbd
  have hle := norm_integral_le_of_norm_le (hinv.const_mul (I * δ)) hbd
  rw [integral_const_mul, integral_inv_slab hs, Real.norm_eq_abs] at hle
  have e : ∫ u in Ioo s (2 * s), (∫ y, wt K u x y * φ y) / u =
      (∫ u in Ioo s (2 * s), ((∫ y, wt K u x y * φ y) - I * φ x) / u) + I * φ x * Real.log 2 := by
    rw [← integral_inv_slab hs, ← integral_const_mul, ← integral_add hint (hinv.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [div_eq_mul_inv]; ring
  have hlI : 0 < Real.log 2 * I := mul_pos hl hI
  rw [avgOp_eq, e, mul_add, show (Real.log 2 * I)⁻¹ * (I * φ x * Real.log 2) = φ x by field_simp, add_sub_cancel_right, abs_mul,
    abs_of_pos (inv_pos.2 hlI), inv_mul_le_iff₀ hlI]
  linarith

/-- **G8 (b).** -/
theorem partB (hd : 1 ≤ d) (hK : IsBandKernel K) {s Λ : ℝ} {φ : Space d → ℝ} (hs : 0 < s) (hφ : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) (x : Space d) :
    |RT2.avgOp K s φ x - φ x| ≤ 2 * s * Λ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : Space d)
  have hΛ : 0 ≤ Λ := by
    have h1 := (abs_nonneg _).trans (hφ z 0)
    rw [sub_zero] at h1
    exact nonneg_of_mul_nonneg_left h1 (norm_pos_iff.2 hz)
  have hc : Continuous φ := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun x y => by
    rw [Real.dist_eq, dist_eq_norm]; exact hφ x y).continuous
  refine abs_avgOp_sub_le hK hs hc.measurable fun y hy => (hφ y x).trans ?_
  rw [norm_sub_rev, mul_comm]
  exact mul_le_mul_of_nonneg_right hy hΛ

/-- An average of a function bounded by `C` is bounded by `C`. -/
theorem abs_avgOp_le (hK : IsBandKernel K) {s C : ℝ} (hs : 0 < s) {φ : Space d → ℝ} (hC : ∀ y, |φ y| ≤ C) (x : Space d) :
    |RT2.avgOp K s φ x| ≤ C := by
  have hI := integral_kernel_pos hK
  have hlI : 0 < Real.log 2 * ∫ y, K y := mul_pos (Real.log_pos one_lt_two) hI
  have hbd : ∀ᵐ u ∂volume.restrict (Ioo s (2 * s)), ‖(∫ y, wt K u x y * φ y) / u‖ ≤ (∫ y, K y) * C * u⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hs.trans hu.1
    rw [norm_div, Real.norm_of_nonneg hu0.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hu0.le)
    refine (norm_integral_le_of_norm_le ((integrable_wt hK hu0 x).mul_const C) (Eventually.of_forall fun y => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (wt_nonneg hK hu0 x y)]
      exact mul_le_mul_of_nonneg_left (hC y) (wt_nonneg hK hu0 x y)
    · rw [integral_mul_const, integral_wt K hu0]
  have hle := norm_integral_le_of_norm_le ((HigherDimLFPP.integrableOn_inv_Ioo hs (2 * s)).const_mul ((∫ y, K y) * C)) hbd
  rw [integral_const_mul, integral_inv_slab hs, Real.norm_eq_abs] at hle
  rw [avgOp_eq, abs_mul, abs_of_pos (inv_pos.2 hlI), inv_mul_le_iff₀ hlI]
  linarith

end ThickPoints.Ok
