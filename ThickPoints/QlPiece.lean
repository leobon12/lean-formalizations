import ThickPoints.QlVec
import ThickPoints.SkelRT8

/-! # M14, part 3: the vectors `ψ_v` and their inner products with the flat vectors -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Module
open PositiveQMetric
open ThickPoints.Qg
open ThickPoints.RT8 (hor)
open scoped RealInnerProductSpace SchwartzMap

namespace ThickPoints.Ql

variable {m : ℕ} {S : ℝ} {β : ℝ → ℝ} {χ : 𝓢(Space m, ℝ)}

theorem hor_pt (y : Space m) (t : ℝ) : hor m (pt y t) = y := by
  ext i; exact pt_castSucc y t i

theorem hor_apply (z : Space (m + 1)) (i : Fin m) : hor m z i = z i.castSucc := rfl

theorem pt_hor (z : Space (m + 1)) : pt (hor m z) (z (Fin.last m)) = z := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [pt_last]
  · rw [pt_castSucc]; rfl

theorem norm_pt_le (y : Space m) (t : ℝ) : ‖pt y t‖ ≤ ‖y‖ + |t| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_incl, norm_smul]; simp [eT]

/-- `1_(1/S,1)(s) s^(m/2) β(s) 1_(|t| ≤ 1) χ(y)`. -/
def piece (S : ℝ) (β : ℝ → ℝ) (χ : Space m → ℝ) (p : ℝ × Space (m + 1)) : ℝ :=
  (Ioo S⁻¹ 1).indicator (fun s => s ^ ((m : ℝ) / 2) * β s) p.1 * ({z : Space (m + 1) | |z (Fin.last m)| ≤ 1}.indicator (fun z => χ (hor m z)) p.2)

theorem measurableSet_strip : MeasurableSet {z : Space (m + 1) | |z (Fin.last m)| ≤ 1} :=
  measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

theorem measurable_piece (hβ : Continuous β) : Measurable (piece S β χ) := by
  refine Measurable.mul ?_ ?_
  · exact (((measurable_id.pow_const _).mul hβ.measurable).indicator measurableSet_Ioo).comp measurable_fst
  · exact ((χ.continuous.comp (hor m).continuous).measurable.indicator measurableSet_strip).comp measurable_snd

theorem exists_dec (hS : 1 < S) (hβ : Continuous β) (χ : 𝓢(Space m, ℝ)) (N : ℕ) : ∃ D, Dec N S⁻¹ D (piece S β χ) := by
  have hr : 0 < S⁻¹ := inv_pos.2 (one_pos.trans hS)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := S⁻¹) (b := (1 : ℝ))).exists_bound_of_continuousOn hβ.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 ⟨(inv_lt_one_of_one_lt₀ hS).le, le_rfl⟩)
  obtain ⟨M, hM⟩ : ∃ M, ∀ y : Space m, (1 + ‖y‖) ^ (N * 2) * |χ y| ≤ M := by
    have h := fun y => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N * 2, 0)) (k := N * 2) (n := 0) le_rfl le_rfl χ y
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact ⟨_, h⟩
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  refine ⟨B * (2 ^ (N * 2) * M), measurable_piece hβ, by positivity, fun p => ?_⟩
  rw [piece, abs_mul]
  by_cases h1 : p.1 ∈ Ioo S⁻¹ 1
  · rw [indicator_of_mem h1, indicator_of_mem h1, mul_assoc]
    have h0 : 0 < p.1 := hr.trans h1.1
    have h2 : |p.1 ^ ((m : ℝ) / 2) * β p.1| ≤ B := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one h0.le h1.2.le (by positivity))).trans (hB _ ⟨h1.1.le, h1.2.le⟩)
    refine mul_le_mul h2 ?_ (abs_nonneg _) hB0
    by_cases h3 : |p.2 (Fin.last m)| ≤ 1
    · rw [indicator_of_mem (show p.2 ∈ {z : Space (m + 1) | |z (Fin.last m)| ≤ 1} from h3)]
      have h4 : 1 + ‖p.2‖ ≤ 2 * (1 + ‖hor m p.2‖) := by
        have := norm_pt_le (hor m p.2) (p.2 (Fin.last m))
        rw [pt_hor] at this
        linarith [norm_nonneg (hor m p.2)]
      rw [Q, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc |χ (hor m p.2)| * (1 + ‖p.2‖) ^ (N * 2) ≤ |χ (hor m p.2)| * (2 * (1 + ‖hor m p.2‖)) ^ (N * 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 _) (abs_nonneg _)
        _ = 2 ^ (N * 2) * ((1 + ‖hor m p.2‖) ^ (N * 2) * |χ (hor m p.2)|) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hM _) (by positivity)
    · rw [indicator_of_notMem (show p.2 ∉ {z : Space (m + 1) | |z (Fin.last m)| ≤ 1} from h3), abs_zero]
      positivity
  · rw [indicator_of_notMem h1, indicator_of_notMem h1]; simp

theorem weight_one {s : ℝ} (hs : 0 < s) : s ^ ((m : ℝ) / 2) * wK (m + 1) s * s = 1 := by
  have h : s ^ ((m : ℝ) / 2) * wK (m + 1) s = s ^ (-1 : ℝ) := by
    rw [wK, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  rw [h, Real.rpow_neg_one, inv_mul_cancel₀ hs.ne']

theorem inner_slice {s : ℝ} (hs : s ∈ Ioc 0 1) (u v : Space m) :
    ∫ z, {z : Space (m + 1) | |z (Fin.last m)| ≤ 1}.indicator (fun z => χ (hor m z)) (z - pt v 0) * kern (m + 1) (s⁻¹ • (pt u 0 - z)) = s * ∫ y, χ (u - v - y) * flat m (s⁻¹ • y) := by
  have e1 : ∀ z, {z : Space (m + 1) | |z (Fin.last m)| ≤ 1}.indicator (fun z => χ (hor m z)) (z - pt v 0) * kern (m + 1) (s⁻¹ • (pt u 0 - z)) = χ (hor m z - v) * kern (m + 1) (s⁻¹ • (pt u 0 - z)) := fun z => by
    by_cases h : |z (Fin.last m)| ≤ 1
    · rw [indicator_of_mem (by simpa [pt_last] using h), map_sub, hor_pt]
    · rw [kern_eq_zero (x := s⁻¹ • (pt u 0 - z)), mul_zero, mul_zero]
      rw [not_le] at h
      have h1 : |z (Fin.last m)| ≤ ‖pt u 0 - z‖ := by
        have := PiLp.norm_apply_le (pt u 0 - z) (Fin.last m)
        simpa [pt_last] using this
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.1.le)]
      exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hs.1).2 hs.2) (h.le.trans h1)
  simp only [e1]
  have hc : Continuous fun z : Space (m + 1) => χ (hor m z - v) * kern (m + 1) (s⁻¹ • (pt u 0 - z)) :=
    (χ.continuous.comp ((hor m).continuous.sub continuous_const)).mul (contDiff_kern.continuous.comp (by fun_prop))
  have hi : Integrable fun z : Space (m + 1) => χ (hor m z - v) * kern (m + 1) (s⁻¹ • (pt u 0 - z)) := by
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (pt u 0) 1) fun z hz => ?_)
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hz
    rw [kern_eq_zero, mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.1.le)]
    exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hs.1).2 hs.2) hz.le
  have e2 : ∀ (y : Space m) (t : ℝ), pt u 0 - pt y t = pt (u - y) (-t) := fun y t => by
    simp only [pt, map_sub, neg_smul, zero_smul]; abel
  rw [integral_split hi]
  simp only [hor_pt, e2, integral_const_mul, integral_kern_scale hs.1]
  rw [← integral_sub_left_eq_self (fun y => χ (y - v) * (s * flat m (s⁻¹ • (u - y)))) volume u, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel, sub_right_comm u v y]
  ring

/-- The inner product of the vector of a piece with the flat vector. -/
theorem inner_piece (hS : 1 < S) (hβ : Continuous β) (u v : Space m) :
    ⟪vec (shift (piece S β χ) (pt v 0)), kVec S (pt u 0)⟫ = ∫ s in Ioo S⁻¹ 1, β s * ∫ y, χ (u - v - y) * flat m (s⁻¹ • y) := by
  have hr : 0 < S⁻¹ := inv_pos.2 (one_pos.trans hS)
  obtain ⟨D, hD⟩ := exists_dec hS hβ χ (m + 2)
  have m1 := memLp_shift (hD.memLp (by omega)) (pt v 0)
  have m2 := memLp_slab (adm_k (d := m + 1) hS) (pt u 0)
  have hi : Integrable (fun p => shift (piece S β χ) (pt v 0) p * slab S (wK (m + 1)) id (kern (m + 1)) (pt u 0) p) (volume.prod volume) := m1.integrable_mul m2
  rw [inner_eq_integral (coeFn_vec m1) (coeFn_kVec hS _), show (volume : Measure (ℝ × Space (m + 1))) = volume.prod volume from rfl, integral_prod _ hi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Ioo S⁻¹ 1
  · have h0 : 0 < s := hr.trans hs.1
    simp only [shift, piece, slab, indicator_of_mem hs, id]
    have h := inner_slice (χ := χ) ⟨h0, hs.2.le⟩ u v
    calc _ = ∫ z, (s ^ ((m : ℝ) / 2) * β s * wK (m + 1) s) * ({z : Space (m + 1) | |z (Fin.last m)| ≤ 1}.indicator (fun z => χ (hor m z)) (z - pt v 0) * kern (m + 1) (s⁻¹ • (pt u 0 - z))) :=
          integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      _ = (s ^ ((m : ℝ) / 2) * wK (m + 1) s * s) * (β s * ∫ y, χ (u - v - y) * flat m (s⁻¹ • y)) := by rw [integral_const_mul, h]; ring
      _ = _ := by rw [weight_one h0, one_mul]
  · simp only [shift, piece, slab, indicator_of_notMem hs, zero_mul, integral_zero]

end ThickPoints.Ql
