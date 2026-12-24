import ThickPoints.StatementCheckKernel

/-!
# Step F9b, part 1: one scale

`μ` is a probability measure on `ℝ^j` (the density `ρ_r(z - ·)`), `ι : ℝ^j → ℝ^d` a measurable map. For one scale `u > 0`, as lower integrals over `y ∈ ℝ^d`:

* `slice_diff_le`: `∫ (∫ K((ι x - y)/u) dμ(x) - K((a - y)/u))² dy ≤ u^d D` if `‖K(· + (ι x - a)/u) - K‖² ≤ D` for `μ`-almost all `x`;
* `slice_small_le`: `∫ (∫ K((ι x - y)/u) dμ(x))² dy ≤ u^d D` if `μ {x : |ι x - y| ≤ u} ≤ D` for all `y`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal

namespace ThickPoints.Nf

variable {d j : ℕ} {K : Space d → ℝ}

theorem lintegral_scale (f : Space d → ℝ≥0∞) {u : ℝ} (hu : 0 < u) (p : Space d) : ∫⁻ y, f (u⁻¹ • (p - y)) = ENNReal.ofReal (u ^ d) * ∫⁻ y, f y := by
  rw [lintegral_sub_left_eq_self (fun y => f (u⁻¹ • y)) p]
  have h := MeasurableEmbedding.lintegral_map (μ := (volume : Measure (Space d))) (measurableEmbedding_const_smul₀ (inv_ne_zero hu.ne')) f
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hu.ne')] at h
  rw [← h, lintegral_smul_measure, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), inv_pow, inv_inv, smul_eq_mul]

theorem enorm_sq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

/-- `‖K(· + v) - K‖₂²` -/
def shiftSq (K : Space d → ℝ) (v : Space d) : ℝ≥0∞ := ∫⁻ y, ‖K (y + v) - K y‖ₑ ^ 2

theorem shiftSq_eq (hK : IsBandKernel K) (v : Space d) : shiftSq K v = ENNReal.ofReal (∫ y, (K (y + v) - K y) ^ 2) := by
  have h : MemLp (fun y => K (y + v) - K y) 2 volume := ((ST.memLp_kernel hK).comp_measurePreserving (measurePreserving_add_right volume v)).sub (ST.memLp_kernel hK)
  rw [ofReal_integral_eq_lintegral_ofReal h.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun y => enorm_sq _

theorem lintegral_kernel_sq (hK : IsBandKernel K) : ∫⁻ y, ‖K y‖ₑ ^ 2 = 1 := by
  rw [← ENNReal.ofReal_one, ← hK.norm_sq, ofReal_integral_eq_lintegral_ofReal (ST.memLp_kernel hK).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun y => enorm_sq _

theorem lintegral_shift (K : Space d → ℝ) {u : ℝ} (hu : 0 < u) (p a : Space d) :
    ∫⁻ y, ‖K (u⁻¹ • (p - y)) - K (u⁻¹ • (a - y))‖ₑ ^ 2 = ENNReal.ofReal (u ^ d) * shiftSq K (u⁻¹ • (p - a)) := by
  rw [shiftSq, ← lintegral_scale (fun y => ‖K (y + u⁻¹ • (p - a)) - K y‖ₑ ^ 2) hu a]
  refine lintegral_congr fun y => ?_
  rw [← smul_add, show a - y + (p - a) = p - y by abel]

/-! ### Cauchy–Schwarz -/

theorem sq_lintegral_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) {S : Set X} (hS : MeasurableSet S) (h0 : ∀ x ∉ S, f x = 0) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * μ S := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (by constructor <;> norm_num) hf.aemeasurable (measurable_one.indicator hS : Measurable (S.indicator (1 : X → ℝ≥0∞))).aemeasurable
  have e1 : ∫⁻ x, (f * S.indicator (1 : X → ℝ≥0∞)) x ∂μ = ∫⁻ x, f x ∂μ := lintegral_congr fun x => by
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, h0 x hx]
  have e2 : ∫⁻ x, (S.indicator (1 : X → ℝ≥0∞) x) ^ (2 : ℝ) ∂μ = μ S := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx]
  rw [e1, e2] at h
  simp only [ENNReal.rpow_two] at h
  calc _ ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ S ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

/-! ### The two bounds -/

section Slice
variable (μ : Measure (Space j)) [IsProbabilityMeasure μ] {ι : Space j → Space d}

theorem measurable_slice (hK : IsBandKernel K) (hι : Measurable ι) (u : ℝ) : Measurable fun p : Space d × Space j => K (u⁻¹ • (ι p.2 - p.1)) :=
  hK.measurable.comp (((hι.comp measurable_snd).sub measurable_fst).const_smul u⁻¹)

theorem lintegral_slice_sq (hK : IsBandKernel K) (hι : Measurable ι) {u : ℝ} (hu : 0 < u) : ∫⁻ y, ∫⁻ x, ‖K (u⁻¹ • (ι x - y))‖ₑ ^ 2 ∂μ = ENNReal.ofReal (u ^ d) := by
  rw [lintegral_lintegral_swap (((measurable_slice hK hι u).enorm.pow_const 2).aemeasurable)]
  simp only [lintegral_scale (fun y => ‖K y‖ₑ ^ 2) hu, lintegral_kernel_sq hK, mul_one, lintegral_const, measure_univ]

/-- For almost every `y` the kernel is integrable on the plane, so that no default value of the integral occurs. -/
theorem ae_integrable_slice (hK : IsBandKernel K) (hι : Measurable ι) {u : ℝ} (hu : 0 < u) : ∀ᵐ y : Space d, Integrable (fun x => K (u⁻¹ • (ι x - y))) μ := by
  have hm : Measurable fun y => ∫⁻ x, ‖K (u⁻¹ • (ι x - y))‖ₑ ^ 2 ∂μ := ((measurable_slice hK hι u).enorm.pow_const 2).lintegral_prod_right'
  have h := ae_lt_top hm (by rw [lintegral_slice_sq μ hK hι hu]; exact ENNReal.ofReal_ne_top)
  filter_upwards [h] with y hy
  have hmy : Measurable fun x => K (u⁻¹ • (ι x - y)) := (measurable_slice hK hι u).comp measurable_prodMk_left
  refine ((memLp_two_iff_integrable_sq hmy.aestronglyMeasurable).2 ⟨(hmy.pow_const 2).aestronglyMeasurable, ?_⟩).integrable one_le_two
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hy
  rw [enorm_pow]

theorem slice_diff_le (hK : IsBandKernel K) (hι : Measurable ι) {u : ℝ} (hu : 0 < u) (a : Space d) {D : ℝ≥0∞} (hD : ∀ᵐ x ∂μ, shiftSq K (u⁻¹ • (ι x - a)) ≤ D) :
    ∫⁻ y, ‖∫ x, (K (u⁻¹ • (ι x - y)) - K (u⁻¹ • (a - y))) ∂μ‖ₑ ^ 2 ≤ ENNReal.ofReal (u ^ d) * D := by
  have hm : Measurable fun p : Space d × Space j => ‖K (u⁻¹ • (ι p.2 - p.1)) - K (u⁻¹ • (a - p.1))‖ₑ :=
    ((measurable_slice hK hι u).sub (hK.measurable.comp ((measurable_const.sub measurable_fst).const_smul u⁻¹))).enorm
  calc _ ≤ ∫⁻ y, ∫⁻ x, ‖K (u⁻¹ • (ι x - y)) - K (u⁻¹ • (a - y))‖ₑ ^ 2 ∂μ := lintegral_mono fun y => by
        refine (pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm _) 2).trans ?_
        refine (sq_lintegral_le μ (hm.comp measurable_prodMk_left) MeasurableSet.univ fun x hx => (hx (mem_univ x)).elim).trans ?_
        rw [measure_univ, mul_one]; exact le_rfl
    _ = ∫⁻ x, ENNReal.ofReal (u ^ d) * shiftSq K (u⁻¹ • (ι x - a)) ∂μ := by
        rw [lintegral_lintegral_swap (hm.pow_const 2).aemeasurable]
        exact lintegral_congr fun x => lintegral_shift K hu _ _
    _ ≤ ∫⁻ _, ENNReal.ofReal (u ^ d) * D ∂μ := lintegral_mono_ae (hD.mono fun x hx => by gcongr)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem slice_small_le (hK : IsBandKernel K) (hι : Measurable ι) {u : ℝ} (hu : 0 < u) {D : ℝ≥0∞} (hD : ∀ y, μ {x | ‖ι x - y‖ ≤ u} ≤ D) :
    ∫⁻ y, ‖∫ x, K (u⁻¹ • (ι x - y)) ∂μ‖ₑ ^ 2 ≤ ENNReal.ofReal (u ^ d) * D := by
  have hm := (measurable_slice hK hι u).enorm
  calc _ ≤ ∫⁻ y, (∫⁻ x, ‖K (u⁻¹ • (ι x - y))‖ₑ ^ 2 ∂μ) * D := lintegral_mono fun y => by
        refine (pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm _) 2).trans ?_
        refine (sq_lintegral_le μ (hm.comp measurable_prodMk_left) (S := {x | ‖ι x - y‖ ≤ u}) (measurableSet_le (hι.sub_const y).norm measurable_const) fun x hx => ?_).trans ?_
        · have h1 : u < ‖ι x - y‖ := not_le.1 hx
          change ‖K (u⁻¹ • (ι x - y))‖ₑ = 0
          rw [hK.support, enorm_zero]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hu.le, inv_mul_eq_div, lt_div_iff₀ hu, one_mul]; exact h1
        · exact mul_le_mul_right (hD y) _
    _ = _ := by
        rw [lintegral_mul_const _ (hm.pow_const 2).lintegral_prod_right', lintegral_slice_sq μ hK hι hu]

end Slice

end ThickPoints.Nf
