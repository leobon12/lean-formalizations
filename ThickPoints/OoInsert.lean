import ThickPoints.OoFixed
import ConformalDimension.Rooting.Identity

/-!
# The insertion `b C(x, ·)` adds exactly `b` to the slope at `x`

* `exists_abs_smoothed_insF_le`: `|(insF b x ∗ ρ_ε)(x) - b log(1/ε)| ≤ C` for `0 < ε ≤ 1`.
* `HasSlope.add_insF`: if the slope of `g` at `x` is `c` then the slope of `g + insF b x` at `x` is `c + b`. No probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLQGMetric (sphPot continuous_sphPot)
open GMCTilings.Normalizer (insF insFun covKer)

namespace ThickPoints.Oo

variable {d : ℕ}

/-- `(f ∗ ρ_ε)(x) = ∫ ρ(z) f(x - εz) dz`, for every function `f`. -/
theorem integral_scaled_mul (ρ : SmoothDensity d) (ε : Scale) (x : Space d) (f : Space d → ℝ) :
    ∫ y, ρ.scaled ε x y * f y = ∫ z, ρ.toTest z * f (x - ε.1 • z) := by
  have hε := ε.2
  have h1 : ∫ y, ρ.scaled ε x y * f y = ∫ w, ρ.scaled ε x (x - w) * f (x - w) :=
    (integral_sub_left_eq_self (fun y => ρ.scaled ε x y * f y) volume x).symm
  have h2 := Measure.integral_comp_smul (volume : Measure (Space d)) (fun w => ρ.scaled ε x (x - w) * f (x - w)) ε.1
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by have : 0 < ε.1 := hε; positivity)] at h2
  have hp : (ε.1 ^ d) ≠ 0 := (pow_pos hε d).ne'
  have h3 : ∫ w, ρ.scaled ε x (x - w) * f (x - w) = ε.1 ^ d * ∫ z, ρ.scaled ε x (x - ε.1 • z) * f (x - ε.1 • z) := by
    rw [h2, smul_eq_mul, mul_inv_cancel_left₀ hp]
  rw [h1, h3, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change ε.1 ^ d * (((ε.1 ^ d)⁻¹ * ρ.toTest (ε.1⁻¹ • (x - (x - ε.1 • z)))) * f (x - ε.1 • z)) = ρ.toTest z * f (x - ε.1 • z)
  rw [sub_sub_cancel, inv_smul_smul₀ (ne_of_gt hε), mul_assoc, mul_inv_cancel_left₀ hp]

/-- **The insertion at its own centre**: `b log(1/ε) + O(1)`. -/
theorem exists_abs_smoothed_insF_le (hd : 2 ≤ d) (ρ : SmoothDensity d) (b : ℝ) (x : Space d) :
    ∃ C : ℝ, ∀ ε : Scale, ε.1 ≤ 1 → |smoothed ρ ε (insF b x) x - b * Real.log (1 / ε.1)| ≤ C := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  have hc := continuous_sphPot (d := d) hd
  obtain ⟨R, hR⟩ := ρ.toTest.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (max R 0)).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (ρ.toTest : Space d → ℝ) := ρ.toTest.continuous.integrable_of_hasCompactSupport ρ.toTest.hasCompactSupport
  -- `z ↦ -log|z| ρ(z)` is integrable
  have hlog : Integrable fun z : Space d => -Real.log ‖z‖ * ρ.toTest z := by
    have := GMCTilings.integrable_mul_log hd1 ρ.toTest 0
    simpa only [zero_sub, norm_neg] using this
  set A := ∫ z : Space d, -Real.log ‖z‖ * ρ.toTest z
  set κ := GMCTilings.kappaSphere d
  refine ⟨|b| * (|A| + |sphPot d x| + |κ| + M), fun ε hε1 => ?_⟩
  have hε : 0 < ε.1 := ε.2
  have hS : ∀ z, |ρ.toTest z * sphPot d (x - ε.1 • z)| ≤ M * ρ.toTest z := fun z => by
    rw [abs_mul, abs_of_nonneg (ρ.nonneg z), mul_comm]
    rcases eq_or_ne (ρ.toTest z) 0 with h0 | h0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right (hM _ ?_) (ρ.nonneg z)
    have hz : ‖z‖ ≤ R := by simpa using hR (subset_tsupport _ h0)
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε.1 * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
      _ ≤ max R 0 := by rw [one_mul]; exact hz.trans (le_max_left _ _)
  have hSi : Integrable fun z => ρ.toTest z * sphPot d (x - ε.1 • z) :=
    (ρ.toTest.continuous.mul (hc.comp (by fun_prop))).integrable_of_hasCompactSupport ρ.toTest.hasCompactSupport.mul_right
  have hSb : |∫ z, ρ.toTest z * sphPot d (x - ε.1 • z)| ≤ M := by
    refine (norm_integral_le_of_norm_le (f := fun z => ρ.toTest z * sphPot d (x - ε.1 • z)) (hi.const_mul M) (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hS z))).trans (le_of_eq ?_)
    rw [integral_const_mul, ρ.mass, mul_one]
  have e : smoothed ρ ε (insF b x) x = b * (Real.log (1 / ε.1) + A - sphPot d x + κ - ∫ z, ρ.toTest z * sphPot d (x - ε.1 • z)) := by
    have e0 : smoothed ρ ε (insF b x) x = ∫ y, ρ.scaled ε x y * insFun d b x y :=
      GMCTilings.distOfFun_apply (GMCTilings.Normalizer.locallyIntegrable_insFun hd b x) _
    rw [e0, integral_scaled_mul]
    have e1 : ∀ᵐ z : Space d, ρ.toTest z * insFun d b x (x - ε.1 • z) =
        b * (((Real.log (1 / ε.1) - sphPot d x + κ) * ρ.toTest z + -Real.log ‖z‖ * ρ.toTest z) - ρ.toTest z * sphPot d (x - ε.1 • z)) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Space d))] with z hz
      have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      unfold insFun covKer
      rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hε.le, Real.log_mul hε.ne' hz0, one_div, Real.log_inv]
      ring
    have i1 : Integrable fun z : Space d => (Real.log (1 / ε.1) - sphPot d x + κ) * ρ.toTest z := hi.const_mul _
    have i2 : Integrable fun z : Space d => (Real.log (1 / ε.1) - sphPot d x + κ) * ρ.toTest z + -Real.log ‖z‖ * ρ.toTest z := i1.add hlog
    rw [integral_congr_ae e1, integral_const_mul, integral_sub i2 hSi, integral_add i1 hlog, integral_const_mul, ρ.mass]
    ring
  rw [e, show b * (Real.log (1 / ε.1) + A - sphPot d x + κ - ∫ z, ρ.toTest z * sphPot d (x - ε.1 • z)) - b * Real.log (1 / ε.1) =
    b * (A - sphPot d x + κ - ∫ z, ρ.toTest z * sphPot d (x - ε.1 • z)) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
  have a1 := abs_sub (A - sphPot d x + κ) (∫ z, ρ.toTest z * sphPot d (x - ε.1 • z))
  have a2 := abs_add_le (A - sphPot d x) κ
  have a3 := abs_sub A (sphPot d x)
  linarith

theorem smoothed_add (ρ : SmoothDensity d) (ε : Scale) (g g' : Distribution d) (x : Space d) : smoothed ρ ε (g + g') x = smoothed ρ ε g x + smoothed ρ ε g' x := rfl

/-- **The insertion at `x` raises the slope at `x` by `b`.** -/
theorem HasSlope.add_insF (hd : 2 ≤ d) {ρ : SmoothDensity d} {g : Distribution d} {x : Space d} {c : ℝ} (h : HasSlope ρ g x c) (b : ℝ) : HasSlope ρ (g + insF b x) x (c + b) := by
  obtain ⟨C, hC⟩ := exists_abs_smoothed_insF_le hd ρ b x
  have h1 : Tendsto (fun ε : Scale => (smoothed ρ ε (insF b x) x - b * Real.log (1 / ε.1)) / Real.log (1 / ε.1)) smallScales (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ST.tendsto_log_scale.const_div_atTop C)
    filter_upwards [Pi.eventually_lt one_pos, ST.tendsto_log_scale.eventually_gt_atTop 0] with ε hε hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hC ε hε.le) hl.le
  have h2 := (Tendsto.add h h1).add_const b
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [ST.tendsto_log_scale.eventually_gt_atTop 0] with ε hl
  rw [smoothed_add]
  field_simp
  ring

end ThickPoints.Oo
