import GMCTilings.GMC.Moments
import HigherDimLQGMetric.Sphere.Growth

/-!
# The Riesz energy of the unit sphere, `d ≥ 3`

`σ(B̄(w, s)) ≤ 2^d s^{d-1}` (the bound in `HigherDimLQGMetric.Sphere.Growth`, before its last weakening), and hence
`∫ (|θ - x| + t)⁻¹ σ(dθ) ≤ 1 + 2^{d+2}`, uniformly in `x` and `t > 0`. Thus `ℓ` is Lipschitz, in the form the `L²` theory uses: `|A(η^x)| ≤ c (s - t)` (`abs_sphA_mollDiff_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `σ(B̄(w, s)) ≤ 2^d s^{d-1}`. -/
theorem unitSphereProb_closedBall_le_pow (hd : 2 ≤ d) (w : Rd d) {s : ℝ} (hs : 0 < s) :
    (unitSphereProb d).real (closedBall w s) ≤ 2 ^ d * s ^ (d - 1) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  rcases le_or_gt 1 s with hs1 | hs1
  · have h3 : (1 : ℝ) ≤ s ^ (d - 1) := one_le_pow₀ hs1
    calc (unitSphereProb d).real (closedBall w s) ≤ 1 := measureReal_le_one
      _ ≤ 2 ^ d * s ^ (d - 1) := by nlinarith
  have : Nontrivial (Rd d) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  set T := sphere (0 : Rd d) 1 ∩ closedBall w s with hT
  set a := 1 - s with ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hV0 : 0 < volume (ball (0 : Rd d) 1) := measure_ball_pos _ _ one_pos
  have hVt : volume (ball (0 : Rd d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hXt : volume (Ioo (0 : ℝ) 1 • T) ≠ ⊤ :=
    ne_top_of_le_ne_top hVt (measure_mono (Ioo_smul_sphere_inter_subset_ball _))
  set V := (volume (ball (0 : Rd d) 1)).toReal with hV
  set X := (volume (Ioo (0 : ℝ) 1 • T)).toReal with hX
  have hVpos : 0 < V := ENNReal.toReal_pos hV0.ne' hVt
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have key : X ≤ a ^ d * X + (2 * s) ^ d * V := by
    have h1 := (measure_mono (Ioo_smul_sphere_inter_closedBall_subset hs1 w)).trans
      (measure_union_le (μ := (volume : Measure (Rd d))) _ _)
    rw [Measure.addHaar_smul_of_nonneg _ ha0, Measure.addHaar_closedBall _ _ (by positivity),
      finrank_rd] at h1
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h2
  have hapow : a ^ d ≤ a := pow_le_of_le_one ha0 ha1 (by omega)
  have hsX : s * X ≤ 2 ^ d * s ^ d * V := by
    have : s * X ≤ (1 - a ^ d) * X := mul_le_mul_of_nonneg_right (by linarith) hX0
    calc s * X ≤ (1 - a ^ d) * X := this
      _ ≤ (2 * s) ^ d * V := by linarith
      _ = 2 ^ d * s ^ d * V := by rw [mul_pow]
  have hsd : s ^ d = s * s ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ d by omega)]
  have hX' : X ≤ 2 ^ d * s ^ (d - 1) * V := by
    rw [hsd] at hsX
    have : s * X ≤ s * (2 ^ d * s ^ (d - 1) * V) := by linarith
    exact le_of_mul_le_mul_left this hs
  have hσ : (unitSphereProb d).real (closedBall w s) = V⁻¹ * X := by
    rw [measureReal_def, unitSphereProb_apply_eq (by omega) measurableSet_closedBall,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [hσ]
  calc V⁻¹ * X ≤ V⁻¹ * (2 ^ d * s ^ (d - 1) * V) :=
        mul_le_mul_of_nonneg_left hX' (inv_nonneg.2 hVpos.le)
    _ = 2 ^ d * s ^ (d - 1) := by field_simp

/-- The energy constant. -/
noncomputable def Gd (d : ℕ) : ℝ := 1 + 2 ^ (d + 2)

theorem Gd_pos (d : ℕ) : 0 < Gd d := by
  unfold Gd
  positivity

/-- `∫ (|θ - x| + t)⁻¹ σ(dθ) ≤ G_d`, for `d ≥ 3`. -/
theorem integral_inv_norm_sub_add_le (hd : 3 ≤ d) (x : Rd d) {t : ℝ} (ht : 0 < t) :
    ∫ θ, (‖θ - x‖ + t)⁻¹ ∂(unitSphereProb d) ≤ Gd d := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  let B : ℕ → Set (Rd d) := fun k => closedBall x ((1 / 2) ^ k)
  have hBm : ∀ k, MeasurableSet (B k) := fun k => measurableSet_closedBall
  -- the pointwise dyadic bound
  have hpt : ∀ θ : Rd d, ENNReal.ofReal ((‖θ - x‖ + t)⁻¹) ≤
      1 + ∑' k, ENNReal.ofReal (2 ^ (k + 1)) * (B k).indicator 1 θ := by
    intro θ
    set r := ‖θ - x‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    rcases lt_or_ge 1 r with h1 | h1
    · have : (r + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc ENNReal.ofReal ((r + t)⁻¹) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal this
        _ = 1 := ENNReal.ofReal_one
        _ ≤ _ := le_self_add
    · have hk : ∃ k : ℕ, r ≤ (1 / 2) ^ k ∧ (r + t)⁻¹ ≤ 2 ^ (k + 1) := by
        rcases eq_or_lt_of_le hr0 with h0 | h0
        · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t⁻¹ (by norm_num : (1 : ℝ) < 2)
          refine ⟨k, by rw [← h0]; positivity, ?_⟩
          rw [← h0, zero_add]
          refine hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
        · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one h0 h1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          refine ⟨k, hk2, ?_⟩
          have h3 : (2 : ℝ) ^ (k + 1) = ((1 / 2) ^ (k + 1))⁻¹ := by
            rw [one_div, inv_pow, inv_inv]
          rw [h3]
          exact inv_anti₀ (by positivity) (hk1.le.trans (by linarith))
      obtain ⟨k, hk1, hk2⟩ := hk
      have hmem : θ ∈ B k := by
        show θ ∈ closedBall x ((1 / 2) ^ k)
        rw [mem_closedBall, dist_eq_norm]
        exact hk1
      calc ENNReal.ofReal ((r + t)⁻¹) ≤ ENNReal.ofReal (2 ^ (k + 1)) := ENNReal.ofReal_le_ofReal hk2
        _ = ENNReal.ofReal (2 ^ (k + 1)) * (B k).indicator 1 θ := by
            rw [indicator_of_mem hmem]
            simp
        _ ≤ ∑' k, ENNReal.ofReal (2 ^ (k + 1)) * (B k).indicator 1 θ :=
            ENNReal.le_tsum (f := fun k => ENNReal.ofReal (2 ^ (k + 1)) * (B k).indicator 1 θ) k
        _ ≤ _ := le_add_self
  have hmS : ∀ k, Measurable fun θ : Rd d => ENNReal.ofReal (2 ^ (k + 1)) * (B k).indicator 1 θ := fun k =>
    (measurable_one.indicator (hBm k)).const_mul _
  have hterm : ∀ k : ℕ, ENNReal.ofReal (2 ^ (k + 1)) * unitSphereProb d (B k) ≤
      ENNReal.ofReal (2 ^ (d + 1) * (1 / 2) ^ k) := by
    intro k
    have h1 := unitSphereProb_closedBall_le_pow (d := d) (by omega) x (s := (1 / 2) ^ k) (by positivity)
    have h2 : unitSphereProb d (B k) = ENNReal.ofReal ((unitSphereProb d).real (B k)) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (((1 : ℝ) / 2) ^ k) ^ (d - 1) ≤ ((1 / 2) ^ k) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)
    calc 2 ^ (k + 1) * (unitSphereProb d).real (B k) ≤ 2 ^ (k + 1) * (2 ^ d * ((1 / 2) ^ k) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)
      _ = 2 ^ (d + 1) * (2 ^ k * ((1 / 2) ^ k * (1 / 2) ^ k)) := by ring
      _ = 2 ^ (d + 1) * (1 / 2) ^ k := by
          rw [← mul_assoc (2 ^ k), ← mul_pow]
          norm_num
  have hlint : ∫⁻ θ, ENNReal.ofReal ((‖θ - x‖ + t)⁻¹) ∂(unitSphereProb d) ≤ ENNReal.ofReal (Gd d) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun k => (hmS k).aemeasurable]
    have h4 : ∑' k, ∫⁻ θ, ENNReal.ofReal (2 ^ (k + 1)) * (B k).indicator 1 θ ∂(unitSphereProb d) ≤
        ENNReal.ofReal (2 ^ (d + 2)) := by
      have hs : Summable fun k : ℕ => (2 : ℝ) ^ (d + 1) * (1 / 2) ^ k :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have h5 : ENNReal.ofReal (2 ^ (d + 2)) = ∑' k : ℕ, ENNReal.ofReal (2 ^ (d + 1) * (1 / 2) ^ k) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        congr 1
        rw [pow_succ _ (d + 1)]
        norm_num
      rw [h5]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [lintegral_const_mul _ (measurable_one.indicator (hBm k)), lintegral_indicator_one (hBm k)]
      exact hterm k
    calc 1 + ∑' k, ∫⁻ θ, ENNReal.ofReal (2 ^ (k + 1)) * (B k).indicator 1 θ ∂(unitSphereProb d)
        ≤ 1 + ENNReal.ofReal (2 ^ (d + 2)) := add_le_add_right h4 _
      _ = ENNReal.ofReal (Gd d) := by
          unfold Gd
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have hnn : ∀ θ : Rd d, 0 ≤ (‖θ - x‖ + t)⁻¹ := fun θ => by positivity
  have hmf : AEStronglyMeasurable (fun θ : Rd d => (‖θ - x‖ + t)⁻¹) (unitSphereProb d) :=
    (by fun_prop : Measurable fun θ : Rd d => (‖θ - x‖ + t)⁻¹).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmf]
  exact ENNReal.toReal_le_of_le_ofReal (Gd_pos d).le hlint

theorem integrable_inv_norm_sub_add (x : Rd d) {t : ℝ} (ht : 0 < t) (hd : 1 ≤ d) :
    Integrable (fun θ : Rd d => (‖θ - x‖ + t)⁻¹) (unitSphereProb d) := by
  have := isProbabilityMeasure_unitSphereProb hd
  refine Integrable.of_bound (C := t⁻¹)
    (by fun_prop : Measurable fun θ : Rd d => (‖θ - x‖ + t)⁻¹).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ ht (by linarith [norm_nonneg (θ - x)])

/-- `|ℓ_s(x) - ℓ_t(x)| ≤ c (s - t)`. -/
theorem abs_sphA_mollDiff_le (hd : 3 ≤ d) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (hst : s ≤ 2 * t) (x : Rd d) :
    |sphA (mollDiff s t x)| ≤ cPotDiff d * Gd d * (s - t) := by
  have hd1 : 1 ≤ d := by omega
  have hst0 : 0 ≤ s - t := by linarith
  unfold sphA
  rw [← Real.norm_eq_abs]
  have hbd : ∀ θ, ‖markovLogPot (mollDiff s t x) θ‖ ≤ (cPotDiff d * (s - t)) * (‖θ - x‖ + t)⁻¹ := by
    intro θ
    rw [Real.norm_eq_abs]
    refine (abs_pot_mollDiff_le hd1 ht hts hst x θ).trans (le_of_eq ?_)
    rw [div_eq_mul_inv]
  have hi := (integrable_inv_norm_sub_add x ht hd1).const_mul (cPotDiff d * (s - t))
  have h1 := norm_integral_le_of_norm_le hi (ae_of_all _ hbd)
  rw [integral_const_mul] at h1
  refine h1.trans ?_
  have h2 := integral_inv_norm_sub_add_le hd x ht
  have hc := cPotDiff_nonneg d
  calc cPotDiff d * (s - t) * ∫ θ, (‖θ - x‖ + t)⁻¹ ∂(unitSphereProb d) ≤ cPotDiff d * (s - t) * Gd d :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end GMCTilings
