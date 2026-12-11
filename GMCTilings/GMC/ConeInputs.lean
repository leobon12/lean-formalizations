import GMCTilings.GMC.GoodSet
import GMCTilings.GMC.PalmTransfer
import GMCTilings.Interfaces.Inputs

/-!
# `GMCInput` and `MassBoundsInput` (blocks C and D)

On the whole space (`IsNormalizedLGF`), the ball bounds hold for `μ_{H,β}` with exponent `d - 5/8` (`IsNormalizedLGF.ae_isBallBound`). The log
insertion turns them into bounds for `μ_{H - α log|·|,β} = |x|^{-βα} μ_{H,β}` with exponent `d - 5/8 - βα ≥ d - 3/4`. The Palm transfer moves the
measurable invariant event `gmcGood` from `H - α log|·|` to the cone (T2C.7(b), `ae_mem_of_invariant`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `4γ²(2d-1) < 1` in the range (1.1), from `γ (√(2d) + √(2d-1)) < 1`. -/
theorem InRange.sq_mul_lt {γ : ℝ} (h : InRange d γ) : γ ^ 2 * (2 * (d : ℝ) - 1) < 1 / 4 := by
  have hd := h.three_le_real
  have hγ := h.pos
  set a := Real.sqrt (2 * (d : ℝ)) with ha
  set b := Real.sqrt (2 * (d : ℝ) - 1) with hb
  have e1 : a ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by linarith)
  have e2 : b ^ 2 = 2 * (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hlt : γ < a - b := h.lt
  have h1 : γ * (2 * b) < 1 := by
    have h2 : γ * (a + b) < (a - b) * (a + b) := mul_lt_mul_of_pos_right hlt (by nlinarith)
    have h3 : (a - b) * (a + b) = 1 := by nlinarith
    have h4 : γ * (2 * b) ≤ γ * (a + b) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    linarith
  have h5 : 0 ≤ γ * (2 * b) := by positivity
  have h6 : (γ * (2 * b)) ^ 2 < 1 := by nlinarith
  rw [← e2]
  nlinarith

theorem InRange.alpha_sq_mul_lt {γ : ℝ} (h : InRange d γ) : alpha d γ ^ 2 * (2 * (d : ℝ) - 1) < 1 / 4 := by
  have hd := h.three_le_real
  have h0 := h.alpha_pos
  have h1 := h.alpha_lt_gamma
  have h2 : alpha d γ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * (d : ℝ) - 1 by linarith)
  linarith [h.sq_mul_lt]

/-- `exp(β logIns a 0 x) = |x|^{-βa}` off the origin. -/
theorem exp_mul_logIns_eq_rz (β a : ℝ) {x : Rd d} (hx : x ≠ 0) : Real.exp (β * logIns a 0 x) = rz (β * a) x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [logIns, sub_zero, rz]
  rw [Real.rpow_def_of_pos hx']
  congr 1
  ring

/-- The whole-space statement behind `gmcGood`: for the LGF with a log insertion at `0`. -/
theorem ae_add_logIns_mem_gmcGood {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} (hd : 3 ≤ d)
    (hh : IsNormalizedLGF h P) {β a : ℝ} (hβ0 : 0 ≤ β * a) (hβa : β * a ≤ 1 / 8) (hβ : β ^ 2 * (2 * (d : ℝ) - 1) < 1 / 4) :
    ∀ᵐ ω ∂P, h ω + distOfFun (logIns a 0) ∈ gmcGood (d := d) β ((d : ℝ) - 3 / 4) (2 * d + 1) := by
  have hd2 : 2 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hC := IsNormalizedLGF.isCovField hd2 hh
  have hβ1 : β ^ 2 < 1 / 16 := by
    have h1 : (5 : ℝ) ≤ 2 * (d : ℝ) - 1 := by linarith
    nlinarith [sq_nonneg β]
  have h1 := IsNormalizedLGF.ae_isBallBound hd hh hβ
  have h2 := hC.ae_gmc_insW hd hβ0 (by linarith) (by linarith) (0 : Rd d)
  filter_upwards [h1, h2] with ω hω1 hω2
  obtain ⟨-, hlim, hat, -, hdens⟩ := hω2
  refine ⟨⟨_, hlim⟩, fun R => ?_⟩
  have := isLocallyFiniteMeasure_gmc β (h ω)
  have := isLocallyFiniteMeasure_gmc β (h ω + distOfFun (logIns a 0))
  have hdens' : gmc β (h ω + distOfFun (logIns a 0)) =
      (gmc β (h ω)).withDensity fun x => ENNReal.ofReal (rz (β * a) x) := by
    rw [hdens]
    refine withDensity_congr_ae ?_
    have hne : ∀ᵐ x ∂gmc β (h ω), x ≠ (0 : Rd d) := by
      rw [ae_iff]
      simpa using hat
    filter_upwards [hne] with x hx
    rw [exp_mul_logIns_eq_rz β a hx]
  have hb := isBallBound_withDensity hβ0 (by linarith) hat (Nat.cast_nonneg R) (hω1 R) hdens'
  exact hb.mono_exponent (by linarith)

/-- **T2C.7(b) for `gmcGood`.** On the cone, the GMC limits exist and satisfy the ball bounds. -/
theorem ae_mem_gmcGood_cone {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {β : ℝ} (hβ0 : 0 ≤ β * alpha d γ)
    (hβa : β * alpha d γ ≤ 1 / 8) (hβ : β ^ 2 * (2 * (d : ℝ) - 1) < 1 / 4) :
    ∀ᵐ ω ∂P, h ω ∈ gmcGood (d := d) β ((d : ℝ) - 3 / 4) (2 * d + 1) := by
  have hd := hγ.three_le
  have hdR := hγ.three_le_real
  have hn : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec d (by omega)).2.1
  refine ae_mem_of_invariant hd hγ.kappa_pos H (measurableSet_gmcGood β (by linarith) _) ?_ ?_
  · intro f hf t ht c
    refine gmcGood_invariant β _ _ hf (Real.exp_pos _) ?_ c
    rw [Real.exp_le_one_iff]
    linarith [ht.1]
  · exact ae_add_logIns_mem_gmcGood hd hn hβ0 hβa hβ

theorem ae_mem_gmcGood_gamma_alpha {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, h ω ∈ gmcGood (d := d) γ ((d : ℝ) - 3 / 4) (2 * d + 1) ∧
      h ω ∈ gmcGood (d := d) (alpha d γ) ((d : ℝ) - 3 / 4) (2 * d + 1) := by
  have h0 := hγ.pos
  have ha := hγ.alpha_pos
  have hl := hγ.alpha_lt_gamma
  have h2 := hγ.gamma_sq_lt_sixteenth
  have e1 : γ * alpha d γ ≤ γ ^ 2 := by nlinarith
  have e2 : alpha d γ * alpha d γ ≤ γ ^ 2 := by nlinarith
  filter_upwards [ae_mem_gmcGood_cone hγ H (β := γ) (by positivity) (by linarith) hγ.sq_mul_lt,
    ae_mem_gmcGood_cone hγ H (β := alpha d γ) (by positivity) (by linarith) hγ.alpha_sq_mul_lt] with ω h1 h2
  exact ⟨h1, h2⟩

/-- T1 Lemma 3.1: the two measures of a pair of good fields satisfy the bounds. -/
theorem isMassBounded_of_mem_gmcGood {β₁ β₂ : ℝ} {f : DistRd d} (hd : 1 ≤ d)
    (h1 : f ∈ gmcGood (d := d) β₁ ((d : ℝ) - 3 / 4) (2 * d + 1)) (h2 : f ∈ gmcGood (d := d) β₂ ((d : ℝ) - 3 / 4) (2 * d + 1)) :
    IsMassBounded (gmc β₁ f) (gmc β₂ f) := by
  have hl1 := isLocallyFiniteMeasure_gmc β₁ f
  have hl2 := isLocallyFiniteMeasure_gmc β₂ f
  have up : ∀ (β : ℝ), f ∈ gmcGood (d := d) β ((d : ℝ) - 3 / 4) (2 * d + 1) → ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      gmc β f (ball z r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 1 + 1 / 4)) := by
    intro β hβ R
    obtain ⟨C, c, hC, -, hb⟩ := hβ.2 R
    refine ⟨C, hC.le, fun z hz r hr hr1 => ?_⟩
    have e : (d : ℝ) - 1 + 1 / 4 = (d : ℝ) - 3 / 4 := by ring
    rw [e]
    exact (hb z hz r hr hr1).1
  refine ⟨hl1, hl2, fun R => ?_, fun u a hu => ⟨?_, ?_⟩, fun y r hr => ⟨?_, ?_⟩⟩
  · obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := h1.2 ⌈R⌉₊
    obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := h2.2 ⌈R⌉₊
    refine ⟨C₁ + C₂, min c₁ c₂, add_pos hC₁ hC₂, lt_min hc₁ hc₂, fun z hz r hr hr1 => ?_⟩
    have hz' : ‖z‖ ≤ (⌈R⌉₊ : ℝ) := (mem_closedBall_zero_iff.1 hz).trans (Nat.le_ceil R)
    obtain ⟨a₁, b₁⟩ := h₁ z hz' r hr hr1
    obtain ⟨a₂, b₂⟩ := h₂ z hz' r hr hr1
    have hp : 0 ≤ r ^ ((d : ℝ) - 3 / 4) := Real.rpow_nonneg hr.le _
    have hq : 0 ≤ r ^ (2 * d + 1) := pow_nonneg hr.le _
    refine ⟨?_, le_trans (ENNReal.ofReal_le_ofReal ?_) b₁, le_trans (ENNReal.ofReal_le_ofReal ?_) b₂⟩
    · rw [add_mul, ENNReal.ofReal_add (mul_nonneg hC₁.le hp) (mul_nonneg hC₂.le hp)]
      exact add_le_add a₁ a₂
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hq
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hq
  · exact measure_hyperplane_eq_zero hd (by norm_num) (up β₁ h1) hu a
  · exact measure_hyperplane_eq_zero hd (by norm_num) (up β₂ h2) hu a
  · exact measure_sphere_eq_zero hd (by norm_num) (up β₁ h1) y hr
  · exact measure_sphere_eq_zero hd (by norm_num) (up β₂ h2) y hr

/-- **`GMCInput`** (block C). -/
theorem gmcInput : GMCInput where
  measurable_gmc := fun _ β => measurable_gmc β
  ae_isGMCLimit := by
    intro d γ hγ Ω _ P _ h H
    filter_upwards [ae_mem_gmcGood_gamma_alpha hγ H] with ω hω
    exact ⟨gmc_isGMCLimit hω.1.1, gmc_isGMCLimit hω.2.1⟩
  coneMove := fun z _ hr b h hh => isGMCLimit_coneMove z hr b h hh

/-- **`MassBoundsInput`** (block D). -/
theorem massBoundsInput : MassBoundsInput := by
  intro d γ hγ Ω _ P _ h H
  have hd : 1 ≤ d := by have := hγ.three_le; omega
  filter_upwards [ae_mem_gmcGood_gamma_alpha hγ H] with ω hω
  exact isMassBounded_of_mem_gmcGood hd hω.1 hω.2

end GMCTilings
