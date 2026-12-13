import CriticalCase.MK.Killed.Sampled
import MinkowskiContent.Killed.PoissonSampled

/-!
# Lemma 11.1 at δ = 0 (packet KC-A; MK §11, l. 1503–1564)

Fix a scale step `ℓ > 0` and let `G_{0,ℓ}(y,z) = Σ_{n≥1} p⁺_{nℓ}(y,z)` (`MinkowskiContent.Killed.sampledGreenOne 0 ℓ y z`; at
`δ = 0` the factors `e^{−δ²nℓ/2}` are `1`, `sampledGreenOne_zero_eq`) and `R₀(y,z) = 2 min(y,z)` (`resolventR0`).

* node **`MK:lem11.1#first-bound`**: `summable_and_sampledGreenOne_le_crit`, `sampledGreenOne_le_integral_crit`
  (`G_{0,ℓ} ≤ (2√2/ℓ) ∫_0^∞ p⁺_t dt = (2√2/ℓ) R₀`), from `MK:lem11.1#interval-comparison`
  (`inv_two_sqrt_two_mul_killedDens_le`, `Sampled.lean`) and `MK:eq10.1#killed-time-integral`;
* node **`MK:lem11.1#mode-sum-closure`** ((11.1)): `abs_sampledGreenOne_sub_le_crit`, `exists_abs_sampledGreenOne_sub_le_crit`:
  `|G_{0,ℓ}(y,z) − ℓ⁻¹R₀(y,z)| ≤ C R₀(y,z) e^{−cz}` for `0 ≤ y ≤ z/2`, `z ≥ 2`, with `c = r_1/4` (`poissonRate 0 ℓ`,
  `r_1 = Re √(4πi/ℓ)`). Route (plan AM-3, `blueprint/MK-C.md` §C1 (b), SIMPLER S3): the limit `δ ↓ 0` of the proved δ > 0
  inequality `MinkowskiContent.Killed.abs_sampledGreenOne_sub_le`, with `tendsto_sampledGreenOne_zero` (dominated
  convergence for series), `tendsto_resolventR_zero_right` (`Potential.lean`), `tendsto_poissonConst_zero`,
  `tendsto_poissonRate_zero` (via `re_poissonRoot`) and `poissonRate_zero_pos`;
* node **`MK:lem11.1`**: `lemma11_1_crit` (one pair `C, c > 0` depending only on `ℓ` for both bounds).

Never used: `harmonicH γ 0`, `resolventR 0`, `greenConst 0`, `c5Const` (junk at δ = 0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.MK.Killed

open MinkowskiContent.Killed

/-! ### Lemma 11.1, first bound -/

/-- **`MK:lem11.1#first-bound`** (MK l. 1513–1515, proof l. 1524–1531, at δ = 0): for `ℓ > 0` and `y, z ≥ 0` the series
`G_{0,ℓ}(y,z) = Σ_{n≥1} p⁺_{nℓ}(y,z)` converges and `G_{0,ℓ}(y,z) ≤ (2√2/ℓ) R₀(y,z)`. -/
theorem summable_and_sampledGreenOne_le_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Summable (fun n : ℕ => killedDens ((n + 1) * ℓ) y z) ∧
      sampledGreenOne 0 ℓ y z ≤ 2 * √2 / ℓ * resolventR0 y z := by
  have h := summable_and_sampledGreen_le_crit hℓ le_rfl hy hz
  have e : (fun n : ℕ => killedDens ((n + 1) * ℓ) y z) = fun n : ℕ => killedDens (ℓ + n * ℓ) y z := by
    funext n
    rw [show ((n : ℝ) + 1) * ℓ = ℓ + n * ℓ by ring]
  rw [e, sampledGreenOne_eq]
  exact h

theorem sampledGreenOne_le_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sampledGreenOne 0 ℓ y z ≤ 2 * √2 / ℓ * resolventR0 y z :=
  (summable_and_sampledGreenOne_le_crit hℓ hy hz).2

/-- The first bound in the source's form `G_{0,ℓ}(y,z) ≤ (2√2/ℓ) ∫_0^∞ p⁺_t(y,z) dt` (MK l. 1527–1530), the time integral
being `R₀(y,z)` (`integral_killedDens_eq_crit`). -/
theorem sampledGreenOne_le_integral_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sampledGreenOne 0 ℓ y z ≤ 2 * √2 / ℓ * ∫ t in Ioi (0 : ℝ), killedDens t y z ∧
      ∫ t in Ioi (0 : ℝ), killedDens t y z = resolventR0 y z := by
  rw [integral_killedDens_eq_crit hy hz]
  exact ⟨sampledGreenOne_le_crit hℓ hy hz, rfl⟩

theorem sampledGreenOne_zero_nonneg (ℓ : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ sampledGreenOne 0 ℓ y z := by
  rw [sampledGreenOne_eq]
  exact sampledGreen_nonneg 0 ℓ ℓ hy hz

/-! ### The limits `δ → 0` of the ingredients of (11.1) -/

/-- `G_{δ,ℓ}(y,z) → G_{0,ℓ}(y,z)` as `δ → 0` (dominated convergence for series; dominant `p⁺_{nℓ}(y,z)`, summable by the
first bound). -/
theorem tendsto_sampledGreenOne_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Tendsto (fun δ : ℝ => sampledGreenOne δ ℓ y z) (𝓝 0) (𝓝 (sampledGreenOne 0 ℓ y z)) := by
  have hsum := (summable_and_sampledGreenOne_le_crit hℓ hy hz).1
  unfold sampledGreenOne
  refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => killedDens ((n + 1) * ℓ) y z) hsum
    (fun n => ?_) (Eventually.of_forall fun δ n => ?_)
  · exact (by fun_prop : Continuous fun δ : ℝ =>
      Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z).tendsto 0
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (killedDens_nonneg _ hy hz))]
    refine mul_le_of_le_one_left (killedDens_nonneg _ hy hz) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ δ ^ 2 * ((n + 1) * ℓ) / 2 := by positivity
    linarith

theorem continuous_poissonConst (ℓ : ℝ) : Continuous fun δ : ℝ => poissonConst δ ℓ := by
  unfold poissonConst
  fun_prop

theorem tendsto_poissonConst_zero (ℓ : ℝ) :
    Tendsto (fun δ : ℝ => poissonConst δ ℓ) (𝓝 0) (𝓝 (poissonConst 0 ℓ)) :=
  (continuous_poissonConst ℓ).tendsto 0

/-- `δ ↦ c_δ = (r_1(δ) − δ)/4` is continuous (`re_poissonRoot`: `r_1 = √((√(δ⁴ + (4π/ℓ)²) + δ²)/2)`). -/
theorem continuous_poissonRate (ℓ : ℝ) : Continuous fun δ : ℝ => poissonRate δ ℓ := by
  have e : (fun δ : ℝ => poissonRate δ ℓ) = fun δ : ℝ =>
      (√((√((δ ^ 2) ^ 2 + (4 * Real.pi * ((1 : ℤ) : ℝ) / ℓ) ^ 2) + δ ^ 2) / 2) - δ) / 4 := by
    funext δ
    rw [poissonRate, re_poissonRoot]
  rw [e]
  fun_prop

theorem tendsto_poissonRate_zero (ℓ : ℝ) :
    Tendsto (fun δ : ℝ => poissonRate δ ℓ) (𝓝 0) (𝓝 (poissonRate 0 ℓ)) :=
  (continuous_poissonRate ℓ).tendsto 0

/-- `c_0 = r_1/4 > 0`, `r_1 = Re √(4πi/ℓ) ≥ √(2π/ℓ)` (the subcritical `poissonRate_pos` needs `δ > 0`). -/
theorem poissonRate_zero_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < poissonRate 0 ℓ := by
  have h1 := sqrt_le_re_poissonRoot 0 hℓ 1
  have h2 : 0 < √(2 * Real.pi * |((1 : ℤ) : ℝ)| / ℓ) := Real.sqrt_pos.2 (by
    rw [Int.cast_one, abs_one, mul_one]
    positivity)
  rw [poissonRate]
  linarith

/-! ### (11.1) at δ = 0 -/

/-- **(11.1) at δ = 0**, explicit constants (node `MK:lem11.1#mode-sum-closure`; MK l. 1517–1519, l. 1564): for `ℓ > 0`,
`0 ≤ y ≤ z/2` and `z ≥ 2`, `|G_{0,ℓ}(y,z) − ℓ⁻¹ R₀(y,z)| ≤ C₂ R₀(y,z) e^{−cz}` with `c = poissonRate 0 ℓ = r_1/4` and
`C₂ = poissonConst 0 ℓ = ℓ⁻¹ Σ_{k≠0} e^{−√(2π|k|/ℓ)/2}`. Proof: `δ ↓ 0` in `abs_sampledGreenOne_sub_le`. -/
theorem abs_sampledGreenOne_sub_le_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z / 2) (hz : 2 ≤ z) :
    |sampledGreenOne 0 ℓ y z - ℓ⁻¹ * resolventR0 y z| ≤
      poissonConst 0 ℓ * resolventR0 y z * Real.exp (-(poissonRate 0 ℓ * z)) := by
  have hz0 : 0 ≤ z := by linarith
  have hF : Tendsto (fun δ : ℝ => |sampledGreenOne δ ℓ y z - ℓ⁻¹ * resolventR δ y z|) (𝓝[>] 0)
      (𝓝 |sampledGreenOne 0 ℓ y z - ℓ⁻¹ * resolventR0 y z|) :=
    (((tendsto_sampledGreenOne_zero hℓ hy hz0).mono_left nhdsWithin_le_nhds).sub
      ((tendsto_resolventR_zero_right y z).const_mul ℓ⁻¹)).abs
  have hG : Tendsto (fun δ : ℝ => poissonConst δ ℓ * resolventR δ y z * Real.exp (-(poissonRate δ ℓ * z))) (𝓝[>] 0)
      (𝓝 (poissonConst 0 ℓ * resolventR0 y z * Real.exp (-(poissonRate 0 ℓ * z)))) :=
    (((tendsto_poissonConst_zero ℓ).mono_left nhdsWithin_le_nhds).mul (tendsto_resolventR_zero_right y z)).mul
      ((Real.continuous_exp.tendsto _).comp
        ((((tendsto_poissonRate_zero ℓ).mono_left nhdsWithin_le_nhds).mul_const z).neg))
  exact le_of_tendsto_of_tendsto hF hG
    (eventually_nhdsWithin_of_forall fun δ hδ => abs_sampledGreenOne_sub_le hδ hℓ hy hyz hz)

/-- **`MK:lem11.1#mode-sum-closure`** ((11.1) at δ = 0, MK l. 1517–1519): for each `ℓ > 0` there are `C, c > 0`
(depending only on `ℓ`) with `|G_{0,ℓ}(y,z) − ℓ⁻¹ R₀(y,z)| ≤ C R₀(y,z) e^{−cz}` whenever `0 ≤ y ≤ z/2` and `z ≥ 2`; one may
take `c = r_1/4` (`poissonRate 0 ℓ`). -/
theorem exists_abs_sampledGreenOne_sub_le_crit {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ y z : ℝ, 0 ≤ y → y ≤ z / 2 → 2 ≤ z →
      |sampledGreenOne 0 ℓ y z - ℓ⁻¹ * resolventR0 y z| ≤ C * resolventR0 y z * Real.exp (-(c * z)) := by
  refine ⟨poissonConst 0 ℓ + 1, poissonRate 0 ℓ, by linarith [poissonConst_nonneg 0 hℓ], poissonRate_zero_pos hℓ,
    fun y z hy hyz hz => (abs_sampledGreenOne_sub_le_crit hℓ hy hyz hz).trans ?_⟩
  have hR : 0 ≤ resolventR0 y z := resolventR0_nonneg hy (by linarith)
  have hE : 0 ≤ resolventR0 y z * Real.exp (-(poissonRate 0 ℓ * z)) := mul_nonneg hR (Real.exp_pos _).le
  nlinarith

/-! ### Lemma 11.1 -/

/-- **Lemma 11.1 at δ = 0** (node `MK:lem11.1`; MK l. 1503–1519): for each scale step `ℓ > 0` there are constants
`C, c > 0` depending only on `ℓ` such that
* for all `y, z ≥ 0`, the series `G_{0,ℓ}(y,z) = Σ_{n≥1} p⁺_{nℓ}(y,z)` converges and `G_{0,ℓ}(y,z) ≤ C R₀(y,z)`;
* (11.1): if `0 ≤ y ≤ z/2` and `z ≥ 2`, then `|G_{0,ℓ}(y,z) − ℓ⁻¹ R₀(y,z)| ≤ C R₀(y,z) e^{−cz}`.

Here `R₀(y,z) = 2 min(y,z)` (`resolventR0`). -/
theorem lemma11_1_crit {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ y z : ℝ, 0 ≤ y → 0 ≤ z →
        Summable (fun n : ℕ => killedDens ((n + 1) * ℓ) y z) ∧ sampledGreenOne 0 ℓ y z ≤ C * resolventR0 y z) ∧
      (∀ y z : ℝ, 0 ≤ y → y ≤ z / 2 → 2 ≤ z →
        |sampledGreenOne 0 ℓ y z - ℓ⁻¹ * resolventR0 y z| ≤ C * resolventR0 y z * Real.exp (-(c * z))) := by
  have hA : 0 < 2 * √2 / ℓ := by positivity
  have hB := poissonConst_nonneg 0 hℓ
  refine ⟨2 * √2 / ℓ + poissonConst 0 ℓ + 1, poissonRate 0 ℓ, by linarith, poissonRate_zero_pos hℓ,
    fun y z hy hz => ?_, fun y z hy hyz hz => ?_⟩
  · obtain ⟨hs, hle⟩ := summable_and_sampledGreenOne_le_crit hℓ hy hz
    refine ⟨hs, hle.trans ?_⟩
    have hR := resolventR0_nonneg hy hz
    nlinarith
  · refine (abs_sampledGreenOne_sub_le_crit hℓ hy hyz hz).trans ?_
    have hR : 0 ≤ resolventR0 y z := resolventR0_nonneg hy (by linarith)
    have hE : 0 ≤ resolventR0 y z * Real.exp (-(poissonRate 0 ℓ * z)) := mul_nonneg hR (Real.exp_pos _).le
    nlinarith

end CriticalCase.MK.Killed
