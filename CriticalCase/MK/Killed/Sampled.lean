import CriticalCase.MK.Killed.Potential
import MinkowskiContent.Killed.Sampled
import MinkowskiContent.Killed.Green

/-!
# The sampled killed Green bound at δ = 0 (packet KC-A; MK §6.1, l. 660–683, and Lemma 11.1 (a), l. 1513–1531)

At `μ = γδ = 0` the killed kernels carry no Cameron–Martin factor and the Green density is `G_0 = 2 min(u,v)/γ²` (variance rate
`γ²`), resp. `R₀ = 2 min(y,z)` (variance rate one). The subcritical `MinkowskiContent.Killed.sampledGreen_le` needs `δ > 0`
(its right side is `R_δ`, which is junk at `δ = 0`); here its window argument is rerun with `∫_0^∞ p⁺_s ds = R₀`
(`lintegral_killedDens_eq_crit`, node `MK:eq10.1#killed-time-integral`).

Rate one (the form consumed by GS, OCC-A, CO0 and by Lemma 11.1):
* `inv_two_sqrt_two_mul_killedDens_le` — node **`MK:lem11.1#interval-comparison`**: `p⁺_s ≥ (2√2)⁻¹ p⁺_t` for `t ≥ ℓ`,
  `t ≤ s ≤ t + ℓ`;
* `tsum_ite_ofReal_killedDens_le_crit` (every grid `t_n = t₀ + nℓ`, `t₀ ≥ 0`), `summable_and_sampledGreen_le_crit`,
  **`sampledGreen_le_crit`** (`Σ_{n≥0} p⁺_{θ+nℓ}(y,z) ≤ (2√2/ℓ) R₀(y,z)` for `θ ≥ ℓ`; `sampledGreen` at `δ := 0`), and the
  `ℝ≥0∞` form `tsum_ofReal_killedDens_le_crit` (`Σ_{n≥1} p⁺_{nh}(y,z) ≤ (2√2/h) R₀(y,z)`).

Variance rate `σ²` (`σ = γ`; the contract of node `MK:s6.1-sampled-green-bound` and its two steps):
* `killedDensVar_zero_eq` (the explicit reflection density `p_t(u,v)`; that it is the killed transition density is
  `setLIntegral_survVar_zero_eq`, an instance of REUSE `MinkowskiContent.Killed.setLIntegral_survVar_eq`),
  `killedDensVar_zero_eq_killedDens` (scaling);
* node **`MK:s6.1-sampled-green-bound#green-density`**: `greenVar_zero_eq` (`G_0(u,v) = ∫_0^∞ p_t(u,v) dt = 2 min(u,v)/σ²`),
  with `lintegral_killedDensVar_zero_eq`, `integrableOn_killedDensVar_zero`;
* node **`MK:s6.1-sampled-green-bound#interval-comparison`**: `killedDensVar_zero_le_two_sqrt_two_mul`
  (`p_{t_n} ≤ 2√2 p_t` for `n ≥ 1`, `t ∈ [t_n, t_{n+1}]`, `t_n = nh`);
* node **`MK:s6.1-sampled-green-bound`**: `tsum_killedDensVar_zero_le` (`Σ_{n≥1} p_{nh}(u,v) ≤ C_h min(u,v)`, `C_h = 4√2/(hσ²)`)
  and the four-part claim `sampledGreenBound_crit`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.MK.Killed

open MinkowskiContent.Killed

/-! ### `sampledGreen` at δ = 0 -/

theorem sampledGreen_zero_eq (ℓ θ y z : ℝ) : sampledGreen 0 ℓ θ y z = ∑' n : ℕ, killedDens (θ + n * ℓ) y z := by
  simp [sampledGreen]

theorem sampledGreenOne_zero_eq (ℓ y z : ℝ) :
    sampledGreenOne 0 ℓ y z = ∑' n : ℕ, killedDens ((n + 1) * ℓ) y z := by
  simp [sampledGreenOne]

/-! ### The interval comparison (rate one) -/

/-- **`MK:lem11.1#interval-comparison`** (MK l. 1524–1527, "the reflection formula and concavity of `1 − e^{−v}`"): for
`ℓ > 0`, `y, z ≥ 0`, `t ≥ ℓ` and `t ≤ s ≤ t + ℓ`, `p⁺_s(y,z) ≥ (2√2)⁻¹ p⁺_t(y,z)`. -/
theorem inv_two_sqrt_two_mul_killedDens_le {ℓ t s : ℝ} (hℓ : 0 < ℓ) (ht : ℓ ≤ t) (hts : t ≤ s) (hs : s ≤ t + ℓ)
    {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (2 * √2)⁻¹ * killedDens t y z ≤ killedDens s y z := by
  have h := killedDens_le_two_sqrt_two_mul (lt_of_lt_of_le hℓ ht) hts (by linarith) hy hz
  have hc : 0 < 2 * √2 := by positivity
  rw [inv_mul_le_iff₀ hc]
  exact h

/-- One window at δ = 0: `p⁺_t ≤ (2√2/ℓ) ∫_t^{t+ℓ} p⁺_s ds` for `t ≥ ℓ` (`ℝ≥0∞`). -/
theorem ofReal_killedDens_le_crit {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : ℓ ≤ t) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (killedDens t y z) ≤
      ENNReal.ofReal (2 * √2 / ℓ) * ∫⁻ s in Ico t (t + ℓ), ENNReal.ofReal (killedDens s y z) :=
  ofReal_le_div_mul_setLIntegral_Ico hℓ (by positivity) fun s hs =>
    killedDens_le_two_sqrt_two_mul (lt_of_lt_of_le hℓ ht) hs.1 (by linarith [hs.2]) hy hz

/-! ### The sampled Green bound (rate one; MK-C §C1 (a)) -/

/-- **Sampled Green bound, grid form** (δ = 0): for every grid `t_n = t₀ + nℓ` (`t₀ ≥ 0`, `ℓ > 0`) and `y, z ≥ 0`,
`Σ_{t_n ≥ ℓ} p⁺_{t_n}(y,z) ≤ (2√2/ℓ) R₀(y,z)` in `ℝ≥0∞`. -/
theorem tsum_ite_ofReal_killedDens_le_crit {ℓ t₀ : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) {y z : ℝ} (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    ∑' n : ℕ, (if ℓ ≤ t₀ + n * ℓ then ENNReal.ofReal (killedDens (t₀ + n * ℓ) y z) else 0) ≤
      ENNReal.ofReal (2 * √2 / ℓ * resolventR0 y z) := by
  refine (tsum_ite_le_mul_setLIntegral ht₀ hℓ fun n hn => ofReal_killedDens_le_crit hℓ hn hy hz).trans ?_
  rw [lintegral_killedDens_eq_crit hy hz, ← ENNReal.ofReal_mul (by positivity)]

/-- **Sampled Green bound** (δ = 0; MK-C §C1 (a), MK l. 676–683 and l. 1527–1531): for a phase `θ ≥ ℓ` and `y, z ≥ 0` the
series `Σ_{n≥0} p⁺_{θ+nℓ}(y,z)` converges and `sampledGreen 0 ℓ θ y z ≤ (2√2/ℓ) R₀(y,z)`. -/
theorem summable_and_sampledGreen_le_crit {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) {y z : ℝ} (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    Summable (fun n : ℕ => killedDens (θ + n * ℓ) y z) ∧
      sampledGreen 0 ℓ θ y z ≤ 2 * √2 / ℓ * resolventR0 y z := by
  have hθ0 : 0 ≤ θ := hℓ.le.trans hθ
  have h := tsum_ite_ofReal_killedDens_le_crit hℓ hθ0 hy hz
  have hall : ∀ n : ℕ, ℓ ≤ θ + n * ℓ := fun n => by
    have : (0 : ℝ) ≤ n * ℓ := by positivity
    linarith
  simp only [hall, ↓reduceIte] at h
  rw [sampledGreen_zero_eq]
  exact summable_and_tsum_le_of_ofReal (fun n => killedDens_nonneg _ hy hz)
    (mul_nonneg (by positivity) (resolventR0_nonneg hy hz)) h

/-- **`sampledGreen_le_crit`** (node `MK:s6.1-sampled-green-bound`, rate-one form consumed by GS; MK-C §C1 (a)): for `ℓ > 0`,
a phase `θ ≥ ℓ` and `y, z ≥ 0`, `Σ_{n≥0} p⁺_{θ+nℓ}(y,z) = sampledGreen 0 ℓ θ y z ≤ (2√2/ℓ) · 2 min(y,z)`. -/
theorem sampledGreen_le_crit {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sampledGreen 0 ℓ θ y z ≤ 2 * √2 / ℓ * resolventR0 y z :=
  (summable_and_sampledGreen_le_crit hℓ hθ hy hz).2

theorem sampledGreen_zero_nonneg (ℓ θ : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ sampledGreen 0 ℓ θ y z :=
  sampledGreen_nonneg 0 ℓ θ hy hz

/-- `ℝ≥0∞` form for the times `t_n = (n+1)h`, `n ≥ 0` (the form GS sums under the integral):
`Σ_{n≥0} p⁺_{(n+1)h}(y,z) ≤ (2√2/h) R₀(y,z)` for `h > 0`, `y, z ≥ 0`. -/
theorem tsum_ofReal_killedDens_le_crit {h : ℝ} (hh : 0 < h) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∑' n : ℕ, ENNReal.ofReal (killedDens ((n + 1) * h) y z) ≤ ENNReal.ofReal (2 * √2 / h * resolventR0 y z) := by
  have h1 := tsum_ite_ofReal_killedDens_le_crit hh hh.le hy hz
  have hall : ∀ n : ℕ, h ≤ h + n * h := fun n => by
    have : (0 : ℝ) ≤ n * h := by positivity
    linarith
  simp only [hall, ↓reduceIte] at h1
  refine le_of_eq_of_le (tsum_congr fun n => ?_) h1
  rw [show ((n : ℝ) + 1) * h = h + n * h by ring]

/-! ### Variance rate `σ²` (MK §6.1 with `σ = γ`, `μ = 0`) -/

/-- The driftless killed density with variance rate `σ²` is the reflection formula
`p_t(u,v) = [e^{−(u−v)²/(2σ²t)} − e^{−(u+v)²/(2σ²t)}]/√(2πσ²t)` (MK l. 662–664 at `μ = 0`). -/
theorem killedDensVar_zero_eq (σ t u v : ℝ) :
    killedDensVar σ 0 t u v =
      (Real.exp (-(u - v) ^ 2 / (2 * σ ^ 2 * t)) - Real.exp (-(u + v) ^ 2 / (2 * σ ^ 2 * t))) /
        √(2 * Real.pi * σ ^ 2 * t) := by
  simp [killedDensVar]

/-- The reflection identity at `μ = 0` (REUSE `MinkowskiContent.Killed.setLIntegral_survVar_eq`, external
`ext:bm-reflection`): `p_t(u,·)` is the density of `u + σw_t` killed at `0`, i.e.
`E[f(u + σw_t); min_{s≤t}(u + σw_s) > 0] = ∫_0^∞ f(v) p_t(u,v) dv`. -/
theorem setLIntegral_survVar_zero_eq {σ : ℝ} (hσ : 0 < σ) (u : ℝ) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w in {w : C(ℝ≥0, ℝ) | ∀ s ≤ t, 0 < u + σ * w s}, f (u + σ * w t) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ v in Ioi 0, f v * ENNReal.ofReal (killedDensVar σ 0 t u v) := by
  simpa using setLIntegral_survVar_eq hσ 0 u ht hf

/-- Scaling: `p_t(u,v) = σ⁻¹ p⁺_t(u/σ, v/σ)` at `μ = 0`. -/
theorem killedDensVar_zero_eq_killedDens {σ : ℝ} (hσ : 0 < σ) (t u v : ℝ) :
    killedDensVar σ 0 t u v = σ⁻¹ * killedDens t (u / σ) (v / σ) := by
  rw [killedDensVar_eq hσ]
  simp

theorem lintegral_killedDensVar_zero_eq {σ : ℝ} (hσ : 0 < σ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (killedDensVar σ 0 t u v) = ENNReal.ofReal (2 * min u v / σ ^ 2) := by
  simp_rw [killedDensVar_zero_eq_killedDens hσ, ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  rw [lintegral_const_mul _ (measurable_killedDens_time _ _).ennreal_ofReal,
    lintegral_killedDens_eq_crit (div_nonneg hu hσ.le) (div_nonneg hv hσ.le), ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le),
    resolventR0, min_div_div_right hσ.le]
  congr 1
  field_simp

theorem integrableOn_killedDensVar_zero {σ : ℝ} (hσ : 0 < σ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntegrableOn (fun t => killedDensVar σ 0 t u v) (Ioi 0) := by
  simp_rw [killedDensVar_zero_eq_killedDens hσ]
  exact (integrableOn_killedDens_crit (div_nonneg hu hσ.le) (div_nonneg hv hσ.le)).const_mul _

/-- **`MK:s6.1-sampled-green-bound#green-density`** (MK l. 660–667 at `μ = 0`): for `σ > 0` (`σ = γ`) and `u, v ≥ 0`,
the Green density of Brownian motion with variance rate `σ²` killed at `0` is
`G_0(u,v) = ∫_0^∞ p_t(u,v) dt = 2 min(u,v)/σ²` (the explicit `p_t` is `killedDensVar_zero_eq`). -/
theorem greenVar_zero_eq {σ : ℝ} (hσ : 0 < σ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    greenVar σ 0 u v = 2 * min u v / σ ^ 2 := by
  have hnn : ∀ t, 0 ≤ killedDensVar σ 0 t u v := fun t => killedDensVar_nonneg hσ 0 t hu hv
  have hm : Measurable fun t => killedDensVar σ 0 t u v :=
    (measurable_killedDensVar_uncurry σ 0).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  rw [greenVar, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable,
    lintegral_killedDensVar_zero_eq hσ hu hv, ENNReal.toReal_ofReal (by positivity)]

/-- **`MK:s6.1-sampled-green-bound#interval-comparison`** (MK l. 676–681 at `μ = 0`): for `h > 0`, `t_n = nh` with `n ≥ 1`,
`t ∈ [t_n, t_{n+1}]` and `u, v ≥ 0`, `p_{t_n}(u,v) ≤ 2√2 p_t(u,v)` (variance rate `σ²`; the constant is absolute). -/
theorem killedDensVar_zero_le_two_sqrt_two_mul {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht1 : n * h ≤ t) (ht2 : t ≤ (n + 1) * h) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    killedDensVar σ 0 (n * h) u v ≤ 2 * √2 * killedDensVar σ 0 t u v := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * h := by positivity
  have h2 : t ≤ 2 * (n * h) := by nlinarith
  rw [killedDensVar_zero_eq_killedDens hσ, killedDensVar_zero_eq_killedDens hσ]
  have := killedDens_le_two_sqrt_two_mul hpos ht1 h2 (div_nonneg hu hσ.le) (div_nonneg hv hσ.le)
  have hσi : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ.le
  calc σ⁻¹ * killedDens (n * h) (u / σ) (v / σ) ≤ σ⁻¹ * (2 * √2 * killedDens t (u / σ) (v / σ)) :=
        mul_le_mul_of_nonneg_left this hσi
    _ = 2 * √2 * (σ⁻¹ * killedDens t (u / σ) (v / σ)) := by ring

/-- **`MK:s6.1-sampled-green-bound`**, the sum bound with its constant (MK l. 682–683 at `μ = 0`): for `σ, h > 0` and
`u, v ≥ 0`, `Σ_{n≥1} p_{nh}(u,v)` converges and is at most `C_h min(u,v)` with `C_h = 4√2/(hσ²)` (depending only on `h`
and `σ = γ`). -/
theorem tsum_killedDensVar_zero_le {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Summable (fun n : ℕ => killedDensVar σ 0 ((n + 1) * h) u v) ∧
      ∑' n : ℕ, killedDensVar σ 0 ((n + 1) * h) u v ≤ 4 * √2 / (h * σ ^ 2) * min u v := by
  have hu' : 0 ≤ u / σ := div_nonneg hu hσ.le
  have hv' : 0 ≤ v / σ := div_nonneg hv hσ.le
  have hS := summable_and_sampledGreen_le_crit hh le_rfl hu' hv'
  have e : ∀ n : ℕ, killedDensVar σ 0 ((n + 1) * h) u v = σ⁻¹ * killedDens (h + n * h) (u / σ) (v / σ) := fun n => by
    rw [killedDensVar_zero_eq_killedDens hσ, show ((n : ℝ) + 1) * h = h + n * h by ring]
  simp_rw [e]
  refine ⟨hS.1.mul_left _, ?_⟩
  rw [tsum_mul_left, ← sampledGreen_zero_eq]
  calc σ⁻¹ * sampledGreen 0 h h (u / σ) (v / σ) ≤ σ⁻¹ * (2 * √2 / h * resolventR0 (u / σ) (v / σ)) :=
        mul_le_mul_of_nonneg_left hS.2 (inv_nonneg.2 hσ.le)
    _ = 4 * √2 / (h * σ ^ 2) * min u v := by
        rw [resolventR0, min_div_div_right hσ.le]
        field_simp
        ring

/-- **`MK:s6.1-sampled-green-bound`** (MK l. 660–683 at the critical instance `μ = γδ = 0`; `σ = γ`), all four parts:
the explicit killed density, its Green density `G_0 = 2 min(u,v)/σ²`, the interval comparison `p_{t_n} ≤ 2√2 p_t`
(`n ≥ 1`, `t ∈ [t_n, t_{n+1}]`, `t_n = nh`), and the sampled bound `Σ_{n≥1} p_{t_n}(u,v) ≤ C_h min(u,v)` with a constant
`C_h` depending only on `h` and `σ`, uniform in `u, v`. -/
theorem sampledGreenBound_crit {σ : ℝ} (hσ : 0 < σ) {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t u v : ℝ, killedDensVar σ 0 t u v =
        (Real.exp (-(u - v) ^ 2 / (2 * σ ^ 2 * t)) - Real.exp (-(u + v) ^ 2 / (2 * σ ^ 2 * t))) /
          √(2 * Real.pi * σ ^ 2 * t)) ∧
      (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → greenVar σ 0 u v = 2 * min u v / σ ^ 2) ∧
      (∀ (n : ℕ) (t u v : ℝ), 1 ≤ n → n * h ≤ t → t ≤ (n + 1) * h → 0 ≤ u → 0 ≤ v →
        killedDensVar σ 0 (n * h) u v ≤ 2 * √2 * killedDensVar σ 0 t u v) ∧
      (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Summable (fun n : ℕ => killedDensVar σ 0 ((n + 1) * h) u v) ∧
        ∑' n : ℕ, killedDensVar σ 0 ((n + 1) * h) u v ≤ C * min u v) :=
  ⟨4 * √2 / (h * σ ^ 2), by positivity, killedDensVar_zero_eq σ, fun _ _ hu hv => greenVar_zero_eq hσ hu hv,
    fun _ _ _ _ hn ht1 ht2 hu hv => killedDensVar_zero_le_two_sqrt_two_mul hσ hh hn ht1 ht2 hu hv,
    fun _ _ hu hv => tsum_killedDensVar_zero_le hσ hh hu hv⟩

end CriticalCase.MK.Killed
