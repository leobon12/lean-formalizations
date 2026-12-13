import CriticalCase.MK.Killed.Defs
import MinkowskiContent.Killed.Drift
import MinkowskiContent.Killed.Laplace

/-!
# (10.1) at δ = 0: the killed time integral and the potential formula (packet KC-A)

Source: MK §10, (10.1) and its proof (l. 1352–1377), at `γ = Q = √(2d)`, `δ = 0`. Graph nodes (planning/graph/MK/DEPGRAPH.md):

* `MK:eq10.1#delta-pos-potential` (REUSE): `∫_0^∞ e^{−δ′²t/2} p⁺_t(y,z) dt = R_{δ′}(y,z)` for `δ′ > 0`
  = `MinkowskiContent.Killed.lintegral_exp_mul_killedDens`;
* the route "δ′ ↓ 0, then monotone convergence" (former node `MK:eq10.1#route-delta-limit`, l. 1375–1377):
  `tendsto_resolventR_zero` (`R_{δ′}(y,z) → R₀(y,z)`) and `tendsto_lintegral_exp_mul_killedDens_zero` (the monotone limit of
  the time integrals);
* `MK:eq10.1#killed-time-integral`: `∫_0^∞ p⁺_t(y,z) dt = R₀(y,z) = 2 min(y,z)` (`lintegral_killedDens_eq_crit`,
  `integral_killedDens_eq_crit`, `integrableOn_killedDens_crit`);
* `MK:eq10.1#killed-drift-density` (REUSE): `MinkowskiContent.Killed.setLIntegral_survSet_drift_eq` and
  `MinkowskiContent.Killed.exp_mul_killedDriftDens_eq` at `δ := 0` (no δ > 0 hypothesis);
* `MK:eq10.1`: the headline `lintegral_potential_eq_crit` (the twin of `MinkowskiContent.Killed.lintegral_potential_eq` with
  `R₀(y,z) = 2 min(y,z)`), with the `y ≤ z` clause `CriticalCase.MK.Killed.exp_mul_resolventR0_eq_of_le` (`Defs.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.MK.Killed

open MinkowskiContent.Killed

/-! ### The limit `R_δ → R₀` as `δ → 0` -/

/-- `(e^{−δa} − e^{−δb})/δ → b − a` as `δ → 0`, `δ ≠ 0` (the derivative of `δ ↦ e^{−δa} − e^{−δb}` at `0`). -/
theorem tendsto_exp_sub_exp_div (a b : ℝ) :
    Tendsto (fun δ : ℝ => (Real.exp (-(δ * a)) - Real.exp (-(δ * b))) / δ) (𝓝[≠] 0) (𝓝 (b - a)) := by
  have ha : HasDerivAt (fun δ : ℝ => Real.exp (-(δ * a))) (Real.exp (-((0 : ℝ) * a)) * -(1 * a)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const a).neg).exp
  have hb : HasDerivAt (fun δ : ℝ => Real.exp (-(δ * b))) (Real.exp (-((0 : ℝ) * b)) * -(1 * b)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).neg).exp
  have h := (ha.sub hb).tendsto_slope
  have e1 : Real.exp (-((0 : ℝ) * a)) * -(1 * a) - Real.exp (-((0 : ℝ) * b)) * -(1 * b) = b - a := by
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
    ring
  rw [e1] at h
  refine h.congr fun δ => ?_
  rw [slope_def_field]
  simp

/-- **`R_δ(y,z) → R₀(y,z) = 2 min(y,z)` as `δ → 0`** (`δ ≠ 0`; every real `y, z`): MK l. 1376–1377, "the limit
`(a + y) − |a − y| = 2(a ∧ y)`". -/
theorem tendsto_resolventR_zero (y z : ℝ) :
    Tendsto (fun δ : ℝ => resolventR δ y z) (𝓝[≠] 0) (𝓝 (resolventR0 y z)) := by
  rw [resolventR0_eq_add_sub_abs]
  exact tendsto_exp_sub_exp_div |z - y| (z + y)

/-- The same limit from the right, `δ ↓ 0`. -/
theorem tendsto_resolventR_zero_right (y z : ℝ) :
    Tendsto (fun δ : ℝ => resolventR δ y z) (𝓝[>] 0) (𝓝 (resolventR0 y z)) :=
  (tendsto_resolventR_zero y z).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)

/-! ### The killed time integral by monotone convergence (route of MK l. 1375–1377) -/

theorem measurable_killedDens_time (y z : ℝ) : Measurable fun t : ℝ => killedDens t y z :=
  measurable_killedDens_uncurry.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))

/-- The sequence `δ_n = 1/(n+1) ↓ 0`. -/
theorem tendsto_one_div_add_one_nhdsNE :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun _ => (Nat.one_div_pos_of_nat).ne'⟩

/-- **The route `δ′ ↓ 0`, then monotone convergence** (MK l. 1375–1377; former graph node `MK:eq10.1#route-delta-limit`):
along `δ_n = 1/(n+1) ↓ 0`, the `δ_n > 0` potentials `∫_0^∞ e^{−δ_n²t/2} p⁺_t(y,z) dt` (which equal `R_{δ_n}(y,z)`,
REUSE `lintegral_exp_mul_killedDens`) increase to `∫_0^∞ p⁺_t(y,z) dt`. -/
theorem tendsto_lintegral_exp_mul_killedDens_zero {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2 * t / 2)) * killedDens t y z)) atTop
      (𝓝 (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (killedDens t y z))) := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ_def
  have hδpos : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have hδanti : ∀ m n : ℕ, m ≤ n → δ n ≤ δ m := fun m n hmn => by
    simp only [hδ_def]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
  · exact (((by fun_prop : Measurable fun t : ℝ => Real.exp (-(δ n ^ 2 * t / 2))).mul
      (measurable_killedDens_time y z)).ennreal_ofReal).aemeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    intro m n hmn
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (killedDens_nonneg t hy hz))
    refine Real.exp_le_exp.2 ?_
    have h1 : δ n ^ 2 ≤ δ m ^ 2 := pow_le_pow_left₀ (hδpos n).le (hδanti m n hmn) 2
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    nlinarith
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2 * t / 2)) * killedDens t y z) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using h

/-- **`MK:eq10.1#killed-time-integral`** (MK l. 1373–1377): for `y, z ≥ 0`,
`∫_0^∞ p⁺_t(y,z) dt = R₀(y,z) = 2 min(y,z)` (`ℝ≥0∞` form; in particular finite). Proof: the route `δ′ ↓ 0` —
`tendsto_lintegral_exp_mul_killedDens_zero`, the REUSE identity `lintegral_exp_mul_killedDens` (node
`MK:eq10.1#delta-pos-potential`) and `tendsto_resolventR_zero`. -/
theorem lintegral_killedDens_eq_crit {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (killedDens t y z) = ENNReal.ofReal (resolventR0 y z) := by
  have h1 := tendsto_lintegral_exp_mul_killedDens_zero hy hz
  have hval : ∀ n : ℕ, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2 * t / 2)) * killedDens t y z) =
        ENNReal.ofReal (resolventR (1 / ((n : ℝ) + 1)) y z) := fun n =>
    lintegral_exp_mul_killedDens Nat.one_div_pos_of_nat hy hz
  simp_rw [hval] at h1
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (resolventR (1 / ((n : ℝ) + 1)) y z)) atTop
      (𝓝 (ENNReal.ofReal (resolventR0 y z))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_resolventR_zero y z).comp tendsto_one_div_add_one_nhdsNE)
  exact tendsto_nhds_unique h1 h2

/-- `t ↦ p⁺_t(y,z)` is integrable on `(0,∞)` for `y, z ≥ 0`. -/
theorem integrableOn_killedDens_crit {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    IntegrableOn (fun t => killedDens t y z) (Ioi 0) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun t => ENNReal.ofReal (killedDens t y z))
    (measurable_killedDens_time y z).ennreal_ofReal.aemeasurable
    (by rw [lintegral_killedDens_eq_crit hy hz]; exact ENNReal.ofReal_ne_top)
  rw [IntegrableOn]
  simpa only [ENNReal.toReal_ofReal (killedDens_nonneg _ hy hz)] using h

/-- **`MK:eq10.1#killed-time-integral`**, real form: `∫_0^∞ p⁺_t(y,z) dt = 2 min(y,z)` for `y, z ≥ 0`. -/
theorem integral_killedDens_eq_crit {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∫ t in Ioi (0 : ℝ), killedDens t y z = resolventR0 y z := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => killedDens_nonneg t hy hz)
    (measurable_killedDens_time y z).aestronglyMeasurable, lintegral_killedDens_eq_crit hy hz,
    ENNReal.toReal_ofReal (resolventR0_nonneg hy hz)]

/-! ### The drifted killed kernel at δ = 0 and (10.1) -/

/-- `e^{dt} p^{γ,+}_t(y,z) = e^{γ(z−y)} p⁺_t(y,z)` when `γ² − 2d = 0` (REUSE `exp_mul_killedDriftDens_eq` at `δ := 0`;
node `MK:eq10.1#killed-drift-density`). -/
theorem exp_mul_killedDriftDens_eq_crit {γ d : ℝ} (hγd : γ ^ 2 - 2 * d = 0) (t y z : ℝ) :
    Real.exp (d * t) * killedDriftDens γ t y z = Real.exp (γ * (z - y)) * killedDens t y z := by
  have h := exp_mul_killedDriftDens_eq (δ := 0) (by rw [hγd]; ring) t y z
  rw [h]
  simp

/-- The time integral of the drifted killed kernel at δ = 0: `∫_0^∞ e^{dt} p^{γ,+}_t(y,z) dt = e^{γ(z−y)} R₀(y,z)`
(`y, z ≥ 0`, `γ² = 2d`; the δ = 0 twin of `MinkowskiContent.Killed.lintegral_exp_mul_killedDriftDens`). -/
theorem lintegral_exp_mul_killedDriftDens_crit {γ d : ℝ} (hγd : γ ^ 2 - 2 * d = 0) {y z : ℝ} (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t) * killedDriftDens γ t y z) =
      ENNReal.ofReal (Real.exp (γ * (z - y)) * resolventR0 y z) := by
  simp_rw [exp_mul_killedDriftDens_eq_crit hγd, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (measurable_killedDens_time y z).ennreal_ofReal, lintegral_killedDens_eq_crit hy hz]

/-- **KC-A headline** ((10.1) at δ = 0, MK l. 1352–1360; twin of `MinkowskiContent.Killed.lintegral_potential_eq` with
`R₀(y, z) = 2 min(y, z)`; obtained by the graph's `#route-delta-limit`). -/
theorem lintegral_potential_eq_crit {γ d : ℝ} (hγd : γ ^ 2 - 2 * d = 0) {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) *
        ∫⁻ w in MinkowskiContent.Killed.survSet y γ t.toNNReal, f (y + γ * t + w t.toNNReal)
          ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - y)) * (2 * min y z)) * f z := by
  have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) *
      ∫⁻ w in survSet y γ t.toNNReal, f (y + γ * t + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) * (f z * ENNReal.ofReal (killedDriftDens γ t y z)) := by
    intro t ht
    have ht0 : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
    have h := setLIntegral_survSet_drift_eq γ y ht0 hf
    rw [Real.coe_toNNReal t (le_of_lt ht)] at h
    rw [h, ← lintegral_const_mul]
    exact hf.mul ((measurable_killedDriftDens γ t y).ennreal_ofReal)
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  have hk : Measurable fun p : ℝ × ℝ => killedDriftDens γ p.1 y p.2 :=
    (measurable_killedDriftDens_uncurry γ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (d * p.1)) * (f p.2 * ENNReal.ofReal (killedDriftDens γ p.1 y p.2)) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (d * p.1))).mul
      ((hf.comp measurable_snd).mul hk.ennreal_ofReal)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have e : ∀ t, ENNReal.ofReal (Real.exp (d * t)) * (f z * ENNReal.ofReal (killedDriftDens γ t y z)) =
      f z * ENNReal.ofReal (Real.exp (d * t) * killedDriftDens γ t y z) := fun t => by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  simp_rw [e]
  have hkt : Measurable fun t => killedDriftDens γ t y z :=
    (measurable_killedDriftDens_uncurry γ).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hm : Measurable fun t => ENNReal.ofReal (Real.exp (d * t) * killedDriftDens γ t y z) :=
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (d * t)).mul hkt).ennreal_ofReal
  rw [lintegral_const_mul _ hm, lintegral_exp_mul_killedDriftDens_crit hγd hy (le_of_lt hz), mul_comm, resolventR0]

end CriticalCase.MK.Killed
