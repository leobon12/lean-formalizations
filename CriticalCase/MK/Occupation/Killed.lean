import MinkowskiContent.Occupation.Absolute
import MinkowskiContent.Killed.Laplace
import MinkowskiContent.Killed.Drift

/-!
# The killed one-point identity (11.7) at δ = 0 and the unit-window mass (packet OCC-0)

Source: [MK] = `source/minkowski-content-2026-11-24.pdf`, §11, proof of Theorem 11.2 (l. 1684–1704); blueprint
`blueprint/MK-C.md` **C2**. Packet OCC-0 of `planning/PACKETS-MK.md`; graph nodes `MK:eq11.7` and
`MK:thm11.2#reflection-window-bound` of `planning/graph/MK/DEPGRAPH.md`.

At criticality `γ² = 2d` (`δ = 0`) the free drifted one-point bound S0 of the subcritical project
(`MinkowskiContent.Occupation.lintegral_alive_le`, which drops the killing) is too weak: the killing must be kept.

* `killedExp a t g = E[g(a + B_t); min_{u ≤ t}(a + B_u) > 0]` (`B` the canonical process of the Wiener law), the killed twin
  of `MinkowskiContent.Occupation.driftExp` at `δ = 0`; `killedExp_eq_lintegral`: for `t > 0` it is
  `∫_{(0,∞)} g(z) p⁺_t(a,z) dz`; `killedExp_zero`: `killedExp a 0 g = g a`.
* **(11.7)** `exp_mul_killedDriftDens_eq_crit` (`e^{dt} p^{γ,+}_t(a,y) = e^{γ(y−a)} p⁺_t(a,y)`), `lintegral_alive_eq_crit`
  (`E[1{t<τ_a(x)} e^{dt} f(Y^a_t(x))] = e^{−γa} killedExp a t (e^{γ·} f)`), the node form `eq11_7`, and the marked form
  `lintegral_alive_mark_eq_crit`.
* `winMass a t S = killedExp a t 1_{[S,S+1)}` (the killed mass of a unit height window; `t = 0` included);
  `killedDens_le_mul` (`p⁺_t(a,y) ≤ 2ay t^{−3/2} e^{−(y−a)²/(2t)}`); **the reflection window bound**
  `reflection_window_bound` and its `winMass` forms `winMass_le_large`, `winMass_le_small`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Killed (heatDens killedDens killedDriftDens survSet)
open MinkowskiContent.Filtration (height alive killedOp survPath)

namespace CriticalCase.MK.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵]

/-! ## The killed expectation -/

/-- **The killed expectation** `E[g(a + B_t); min_{u≤t}(a + B_u) > 0]` under the Wiener law (blueprint MK-C C2). -/
def killedExp (a t : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w in survSet a 0 t.toNNReal, g (a + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw

/-- For `t > 0`, `killedExp a t g = ∫_{(0,∞)} g(z) p⁺_t(a,z) dz` (reflection formula, `Killed.setLIntegral_survSet_eq`). -/
theorem killedExp_eq_lintegral {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    killedExp a t g = ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (killedDens t a z) := by
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  rw [killedExp, MinkowskiContent.Killed.setLIntegral_survSet_eq ha ht' hg, Real.coe_toNNReal _ ht.le]

/-- At time `0`: `killedExp a 0 g = g a` (`a > 0`). -/
theorem killedExp_zero {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) : killedExp a 0 g = g a := by
  have h0 := LBMHigherDim.DMS.ae_realWiener_zero
  have hmem : ∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, w ∈ survSet a 0 (0 : ℝ).toNNReal := by
    filter_upwards [h0] with w hw
    intro u hu
    have hu0 : u = 0 := le_antisymm (by simpa using hu) zero_le
    rw [hu0, hw]
    simpa using ha
  rw [killedExp, Measure.restrict_eq_self_of_ae_mem hmem]
  have h : ∫⁻ w, g (a + w (0 : ℝ).toNNReal) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ _w, g a ∂BouRabeeGwynne.realWienerLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with w hw
    simp [hw]
  rw [h, lintegral_const, measure_univ, mul_one]

theorem killedExp_mono (a t : ℝ) {g g' : ℝ → ℝ≥0∞} (h : ∀ z, g z ≤ g' z) : killedExp a t g ≤ killedExp a t g' :=
  lintegral_mono fun _ => h _

theorem killedExp_le (a t : ℝ) {g : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (h : ∀ z, g z ≤ M) : killedExp a t g ≤ M := by
  calc killedExp a t g ≤ ∫⁻ w, g (a + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ _w, M ∂BouRabeeGwynne.realWienerLaw := lintegral_mono fun _ => h _
    _ = M := by rw [lintegral_const, measure_univ, mul_one]

/-! ## (11.7) at δ = 0 -/

/-- **(11.7), density form** at `γ² = 2d`: `e^{dt} p^{γ,+}_t(a,y) = e^{γ(y−a)} p⁺_t(a,y)`. -/
theorem exp_mul_killedDriftDens_eq_crit {γ : ℝ} (hγd : γ ^ 2 = 2 * d) (t a y : ℝ) :
    Real.exp (d * t) * killedDriftDens γ t a y = Real.exp (γ * (y - a)) * killedDens t a y := by
  have h := MinkowskiContent.Killed.exp_mul_killedDriftDens_eq (δ := 0) (Q := γ) (d := (d : ℝ))
    (by rw [hγd]; ring) t a y
  rw [h]
  simp

/-- The sub-density of `Y^a_t(x)` on `{t < τ_a(x)}` is `p^{γ,+}_t(a,·)` (`t > 0`): `E[f(Y^a_t(x)); t < τ_a(x)] =
`∫_{(0,∞)} f(z) p^{γ,+}_t(a,z) dz`. -/
theorem lintegral_alive_eq_subDens (hW : IsWhiteNoise P W) (γ : ℝ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (x : Rd d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => f (height P W γ a t x ω)) ω ∂P =
      ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (killedDriftDens γ t a z) := by
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  have hf' : Measurable fun z => ENNReal.ofReal (Real.exp (-(d * t))) * f z := measurable_const.mul hf
  have h := MinkowskiContent.Filtration.lintegral_alive_eq hW γ ha ht.le x hf'
  have e1 : ∀ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t)) *
      (ENNReal.ofReal (Real.exp (-(d * t))) * f (height P W γ a t x ω))) ω =
      (alive P W γ a t x).indicator (fun ω => f (height P W γ a t x ω)) ω := by
    intro ω
    by_cases hω : ω ∈ alive P W γ a t x
    · rw [indicator_of_mem hω, indicator_of_mem hω, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  simp_rw [e1] at h
  rw [h, killedOp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 := MinkowskiContent.Killed.setLIntegral_survSet_drift_eq γ a ht' hf
  rw [Real.coe_toNNReal _ ht.le] at h2
  rw [show survPath a γ t.toNNReal = survSet a γ t.toNNReal from rfl, h2, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one,
    one_mul]

/-- **(11.7) at δ = 0** (`[0,∞]` form, every `t ≥ 0`): `E[1{t<τ_a(x)} e^{dt} f(Y^a_t(x))] =
e^{−γa} · killedExp a t (z ↦ e^{γz} f(z))`. -/
theorem lintegral_alive_eq_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 ≤ t) (x : Rd d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (alive P W γ a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * f (height P W γ a t x ω)) ω ∂P =
      ENNReal.ofReal (Real.exp (-(γ * a))) * killedExp a t (fun z => ENNReal.ofReal (Real.exp (γ * z)) * f z) := by
  have := hW.isProbabilityMeasure
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [MinkowskiContent.Filtration.alive_zero γ ha x, killedExp_zero ha]
    simp only [indicator_univ, MinkowskiContent.Filtration.height_zero, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
    rw [lintegral_const, measure_univ, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · have hexp : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (γ * z)) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
    rw [lintegral_indicator (MinkowskiContent.Filtration.measurableSet_alive γ a ht x),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (MinkowskiContent.Filtration.measurableSet_alive γ a ht x),
      lintegral_alive_eq_subDens hW γ ha hpos x hf, killedExp_eq_lintegral ha hpos (g := fun z => ENNReal.ofReal (Real.exp (γ * z)) * f z) (hexp.mul hf),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    have e := exp_mul_killedDriftDens_eq_crit hγd t a z
    calc ENNReal.ofReal (Real.exp (d * t)) * (f z * ENNReal.ofReal (killedDriftDens γ t a z))
        = f z * ENNReal.ofReal (Real.exp (d * t) * killedDriftDens γ t a z) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
      _ = f z * ENNReal.ofReal (Real.exp (-(γ * a)) * Real.exp (γ * z) * killedDens t a z) := by
          rw [e, show γ * (z - a) = -(γ * a) + γ * z by ring, Real.exp_add]
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

/-- **Graph node `MK:eq11.7`** ((11.7) at P0: `Q = γ`, `δ = 0`, `d = γ²/2`; MK l. 1687–1689): for `t > 0`, `a > 0`,
(i) `e^{dt} p^{γ,+}_t(a,y) = e^{γ(y−a)} p⁺_t(a,y)` for every `y`; (ii) `p^{γ,+}_t(a,·)` is the sub-density of `Y^a_t(x)` on
`{t < τ_a(x)}`; (iii) `e^{dt} E[f(Y^a_t(x)); t < τ_a(x)] = ∫_{(0,∞)} e^{γ(y−a)} p⁺_t(a,y) f(y) dy` for Borel `f ≥ 0`. -/
theorem eq11_7 (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    (∀ y : ℝ, Real.exp (d * t) * killedDriftDens γ t a y = Real.exp (γ * (y - a)) * killedDens t a y) ∧
    (∀ (x : Rd d) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => f (height P W γ a t x ω)) ω ∂P =
        ∫⁻ y in Ioi 0, f y * ENNReal.ofReal (killedDriftDens γ t a y)) ∧
    (∀ (x : Rd d) (f : ℝ → ℝ≥0∞), Measurable f →
      ENNReal.ofReal (Real.exp (d * t)) *
          ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => f (height P W γ a t x ω)) ω ∂P =
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (γ * (y - a)) * killedDens t a y) * f y) := by
  refine ⟨exp_mul_killedDriftDens_eq_crit hγd t a, fun x f hf => lintegral_alive_eq_subDens hW γ ha ht x hf,
    fun x f hf => ?_⟩
  rw [lintegral_alive_eq_subDens hW γ ha ht x hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← exp_mul_killedDriftDens_eq_crit hγd t a y, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- **(11.7), marked form**: a mark `Zx` measurable for the noise of scales `< e^{−t}` is frozen, then (11.7):
`E[1{t<τ} e^{dt} F(Y_t, Zx)] = e^{−γa} killedExp a t (z ↦ e^{γz} ∫ F(z, ζ) P_{Zx}(dζ))`. -/
theorem lintegral_alive_mark_eq_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] Zx) {F : ℝ × 𝒵 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (alive P W γ a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * F (height P W γ a t x ω, Zx ω)) ω ∂P =
      ENNReal.ofReal (Real.exp (-(γ * a))) *
        killedExp a t (fun y => ENNReal.ofReal (Real.exp (γ * y)) * ∫⁻ z, F (y, z) ∂(P.map Zx)) := by
  have := hW.isProbabilityMeasure
  rw [MinkowskiContent.Occupation.lintegral_alive_mark_eq hW γ a ht x hZ
    (Ψ := fun p => ENNReal.ofReal (Real.exp (d * t)) * F p) (measurable_const.mul hF)]
  have e : ∀ y : ℝ, ∫⁻ z, ENNReal.ofReal (Real.exp (d * t)) * F (y, z) ∂(P.map Zx) =
      ENNReal.ofReal (Real.exp (d * t)) * ∫⁻ z, F (y, z) ∂(P.map Zx) := fun y =>
    lintegral_const_mul _ (hF.comp measurable_prodMk_left)
  simp_rw [e]
  exact lintegral_alive_eq_crit hW hγd ha ht x (f := fun y => ∫⁻ z, F (y, z) ∂(P.map Zx)) hF.lintegral_prod_right'

/-! ## The unit-window mass and the reflection bound -/

/-- **The killed mass of the unit window** `[S, S+1)`: `P(a + B_t ∈ [S, S+1), min_{u≤t}(a + B_u) > 0)`. -/
def winMass (a t S : ℝ) : ℝ≥0∞ := killedExp a t ((Ico S (S + 1)).indicator 1)

theorem winMass_le_one (a t S : ℝ) : winMass a t S ≤ 1 :=
  killedExp_le a t fun z => by
    by_cases h : z ∈ Ico S (S + 1)
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]

theorem winMass_zero {a : ℝ} (ha : 0 < a) {S : ℝ} (hS : a < S) : winMass a 0 S = 0 := by
  rw [winMass, killedExp_zero ha, indicator_of_notMem]
  exact fun h => absurd h.1 (not_le.2 hS)

/-- `1 − e^{−u} ≤ u`. -/
theorem one_sub_exp_neg_le (u : ℝ) : 1 - Real.exp (-u) ≤ u := by
  have := Real.add_one_le_exp (-u); linarith

/-- `(√(2πt))⁻¹ · t⁻¹ ≤ t^{−3/2}` (`t > 0`). -/
theorem inv_sqrt_two_pi_mul_inv_le {t : ℝ} (ht : 0 < t) : (√(2 * Real.pi * t))⁻¹ * t⁻¹ ≤ t ^ (-(3 / 2 : ℝ)) := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have e : t ^ (-(3 / 2 : ℝ)) = (√t)⁻¹ * t⁻¹ := by
    rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add ht, Real.rpow_one,
      ← Real.sqrt_eq_rpow, mul_inv]
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 ht.le)
  refine inv_anti₀ hst (Real.sqrt_le_sqrt ?_)
  have : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  nlinarith

/-- **Pointwise reflection bound**: `p⁺_t(a,y) ≤ 2ay t^{−3/2} e^{−(y−a)²/(2t)}` (`t > 0`, `a, y ≥ 0`), from
`p⁺_t(a,y) = p_t(y−a)(1 − e^{−2ay/t})` and `1 − e^{−u} ≤ u`. -/
theorem killedDens_le_mul {t : ℝ} (ht : 0 < t) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    killedDens t a y ≤ 2 * a * y * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(y - a) ^ 2 / (2 * t)) := by
  rw [MinkowskiContent.Killed.killedDens_eq_mul ht, heatDens]
  have h1 : 1 - Real.exp (-(2 * a * y / t)) ≤ 2 * a * y / t := one_sub_exp_neg_le _
  have h2 : 0 ≤ 1 - Real.exp (-(2 * a * y / t)) := by
    have : Real.exp (-(2 * a * y / t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 2 * a * y / t := by positivity
      linarith)
    linarith
  have h3 := inv_sqrt_two_pi_mul_inv_le ht
  have hE := (Real.exp_pos (-(y - a) ^ 2 / (2 * t))).le
  have hS : 0 ≤ (√(2 * Real.pi * t))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc (√(2 * Real.pi * t))⁻¹ * Real.exp (-(y - a) ^ 2 / (2 * t)) * (1 - Real.exp (-(2 * a * y / t)))
      ≤ (√(2 * Real.pi * t))⁻¹ * Real.exp (-(y - a) ^ 2 / (2 * t)) * (2 * a * y / t) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hS hE)
    _ = 2 * a * y * ((√(2 * Real.pi * t))⁻¹ * t⁻¹) * Real.exp (-(y - a) ^ 2 / (2 * t)) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ 2 * a * y * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(y - a) ^ 2 / (2 * t)) := by
        gcongr

/-- A pointwise bound `p⁺_t(a,z) ≤ M` on the window gives `winMass a t S ≤ M` (`t > 0`). -/
theorem winMass_le_of_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {S M : ℝ}
    (hM : ∀ z, S ≤ z → z < S + 1 → 0 < z → killedDens t a z ≤ M) : winMass a t S ≤ ENNReal.ofReal M := by
  have hind : Measurable ((Ico S (S + 1)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ico
  rw [winMass, killedExp_eq_lintegral ha ht hind]
  calc ∫⁻ z in Ioi 0, (Ico S (S + 1)).indicator 1 z * ENNReal.ofReal (killedDens t a z)
      ≤ ∫⁻ z in Ioi 0, (Ico S (S + 1)).indicator (fun _ => ENNReal.ofReal M) z := by
        refine setLIntegral_mono (measurable_const.indicator measurableSet_Ico) fun z hz => ?_
        by_cases h : z ∈ Ico S (S + 1)
        · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
          exact ENNReal.ofReal_le_ofReal (hM z h.1 h.2 hz)
        · simp [indicator_of_notMem h]
    _ ≤ ∫⁻ z, (Ico S (S + 1)).indicator (fun _ => ENNReal.ofReal M) z := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal M := by
        rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, show S + 1 - S = 1 by ring,
          ENNReal.ofReal_one, mul_one]

/-- The window bound used for `S ≥ 2(a+1)`: `winMass a t S ≤ 4aS t^{−3/2} e^{−(S−a)²/(2t)}`. -/
theorem winMass_le_large {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {S : ℝ} (hS : 2 * (a + 1) ≤ S) :
    winMass a t S ≤ ENNReal.ofReal (4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(S - a) ^ 2 / (2 * t))) := by
  refine winMass_le_of_le ha ht fun z hz1 hz2 hz0 => (killedDens_le_mul ht ha.le hz0.le).trans ?_
  have hta : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have hzS : 2 * a * z ≤ 4 * a * S := by nlinarith
  have hsq : (S - a) ^ 2 ≤ (z - a) ^ 2 := by nlinarith
  have hE : Real.exp (-(z - a) ^ 2 / (2 * t)) ≤ Real.exp (-(S - a) ^ 2 / (2 * t)) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hS0 : 0 ≤ 4 * a * S := mul_nonneg (by positivity) (by linarith)
  calc 2 * a * z * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(z - a) ^ 2 / (2 * t))
      ≤ 4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(z - a) ^ 2 / (2 * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzS hta) (Real.exp_pos _).le
    _ ≤ 4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(S - a) ^ 2 / (2 * t)) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hS0 hta)

/-- The window bound used for `S ≤ 2(a+1)`: `winMass a t S ≤ 2a(2a+3) t^{−3/2}`. -/
theorem winMass_le_small {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {S : ℝ} (hS : S ≤ 2 * (a + 1)) :
    winMass a t S ≤ ENNReal.ofReal (2 * a * (2 * a + 3) * t ^ (-(3 / 2 : ℝ))) := by
  refine winMass_le_of_le ha ht fun z hz1 hz2 hz0 => (killedDens_le_mul ht ha.le hz0.le).trans ?_
  have hta : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have hE : Real.exp (-(z - a) ^ 2 / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  have hz : z ≤ 2 * a + 3 := by linarith
  calc 2 * a * z * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(z - a) ^ 2 / (2 * t))
      ≤ 2 * a * z * t ^ (-(3 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2 * a * (2 * a + 3) * t ^ (-(3 / 2 : ℝ)) := by
        rw [mul_one]; gcongr

/-- **Graph node `MK:thm11.2#reflection-window-bound`** (MK l. 1699–1704, `δ = 0`): for `a > 0` there is `C` (depending only
on `a`; here `C = 4a`) with `∫_{(S,S+1)} p⁺_t(a,y) dy ≤ C S t^{−3/2} exp[−b²/(2t)]`, `b = S − a`, for all `S ≥ 2(a+1)`,
`t > 0`. -/
theorem reflection_window_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 2 * (a + 1) ≤ S → ∀ t : ℝ, 0 < t →
      ∫ y in Ioo S (S + 1), killedDens t a y ≤ C * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(S - a) ^ 2 / (2 * t)) := by
  refine ⟨4 * a, by positivity, fun S hS t ht => ?_⟩
  have hS0 : 0 < S := by linarith
  have hb : 0 ≤ 4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(S - a) ^ 2 / (2 * t)) := by
    have := Real.rpow_nonneg ht.le (-(3 / 2 : ℝ)); positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy =>
      MinkowskiContent.Killed.killedDens_nonneg t ha.le (by linarith [hy.1]))
    ((MinkowskiContent.Killed.measurable_killedDens t a).aestronglyMeasurable)]
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  calc ∫⁻ y in Ioo S (S + 1), ENNReal.ofReal (killedDens t a y)
      ≤ ∫⁻ _y in Ioo S (S + 1),
          ENNReal.ofReal (4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(S - a) ^ 2 / (2 * t))) := by
        refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal ?_
        refine (killedDens_le_mul ht ha.le (by linarith [hz.1])).trans ?_
        have hta : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
        have hzS : 2 * a * z ≤ 4 * a * S := by nlinarith [hz.2]
        have hsq : (S - a) ^ 2 ≤ (z - a) ^ 2 := by nlinarith [hz.1]
        have hE : Real.exp (-(z - a) ^ 2 / (2 * t)) ≤ Real.exp (-(S - a) ^ 2 / (2 * t)) :=
          Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))
        have hS0 : 0 ≤ 4 * a * S := mul_nonneg (by positivity) (by linarith)
        calc 2 * a * z * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(z - a) ^ 2 / (2 * t))
            ≤ 4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(z - a) ^ 2 / (2 * t)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzS hta) (Real.exp_pos _).le
          _ ≤ 4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(S - a) ^ 2 / (2 * t)) :=
              mul_le_mul_of_nonneg_left hE (mul_nonneg hS0 hta)
    _ = ENNReal.ofReal (4 * a * S * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(S - a) ^ 2 / (2 * t))) := by
        rw [setLIntegral_const, Real.volume_Ioo, show S + 1 - S = 1 by ring, ENNReal.ofReal_one, mul_one]

end CriticalCase.MK.Occupation
