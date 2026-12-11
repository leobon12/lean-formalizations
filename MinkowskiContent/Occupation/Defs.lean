import MinkowskiContent.Chaos.Limit
import MinkowskiContent.Filtration.Spatial
import MinkowskiContent.Killed.PoissonSampled

/-!
# Sampled occupation: definitions, marks, the free drifted one-point bound (blueprint C §C.11.0, C.11.2 S0)

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §11 (definitions before Theorem 11.2, and (11.7)); blueprint
`blueprint/C.md` **C.11.2** (Setting, S0). Packet MC-4 (blueprint packet P-C4), built on packets MC-1a/b
(`MinkowskiContent.Killed`), MC-2 (`MinkowskiContent.Filtration`) and MC-3 (`MinkowskiContent.Chaos`).

Notation: `Y^a_t(x) = height P W Q a t x`, `{t < τ_a(x)} = alive P W Q a t x`, `𝓕_t = filt P W t`,
`𝒢_t(S) = wnsSigma P W S (e^{-t})`, the grid `t_n = t₀ + nℓ`.

* `markVar` — the marked one-point variable `e^{dt} 1{t < τ_a(x)} φ(Y^a_t(x) − T, Z)`;
* `markOcc` — one generation `∫ w(x) e^{dt} 1{t < τ_a(x)} φ(Y^a_t(x) − T, Z(x)) dx`;
* `occJ` — **`J_T = e^{−γT} Σ_{n ≥ 0} e^{dt_n} ∫ w(x) 1{t_n < τ_a(x)} φ(Y^a_{t_n}(x) − T, Z_n(x)) dx`**, and `occJW`, the
  same with scale-dependent weights `w_n` (blueprint C.12.1 / [MC] Theorem 12.1, "weights `w_n`");
* `meanChar ν φ u = m(u) = ∫ φ(u, z) ν(dz)` and `charConst γ ℓ ν φ = c_φ = (2/ℓ) ∫ e^{γu} m(u) du`;
* `IsMarks` — the mark hypotheses (Z1) joint measurability, (Z2) `Z_n(x)` is `𝒢_{t_n}(B(x, R e^{-t_n}))`-measurable,
  (Z3) every `Z_n(x)` has law `ν`; `IsEnvelope` — the envelope (11.2) (`[0, ∞]` form, for `r = 1` and `r = p`);
* `driftExp δ a t g = E g(a + δt + B_t)` (`B` a standard Brownian motion): the law of the *free* drifted height;
* **S0, the free drifted one-point bound** `lintegral_alive_le`:
  `E[e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}] ≤ e^{−γa} E[e^{γ(a+δt+B_t)} f(a + δt + B_t)]` (the exact identity (11.7)
  `e^{dt} p^{Q}_t(a, z) = e^{γ(z−a)} p^δ_t(a, z)`, with the killing dropped), and its marked form
  `lintegral_alive_mark_le` (conditioning on `𝓕_t`: `Z_n(x)` is independent of `𝓕_{t_n}` with law `ν`);
* `tsum_driftExp_le` (Lemma 11.1 (a′) in `[0, ∞]` form: `Σ_n E g(a + δ(θ + nℓ) + B_{θ+nℓ}) ≤ C_G ∫ g` for `θ ≥ ℓ`),
  `driftExp_exp` (the Gaussian moment generating function).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (heatDens driftDens)
open MinkowskiContent.Filtration
open MinkowskiContent.Chaos (IsParam)

namespace MinkowskiContent.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵]

/-! ## Definitions (blueprint C.11.0) -/

/-- **The marked one-point variable** `e^{dt} 1{t < τ_a(x)} φ(Y^a_t(x) − T, Z(x))`. -/
def markVar (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t T : ℝ) (φ : ℝ → 𝒵 → ℝ) (Z : Rd d → Ω → 𝒵)
    (x : Rd d) (ω : Ω) : ℝ :=
  (alive P W Q a t x).indicator (fun ω => Real.exp (d * t) * φ (height P W Q a t x ω - T) (Z x ω)) ω

/-- **One generation of the sampled occupation**: `∫ w(x) e^{dt} 1{t < τ_a(x)} φ(Y^a_t(x) − T, Z(x)) dx`. -/
def markOcc (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t T : ℝ) (φ : ℝ → 𝒵 → ℝ) (Z : Rd d → Ω → 𝒵)
    (w : Rd d → ℝ) (ω : Ω) : ℝ :=
  ∫ x, w x * markVar P W Q a t T φ Z x ω

/-- **The sampled occupation with scale-dependent weights** `w_n`:
`e^{−γT} Σ_{n ≥ 0} e^{dt_n} ∫ w_n(x) 1{t_n < τ_a(x)} φ(Y^a_{t_n}(x) − T, Z_n(x)) dx`, `t_n = t₀ + nℓ`. -/
def occJW (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a t₀ ℓ T : ℝ) (φ : ℝ → 𝒵 → ℝ) (Z : ℕ → Rd d → Ω → 𝒵)
    (w : ℕ → Rd d → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(γ * T)) * ∑' n : ℕ, markOcc P W Q a (t₀ + n * ℓ) T φ (Z n) (w n) ω

/-- **`J_T`** of [MC] §11 / blueprint C.11.2:
`J_T = e^{−γT} Σ_{n ≥ 0} e^{dt_n} ∫ w(x) 1{t_n < τ_a(x)} φ(Y^a_{t_n}(x) − T, Z_n(x)) dx`, `t_n = t₀ + nℓ`. -/
def occJ (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a t₀ ℓ T : ℝ) (φ : ℝ → 𝒵 → ℝ) (Z : ℕ → Rd d → Ω → 𝒵)
    (w : Rd d → ℝ) (ω : Ω) : ℝ :=
  occJW P W γ Q a t₀ ℓ T φ Z (fun _ => w) ω

/-- The mean characteristic `m(u) = ∫ φ(u, z) ν(dz)`. -/
def meanChar (ν : Measure 𝒵) (φ : ℝ → 𝒵 → ℝ) (u : ℝ) : ℝ := ∫ z, φ u z ∂ν

/-- **The constant** `c_φ = (2/ℓ) ∫ e^{γu} m(u) du`. -/
def charConst (γ ℓ : ℝ) (ν : Measure 𝒵) (φ : ℝ → 𝒵 → ℝ) : ℝ :=
  2 / ℓ * ∫ u, Real.exp (γ * u) * meanChar ν φ u

/-- **The mark hypotheses** of blueprint C.11.2 on the grid `t_n = t₀ + nℓ`, radius `R`, law `ν`:
(Z1) `(x, ω) ↦ Z_n(x)(ω)` is measurable; (Z2) `Z_n(x)` is `𝒢_{t_n}(B(x, R e^{-t_n}))`-measurable (`𝒢` is complete, so
"a.e. measurable" is the same, `measurable_wnsSigma_of_ae_eq'`); (Z3) the law of `Z_n(x)` is `ν` for all `n, x`. -/
structure IsMarks (P : Measure Ω) (W : WN d → Ω → ℝ) (R t₀ ℓ : ℝ) (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵) :
    Prop where
  meas : ∀ n : ℕ, Measurable fun p : Rd d × Ω => Z n p.1 p.2
  loc : ∀ (n : ℕ) (x : Rd d), Measurable[wnsSigma P W (Metric.ball x (R * Real.exp (-(t₀ + n * ℓ))))
    (Real.exp (-(t₀ + n * ℓ)))] (Z n x)
  law : ∀ (n : ℕ) (x : Rd d), P.map (Z n x) = ν

/-- **The envelope (11.2)** (blueprint C.11.2): `φ` is jointly measurable and for every real `u`,
`∫ |φ(u, z)| ν(dz) ≤ A₁ e^{−γu − η|u|}` and `∫ |φ(u, z)|^p ν(dz) ≤ A_p e^{−γu − η|u|}`. -/
structure IsEnvelope (ν : Measure 𝒵) (φ : ℝ → 𝒵 → ℝ) (γ η p A₁ Ap : ℝ) : Prop where
  meas : Measurable (Function.uncurry φ)
  one : ∀ u, ∫⁻ z, ‖φ u z‖ₑ ∂ν ≤ ENNReal.ofReal (A₁ * Real.exp (-(γ * u) - η * |u|))
  pow : ∀ u, ∫⁻ z, ‖φ u z‖ₑ ^ p ∂ν ≤ ENNReal.ofReal (Ap * Real.exp (-(γ * u) - η * |u|))

/-- `E g(a + δt + B_t)`, `B` a standard Brownian motion (the canonical process of the Wiener law): the law of the free
drifted height `a + δt + B_t`. -/
def driftExp (δ a t : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, g (a + δ * t + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw

/-! ## Measurability -/

theorem measurable_markVar_uncurry (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {Z : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Z p.1 p.2) :
    Measurable fun p : Rd d × Ω => markVar P W Q a t T φ Z p.1 p.2 := by
  have e : (fun p : Rd d × Ω => markVar P W Q a t T φ Z p.1 p.2) =
      {p : Rd d × Ω | p.2 ∈ alive P W Q a t p.1}.indicator
        (fun p => Real.exp (d * t) * φ (height P W Q a t p.1 p.2 - T) (Z p.1 p.2)) := by
    funext p
    simp only [markVar, indicator, mem_ofPred_eq]
  rw [e]
  refine Measurable.indicator (measurable_const.mul ?_) (measurableSet_alive_uncurry Q a ht)
  exact hφ.comp (((measurable_height_uncurry Q a t).sub_const T).prodMk hZ)

theorem measurable_markVar (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {Z : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Z p.1 p.2)
    (x : Rd d) : Measurable (markVar P W Q a t T φ Z x) :=
  (measurable_markVar_uncurry Q a ht T hφ hZ).comp measurable_prodMk_left

theorem measurable_markOcc (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {Z : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Z p.1 p.2)
    {w : Rd d → ℝ} (hwm : Measurable w) : Measurable (markOcc P W Q a t T φ Z w) := by
  have h : StronglyMeasurable (Function.uncurry fun (x : Rd d) (ω : Ω) => w x * markVar P W Q a t T φ Z x ω) :=
    ((hwm.comp measurable_fst).mul (measurable_markVar_uncurry Q a ht T hφ hZ)).stronglyMeasurable
  exact h.integral_prod_left.measurable

theorem measurable_meanChar (ν : Measure 𝒵) [SFinite ν] {φ : ℝ → 𝒵 → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    Measurable (meanChar ν φ) :=
  (hφ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

omit [MeasurableSpace 𝒵] in
theorem markVar_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t T : ℝ) (φ : ℝ → 𝒵 → ℝ) (Z : Rd d → Ω → 𝒵)
    (x : Rd d) (ω : Ω) :
    markVar P W Q a t T φ Z x ω = (alive P W Q a t x).indicator (fun _ => (1 : ℝ)) ω *
      (Real.exp (d * t) * φ (height P W Q a t x ω - T) (Z x ω)) := by
  by_cases h : ω ∈ alive P W Q a t x <;> simp [markVar, h]

omit [MeasurableSpace 𝒵] in
/-- `‖e^{dt} 1 φ‖ₑ = 1{alive} e^{dt} ‖φ‖ₑ`. -/
theorem enorm_markVar (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t T : ℝ) (φ : ℝ → 𝒵 → ℝ) (Z : Rd d → Ω → 𝒵)
    (x : Rd d) (ω : Ω) :
    ‖markVar P W Q a t T φ Z x ω‖ₑ = (alive P W Q a t x).indicator
      (fun ω => ENNReal.ofReal (Real.exp (d * t)) * ‖φ (height P W Q a t x ω - T) (Z x ω)‖ₑ) ω := by
  by_cases h : ω ∈ alive P W Q a t x
  · simp only [markVar, indicator_of_mem h, enorm_mul]
    rw [Real.enorm_of_nonneg (Real.exp_pos _).le]
  · simp [markVar, h]

/-! ## Independence of the marks from the past -/

theorem measurable_of_wnsSigma {S : Set (Rd d)} {b : ℝ} {Zx : Ω → 𝒵} (hZ : Measurable[wnsSigma P W S b] Zx) :
    Measurable Zx :=
  hZ.mono (HigherDimLQGMetric.wnsComplete_le _ P) le_rfl

/-- A mark measurable for the fine noise of scales `< e^{-t}` (in any region) is independent of `𝓕_t`. -/
theorem indep_filt_comap_of_wnsSigma (hW : IsWhiteNoise P W) {S : Set (Rd d)} {t : ℝ} {Zx : Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] Zx) :
    Indep (filt P W t) (MeasurableSpace.comap Zx inferInstance) P := by
  have h1 : MeasurableSpace.comap Zx inferInstance ≤ MinkowskiContent.Field.fineSigma P W t :=
    hZ.comap_le.trans (MinkowskiContent.Field.wnsSigma_mono (subset_univ S) _)
  exact indep_of_indep_of_le_right (MinkowskiContent.Field.indep_fineSigma_filt hW t).symm h1

/-- The complete σ-algebras `𝒢(S, b)`: an `mΩ`-measurable map a.e. equal to a `𝒢(S, b)`-measurable one is
`𝒢(S, b)`-measurable (so (Z2) may be checked a.e.). -/
theorem measurable_wnsSigma_of_ae_eq' {S : Set (Rd d)} {b : ℝ} {Zx Zx' : Ω → 𝒵} (hZ : Measurable Zx)
    (hZ' : Measurable[wnsSigma P W S b] Zx') (hZZ' : Zx =ᵐ[P] Zx') : Measurable[wnsSigma P W S b] Zx := by
  intro B hB
  obtain ⟨-, C, hC, hBC⟩ := hZ' hB
  exact ⟨hZ hB, C, hC, (hZZ'.preimage B).trans hBC⟩

/-! ## The free drifted height -/

theorem measurable_driftDens (δ t a : ℝ) : Measurable (driftDens δ t a) :=
  (MinkowskiContent.Killed.measurable_heatDens t).comp ((measurable_id.sub_const _).sub_const _)

theorem driftExp_eq_lintegral {δ a t : ℝ} (ht : 0 < t) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    driftExp δ a t g = ∫⁻ z, ENNReal.ofReal (driftDens δ t a z) * g z := by
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  rw [driftExp, MinkowskiContent.Killed.lintegral_add_eval_realWienerLaw ht' (a + δ * t) hg,
    Real.coe_toNNReal _ ht.le]
  refine lintegral_congr fun z => ?_
  rw [driftDens, show z - a - δ * t = z - (a + δ * t) by ring]

theorem driftExp_zero (δ a : ℝ) (g : ℝ → ℝ≥0∞) : driftExp δ a 0 g = g a := by
  rw [driftExp]
  have h : ∫⁻ w, g (a + δ * 0 + w (0 : ℝ).toNNReal) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ _w, g a ∂BouRabeeGwynne.realWienerLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with _w hw
    simp [hw]
  rw [h, lintegral_const, measure_univ, mul_one]

theorem driftExp_le (δ a t : ℝ) {g : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ z, g z ≤ M) : driftExp δ a t g ≤ M := by
  calc driftExp δ a t g ≤ ∫⁻ _w, M ∂BouRabeeGwynne.realWienerLaw := lintegral_mono fun _ => hM _
    _ = M := by rw [lintegral_const, measure_univ, mul_one]

theorem driftExp_mono (δ a t : ℝ) {g g' : ℝ → ℝ≥0∞} (hgg' : ∀ z, g z ≤ g' z) :
    driftExp δ a t g ≤ driftExp δ a t g' :=
  lintegral_mono fun _ => hgg' _

theorem driftExp_const_mul (δ a t : ℝ) (c : ℝ≥0∞) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    driftExp δ a t (fun z => c * g z) = c * driftExp δ a t g := by
  rw [driftExp, driftExp, lintegral_const_mul]
  exact hg.comp ((measurable_const.add measurable_const).add (continuous_eval_const _).measurable)

/-- **The Gaussian moment generating function**: `E e^{λ(a + δt + B_t)} = e^{λ(a+δt) + λ²t/2}` (`t ≥ 0`). -/
theorem driftExp_exp (δ a : ℝ) {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    driftExp δ a t (fun z => ENNReal.ofReal (Real.exp (lam * z))) =
      ENNReal.ofReal (Real.exp (lam * (a + δ * t) + lam ^ 2 * t / 2)) := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [driftExp_zero]
    simp
  · rw [driftExp_eq_lintegral (g := fun z => ENNReal.ofReal (Real.exp (lam * z))) hpos
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal]
    have hi := MinkowskiContent.Killed.integrable_heatDens_mul_exp hpos lam (a + δ * t)
    have e : (fun z => ENNReal.ofReal (driftDens δ t a z) * ENNReal.ofReal (Real.exp (lam * z))) =
        fun z => ENNReal.ofReal (heatDens t (z - (a + δ * t)) * Real.exp (lam * z)) := by
      funext z
      rw [← ENNReal.ofReal_mul (MinkowskiContent.Killed.driftDens_nonneg _ _ _ _), driftDens,
        show z - a - δ * t = z - (a + δ * t) by ring]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z =>
      mul_nonneg (MinkowskiContent.Killed.heatDens_nonneg _ _) (Real.exp_pos _).le),
      MinkowskiContent.Killed.integral_heatDens_mul_exp hpos]

/-- The constant `C_G = √2 e^{δ²ℓ/2}/(ℓδ)` of Lemma 11.1 (a′). -/
def greenConst (δ ℓ : ℝ) : ℝ := √2 * Real.exp (δ ^ 2 * ℓ / 2) / (ℓ * δ)

theorem greenConst_nonneg {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) : 0 ≤ greenConst δ ℓ := by
  unfold greenConst; positivity

/-- **Lemma 11.1 (a′), `[0, ∞]` form** for the free drifted height: for `θ ≥ ℓ` and Borel `g ≥ 0`,
`Σ_n E g(a + δ(θ+nℓ) + B_{θ+nℓ}) ≤ C_G ∫ g`. -/
theorem tsum_driftExp_le {δ ℓ θ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) (a : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∑' n : ℕ, driftExp δ a (θ + n * ℓ) g ≤ ENNReal.ofReal (greenConst δ ℓ) * ∫⁻ z, g z := by
  have hpos : ∀ n : ℕ, 0 < θ + n * ℓ := fun n => by
    have : (0 : ℝ) ≤ n * ℓ := by positivity
    linarith
  simp_rw [driftExp_eq_lintegral (hpos _) hg]
  rw [← lintegral_tsum (f := fun (n : ℕ) z => ENNReal.ofReal (driftDens δ (θ + n * ℓ) a z) * g z)
    fun n => (measurable_driftDens _ _ _).ennreal_ofReal.aemeasurable.mul hg.aemeasurable,
    ← lintegral_const_mul _ hg]
  refine lintegral_mono fun z => ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul' ?_ le_rfl
  have h := MinkowskiContent.Killed.summable_and_tsum_driftDens_le hδ hℓ hθ a z
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => MinkowskiContent.Killed.driftDens_nonneg _ _ _ _) h.1]
  exact ENNReal.ofReal_le_ofReal h.2

/-! ## S0: the free drifted one-point bound -/

/-- The exact identity behind (11.7): `e^{dt} p_t(z − a − Qt) = e^{−γa} e^{γz} p^δ_t(a, z)` (`t > 0`). -/
theorem exp_mul_heatDens_eq {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {t : ℝ} (ht : 0 < t) (a z : ℝ) :
    Real.exp (d * t) * heatDens t (z - (a + Q * t)) =
      Real.exp (-(γ * a)) * (Real.exp (γ * z) * driftDens δ t a z) := by
  have h := MinkowskiContent.Killed.heatDens_mul_exp_eq ht γ (a + δ * t) z
  have hd : (d : ℝ) = γ * δ + γ ^ 2 / 2 := by have := hp.hd; rw [hp.Q_eq] at this; linarith
  have e1 : a + δ * t + γ * t = a + Q * t := by rw [hp.Q_eq]; ring
  rw [e1] at h
  rw [driftDens, show z - a - δ * t = z - (a + δ * t) by ring,
    show Real.exp (-(γ * a)) * (Real.exp (γ * z) * heatDens t (z - (a + δ * t))) =
      Real.exp (-(γ * a)) * (heatDens t (z - (a + δ * t)) * Real.exp (γ * z)) by ring, h, ← mul_assoc,
    ← Real.exp_add, hd]
  congr 2
  ring

/-- **S0** (blueprint C.11.2; the exact identity (11.7) with the killing dropped): for `a > 0`, `t ≥ 0` and Borel
`f ≥ 0`, `E[e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}] ≤ e^{−γa} E[e^{γ(a+δt+B_t)} f(a + δt + B_t)]`. -/
theorem lintegral_alive_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : Rd d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * f (height P W Q a t x ω)) ω ∂P ≤
      ENNReal.ofReal (Real.exp (-(γ * a))) * driftExp δ a t (fun z => ENNReal.ofReal (Real.exp (γ * z)) * f z) := by
  rw [lintegral_alive_eq hW Q ha ht x hf, killedOp]
  have h1 : ∫⁻ w in survPath a Q t.toNNReal, f (a + Q * t + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw ≤
      ∫⁻ w, f (a + Q * t + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw := setLIntegral_le_lintegral _ _
  refine (mul_le_mul' le_rfl h1).trans ?_
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have h2 : ∫⁻ w, f (a + Q * 0 + w (0 : ℝ).toNNReal) ∂BouRabeeGwynne.realWienerLaw = f a := by
      have := driftExp_zero Q a f
      rwa [driftExp] at this
    rw [h2, driftExp_zero, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  · have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 hpos
    have hexpm : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (γ * z)) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
    rw [MinkowskiContent.Killed.lintegral_add_eval_realWienerLaw ht' (a + Q * t) hf, Real.coe_toNNReal _ hpos.le,
      driftExp_eq_lintegral (g := fun z => ENNReal.ofReal (Real.exp (γ * z)) * f z) hpos (hexpm.mul hf),
      ← lintegral_const_mul, ← lintegral_const_mul]
    · refine le_of_eq (lintegral_congr fun z => ?_)
      have e2 := exp_mul_heatDens_eq hp hpos a z
      calc ENNReal.ofReal (Real.exp (d * t)) * (ENNReal.ofReal (heatDens t (z - (a + Q * t))) * f z)
          = ENNReal.ofReal (Real.exp (d * t) * heatDens t (z - (a + Q * t))) * f z := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
        _ = ENNReal.ofReal (Real.exp (-(γ * a)) * (Real.exp (γ * z) * driftDens δ t a z)) * f z := by rw [e2]
        _ = ENNReal.ofReal (Real.exp (-(γ * a))) *
            (ENNReal.ofReal (driftDens δ t a z) * (ENNReal.ofReal (Real.exp (γ * z)) * f z)) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
    · exact (measurable_driftDens _ _ _).ennreal_ofReal.mul (hexpm.mul hf)
    · exact ((MinkowskiContent.Killed.measurable_heatDens _).comp (measurable_id.sub_const _)).ennreal_ofReal.mul hf

end MinkowskiContent.Occupation
