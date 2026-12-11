import MinkowskiContent.Occupation.Theorem
import MinkowskiContent.Profile.Constant
import MinkowskiContent.Profile.Moments
import MinkowskiContent.Profile.Window
import MinkowskiContent.Chaos.Barrier

/-!
# Occupation with the coarse profile: definitions and one-point tools (blueprint C §C.12.1; packet MC-6)

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §12, Theorem 12.1 and its proof; blueprint `blueprint/C.md`
**C.12.1** (Steps 0–7). Packet MC-6 (blueprint packet P-C6), built on MC-4 (`MinkowskiContent.Occupation`, Theorem 11.2)
and MC-5 (`MinkowskiContent.Profile`: profiles, windows, (P3) tilt, (P4) moments, (G*3)–(G*4)).

Notation: `Y^a_t(x) = height P W Q a t x = a + Qt − X_t(x)`, `g_{t,x} = prof P W ρ t x`, the window
`g^{[L]}_{t,x} = winProf P W ρ L t x`, `B_L(t,x) = winIncr P W L t x`, the grid `t_n = t₀ + nℓ`.

* `profOcc` — **the profile occupation** `e^{−γT} Σ_n e^{dt_n} ∫ w_n(x) φ(Y^a_{t_n}(x) − T, g_{t_n,x}, Z_n(x)) dx` (no killing
  indicators, as in [MC] Theorem 12.1 and B-OCC; on `E_a(K)` every point of `K` is alive);
* `absGen`, `difGen` — one generation in `[0, ∞]`: `∫ e^{dt}|v||φ(Y − T, g, Z)| dx` and the omitted past
  `∫ e^{dt}|v||φ(Y − T, g, Z) − φ(Y − T, g^{[L]}, Z)| dx`;
* `winMk` — **the window marks** `((B_L(s_n + L, x), g^{[L]}_{s_n+L,x}), Z_{n+m}(x))`, `L = mℓ` (C.12.1 Step 3);
* `psiW` — **the window characteristic** `ψ_L(v, ((β, g), z)) = e^{dL} φ(v + QL − β, g, z)`;
* `lintegral_freeze_prof` — conditioning on `𝓕_t` freezes a mark of the fine noise (C.11.2 S0);
* `lintegral_drift_eq` — `E G(a + δt − X_t(x)) = E G(a + δt + B_t)` (`driftExp`);
* `lintegral_tilt_cs_le` — **the tilt (P3) by `γ` plus Cauchy–Schwarz**:
  `E[e^{dt} e^{−γ(Y−T)−η|Y−T|} H(g, g^{[L]})] ≤ e^{γ(T−a)} (E H(g + γm_t, g^{[L]} + γm_L)²)^{1/2} κ_t(T)^{1/2}`,
  `κ_t(T) = occKappa δ a (2η) t T = E e^{−2η|a + δt + B_t − T|}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Filtration (height incrPath)
open MinkowskiContent.Chaos (IsParam)
open MinkowskiContent.Profile (PBall prof winProf winIncr meanTC)
open MinkowskiContent.Occupation (driftExp occKappa)

namespace MinkowskiContent.CoarseOcc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-! ## Definitions -/

/-- **The profile occupation** ([MC] Theorem 12.1; blueprint C.12.1) with scale-dependent weights `ws`:
`e^{−γT} Σ_n e^{d t_n} ∫ ws_n(x) φ(Y^a_{t_n}(x) − T, g_{t_n,x}, Z_n(x)) dx`, `t_n = t₀ + nℓ`. -/
def profOcc (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a ρ t₀ ℓ T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Z : ℕ → Rd d → Ω → 𝒵) (ws : ℕ → Rd d → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(γ * T)) * ∑' n : ℕ, Real.exp (d * (t₀ + n * ℓ)) *
    ∫ x, ws n x * φ (height P W Q a (t₀ + n * ℓ) x ω - T) (prof P W ρ (t₀ + n * ℓ) x ω) (Z n x ω)

/-- One generation in `[0, ∞]`: `∫ e^{dt} |v(x)| |φ(Y^a_t(x) − T, g_{t,x}, Z(x))| dx`. -/
def absGen (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a ρ t T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Zx : Rd d → Ω → 𝒵) (v : Rd d → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (d * t) * |v x| *
    |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω)|)

/-- One generation of **the omitted past** in `[0, ∞]`:
`∫ e^{dt} |v(x)| |φ(Y − T, g_{t,x}, Z(x)) − φ(Y − T, g^{[L]}_{t,x}, Z(x))| dx`. -/
def difGen (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a ρ L t T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Zx : Rd d → Ω → 𝒵) (v : Rd d → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (d * t) * |v x| *
    |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω) -
      φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx x ω)|)

/-- **The window marks** (blueprint C.12.1 Step 3, C.12.M (M4)) at generation `n` of the grid `s_n = t₀ + nℓ`, window
`L = mℓ`: `((B_L(s_n + L, x), g^{[L]}_{s_n + L, x}), Z_{n+m}(x))`. -/
def winMk (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ t₀ ℓ : ℝ) (m : ℕ) (Z : ℕ → Rd d → Ω → 𝒵) (n : ℕ) (x : Rd d)
    (ω : Ω) : (ℝ × C(PBall d ρ, ℝ)) × 𝒵 :=
  ((winIncr P W (m * ℓ) (t₀ + n * ℓ + m * ℓ) x ω, winProf P W ρ (m * ℓ) (t₀ + n * ℓ + m * ℓ) x ω), Z (n + m) x ω)

/-- **The window characteristic** `ψ_L(v, ((β, g), z)) = e^{dL} φ(v + QL − β, g, z)` (blueprint C.12.1 Step 3). -/
def psiW (d : ℕ) (Q L : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ) (v : ℝ) (q : (ℝ × C(PBall d ρ, ℝ)) × 𝒵) : ℝ :=
  Real.exp (d * L) * φ (v + Q * L - q.1.1) q.1.2 q.2

/-! ## Elementary facts -/

theorem grid_add (t₀ ℓ : ℝ) (k m : ℕ) : t₀ + ((k + m : ℕ) : ℝ) * ℓ = t₀ + k * ℓ + m * ℓ := by
  push_cast; ring

/-- `e^{dt} e^{−γ(Y − T)} = e^{γ(T − a)} e^{γX − γ²t/2}` for `Y = a + Qt − X` (`γQ = d + γ²/2`). -/
theorem exp_height_eq {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a t T X : ℝ) :
    d * t - γ * ((a + Q * t - X) - T) = γ * (T - a) + (γ * X - γ ^ 2 * t / 2) := by
  have hd : (d : ℝ) = γ * Q - γ ^ 2 / 2 := by have := hp.hd; linarith
  rw [hd]; ring

theorem measurable_pval_uncurry {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) (Q a t T : ℝ)
    {Zx : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) :
    Measurable fun p : Rd d × Ω => φ (height P W Q a t p.1 p.2 - T) (prof P W ρ t p.1 p.2) (Zx p.1 p.2) :=
  hφ.comp (((MinkowskiContent.Filtration.measurable_height_uncurry Q a t).sub_const T).prodMk
    ((MinkowskiContent.Profile.measurable_prof_uncurry ρ t).prodMk hZ))

theorem measurable_wval_uncurry {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) (Q a L t T : ℝ)
    {Zx : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) :
    Measurable fun p : Rd d × Ω => φ (height P W Q a t p.1 p.2 - T) (winProf P W ρ L t p.1 p.2) (Zx p.1 p.2) :=
  hφ.comp (((MinkowskiContent.Filtration.measurable_height_uncurry Q a t).sub_const T).prodMk
    ((MinkowskiContent.Profile.measurable_winProf_uncurry ρ L t).prodMk hZ))

theorem measurable_absGen {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) (Q a t T : ℝ)
    {Zx : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) {v : Rd d → ℝ} (hv : Measurable v) :
    Measurable (absGen P W Q a ρ t T φ Zx v) := by
  have h : Measurable fun p : Rd d × Ω => ENNReal.ofReal (Real.exp (d * t) * |v p.1| *
      |φ (height P W Q a t p.1 p.2 - T) (prof P W ρ t p.1 p.2) (Zx p.1 p.2)|) :=
    ((measurable_const.mul (hv.comp measurable_fst).abs).mul
      (measurable_pval_uncurry hφ Q a t T hZ).abs).ennreal_ofReal
  exact h.lintegral_prod_left'

theorem measurable_difGen {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) (Q a L t T : ℝ)
    {Zx : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) {v : Rd d → ℝ} (hv : Measurable v) :
    Measurable (difGen P W Q a ρ L t T φ Zx v) := by
  have h : Measurable fun p : Rd d × Ω => ENNReal.ofReal (Real.exp (d * t) * |v p.1| *
      |φ (height P W Q a t p.1 p.2 - T) (prof P W ρ t p.1 p.2) (Zx p.1 p.2) -
        φ (height P W Q a t p.1 p.2 - T) (winProf P W ρ L t p.1 p.2) (Zx p.1 p.2)|) :=
    ((measurable_const.mul (hv.comp measurable_fst).abs).mul
      ((measurable_pval_uncurry hφ Q a t T hZ).sub (measurable_wval_uncurry hφ Q a L t T hZ)).abs).ennreal_ofReal
  exact h.lintegral_prod_left'

/-- `∫⁻ ω, ∫⁻ x, ofReal(e^{dt}|v(x)| F(x, ω)) = ∫⁻ x, ofReal |v(x)| ∫⁻ ω, ofReal(e^{dt} F(x, ω))` (Tonelli). -/
theorem lintegral_lintegral_ofReal_mul [SFinite P] {t : ℝ} {v : Rd d → ℝ} (hv : Measurable v) {F : Rd d → Ω → ℝ}
    (hF : Measurable fun p : Rd d × Ω => F p.1 p.2) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (Real.exp (d * t) * |v x| * F x ω)) ∂P =
      ∫⁻ x, ENNReal.ofReal |v x| * ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) * F x ω) ∂P := by
  have hm : Measurable fun p : Ω × Rd d => ENNReal.ofReal (Real.exp (d * t) * |v p.2| * F p.2 p.1) :=
    ((measurable_const.mul (hv.comp measurable_snd).abs).mul (hF.comp measurable_swap)).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hmx : Measurable fun ω => ENNReal.ofReal (Real.exp (d * t) * F x ω) :=
    ((hF.comp measurable_prodMk_left).const_mul _).ennreal_ofReal
  rw [← lintegral_const_mul _ hmx]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

/-! ## Freezing the marks (blueprint C.11.2 S0) -/

/-- **Freezing a mark of the fine noise**: if `Zx` is measurable for the noise of scales `< e^{-t}`, then
`E Ψ((X_t(x), g_{t,x}, g^{[L]}_{t,x}), Zx) = E ∫ Ψ((X_t(x), g_{t,x}, g^{[L]}_{t,x}), z) P_{Zx}(dz)`. -/
theorem lintegral_freeze_prof (hW : IsWhiteNoise P W) (ρ : ℝ) {t L : ℝ} (hL : 0 ≤ L) (x : Rd d)
    {S : Set (Rd d)} {Zx : Ω → 𝒵} (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] Zx)
    {Ψ : (ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ ((bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω), Zx ω) ∂P =
      ∫⁻ ω, ∫⁻ z, Ψ ((bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω), z) ∂(P.map Zx) ∂P := by
  have := hW.isProbabilityMeasure
  have hVf : Measurable[filt P W t] fun ω =>
      (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) := by
    refine Measurable.prodMk (m := filt P W t) (MinkowskiContent.Field.measurable_bandField_filt hW le_rfl x) ?_
    exact Measurable.prodMk (m := filt P W t) (MinkowskiContent.Profile.measurable_prof_filt hW ρ le_rfl x)
      (MinkowskiContent.Profile.measurable_winPair_filt hW ρ hL le_rfl x).snd
  have hV : Measurable fun ω => (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) :=
    hVf.mono (MinkowskiContent.Field.filt_le t) le_rfl
  have hind := MinkowskiContent.Occupation.indep_filt_comap_of_wnsSigma hW hZ
  have hVZ : IndepFun (fun ω => (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω)) Zx P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hVf.comap_le
  exact MinkowskiContent.Filtration.lintegral_freeze hV (MinkowskiContent.Occupation.measurable_of_wnsSigma hZ)
    hVZ hΨ

/-! ## The drifted height under the tilt -/

/-- `E G(a + δt − X_t(x)) = E G(a + δt + B_t)` (`t ≥ 0`): `−X_t(x)` has the law of `B_t` (MC-2's F1 at `s = 0`). -/
theorem lintegral_drift_eq (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (δ a : ℝ) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, G (a + δ * t - bandField P W t x ω) ∂P = driftExp δ a t G := by
  have hm : Measurable fun w : C(ℝ≥0, ℝ) => G (a + δ * t + w t.toNNReal) :=
    hG.comp (measurable_const.add (continuous_eval_const _).measurable)
  rw [driftExp, ← MinkowskiContent.Filtration.map_neg_incrPath hW le_rfl x,
    lintegral_map hm (MinkowskiContent.Filtration.measurable_neg_incrPath 0 x)]
  refine lintegral_congr fun ω => ?_
  rw [ContinuousMap.neg_apply, MinkowskiContent.Filtration.incrPath_apply, Real.coe_toNNReal _ ht, zero_add,
    ConformalDimension.Chaos.bandField_of_nonpos le_rfl, sub_zero, ← sub_eq_add_neg]

/-! ## The tilt by `γ` and Cauchy–Schwarz -/

/-- **The tilt (P3) by `γ` plus Cauchy–Schwarz** (blueprint C.12.1 Steps 1–2): for `0 ≤ L ≤ t` and a
measurable `H ≥ 0` of the profile pair,
`E[e^{dt} e^{−γ(Y−T) − η|Y−T|} H(g, g^{[L]})] ≤ e^{γ(T−a)} (E H(g + γm_t, g^{[L]} + γm_L)²)^{1/2} κ_t(T)^{1/2}`,
`κ_t(T) = occKappa δ a (2η) t T` (any real `η`). -/
theorem lintegral_tilt_cs_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (ρ : ℝ) {t L : ℝ}
    (hL : 0 ≤ L) (hLt : L ≤ t) (x : Rd d) (a T η : ℝ)
    {H : C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
        Real.exp (-(γ * (height P W Q a t x ω - T)) - η * |height P W Q a t x ω - T|)) *
        H (prof P W ρ t x ω, winProf P W ρ L t x ω) ∂P ≤
      ENNReal.ofReal (Real.exp (γ * (T - a))) *
        ((∫⁻ ω, H (prof P W ρ t x ω + γ • meanTC ρ t, winProf P W ρ L t x ω + γ • meanTC ρ L) ^ (2 : ℝ) ∂P) ^
          (1 / 2 : ℝ) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) := by
  have ht : 0 ≤ t := hL.trans hLt
  set Ψ : ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (-(η * |a + Q * t - q.1 - T|))) * H (q.2.1, q.2.2) with hΨdef
  have hΨ : Measurable Ψ :=
    (Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.sub measurable_fst).sub_const T).abs).neg)
      ).ennreal_ofReal.mul (hH.comp (measurable_snd.fst.prodMk measurable_snd.snd))
  -- the pointwise exponent identity
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (d * t) *
      Real.exp (-(γ * (height P W Q a t x ω - T)) - η * |height P W Q a t x ω - T|)) *
        H (prof P W ρ t x ω, winProf P W ρ L t x ω) =
      ENNReal.ofReal (Real.exp (γ * (T - a))) *
        (Ψ (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) *
          ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2))) := by
    intro ω
    simp only [hΨdef, height]
    have e : ENNReal.ofReal (Real.exp (d * t) * Real.exp (-(γ * (a + Q * t - bandField P W t x ω - T)) -
        η * |a + Q * t - bandField P W t x ω - T|)) =
        ENNReal.ofReal (Real.exp (γ * (T - a))) *
          ENNReal.ofReal (Real.exp (-(η * |a + Q * t - bandField P W t x ω - T|))) *
          ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      have := exp_height_eq hp a t T (bandField P W t x ω)
      linarith
    rw [e]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ?_
  rw [MinkowskiContent.Profile.lintegral_mul_tilt_prof hW ρ hL hLt x γ hΨ]
  -- the drifted height after the tilt
  have hQ : ∀ X : ℝ, a + Q * t - (X + γ * t) - T = a + δ * t - X - T := fun X => by rw [hp.Q_eq]; ring
  simp only [hΨdef, hQ]
  set f : Ω → ℝ≥0∞ := fun ω =>
    H (prof P W ρ t x ω + γ • meanTC ρ t, winProf P W ρ L t x ω + γ • meanTC ρ L) with hf
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(η * |a + δ * t - bandField P W t x ω - T|))) with hg
  have hfm : Measurable f := hH.comp
    ((((continuous_id.add continuous_const : Continuous fun g : C(PBall d ρ, ℝ) => g + γ • meanTC ρ t)).measurable.comp
      (MinkowskiContent.Profile.measurable_prof ρ t x)).prodMk
      (((continuous_id.add continuous_const : Continuous fun g : C(PBall d ρ, ℝ) => g + γ • meanTC ρ L)).measurable.comp
        (MinkowskiContent.Profile.measurable_winProf ρ L t x)))
  have hgm : Measurable g :=
    (Real.measurable_exp.comp ((measurable_const.mul (((measurable_const.sub
      (MinkowskiContent.Field.measurable_bandField t x)).sub_const T).abs)).neg)).ennreal_ofReal
  have e1 : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(η * |a + δ * t - bandField P W t x ω - T|))) *
      H (prof P W ρ t x ω + γ • meanTC ρ t, winProf P W ρ L t x ω + γ • meanTC ρ L) ∂P) =
      ∫⁻ ω, (f * g) ω ∂P := lintegral_congr fun ω => by simp only [Pi.mul_apply, hf, hg]; ring
  rw [e1]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hfm.aemeasurable
    hgm.aemeasurable).trans (le_of_eq ?_)
  congr 2
  -- `∫ g² = κ`
  have e2 : ∀ ω, g ω ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (-(2 * η * |a + δ * t - bandField P W t x ω - T|))) := by
    intro ω
    rw [hg, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), Real.rpow_two, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  simp_rw [e2]
  have hG : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-(2 * η * |y - T|))) :=
    (Real.measurable_exp.comp ((measurable_const.mul (measurable_id.sub_const T).abs).neg)).ennreal_ofReal
  exact lintegral_drift_eq hW ht x δ a (G := fun y => ENNReal.ofReal (Real.exp (-(2 * η * |y - T|)))) hG

end MinkowskiContent.CoarseOcc
