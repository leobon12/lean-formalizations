import MinkowskiContent.Filtration.Kernel
import MinkowskiContent.Filtration.Decorrelation
import MinkowskiContent.Killed.Sampled

/-!
# The killed harmonic martingale `H^a_t(w)`: martingale property and `L²` bound (blueprint C.10.1 (i), (ii))

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §10, Lemma 10.1; blueprint `blueprint/C.md` **C.10.1** (grid
form, discrete time, no Itô calculus). Packet MC-3, built on packets MC-1a (`MinkowskiContent.Killed`: K2 (a), H, G1,
G3, Lemma 11.1 (a)) and MC-2 (`MinkowskiContent.Filtration`: F4, F5).

Notation: `X_t(x) = bandField P W t x` (ConformalDimension's band field), `𝓕_t = filt P W t` (MA-1),
`Y^a_t(x) = a + Qt − X_t(x)`, and
`H^a_t(w) = occ P W Q a t (harmonicH γ δ) w = ∫ w(x) e^{dt} h_δ(Y^a_t(x)) 1{t < τ_a(x)} dx` (MC-2).
Standing parameters (`IsParam d γ δ Q`): `γ > 0`, `δ > 0`, `Q = γ + δ`, `γQ = d + γ²/2` (the paper's `Q = d/γ + γ/2`,
`δ = Q − γ` for `0 < γ < √(2d)`, `isParam_of`).

* `isParam_of`, `IsParam.sqrt_lt` (`√(2d) < Q`), `IsParam.sq_sub` (`Q² − 2d = δ²`).
* Pointwise facts: `stepVar_harmonicH_nonneg`, `abs_stepVar_harmonicH_le`, `abs_occ_harmonicH_le`
  (`|H^a_t(w)| ≤ e^{dt}(2δ)⁻¹ ‖w‖₁`), `abs_occ_le_occ_abs` (`|H^a_t(w)| ≤ H^a_t(|w|)`), `occ_harmonicH_zero`
  (`H^a_0(w) = h_δ(a) ∫ w`).
* **C.10.1 (i)** `martingale_occ_harmonicH`: along every monotone sequence `s_n ≥ 0`, `(H^a_{s_n}(w))_n` is a martingale
  for the filtration `gridFilt P W hs = (𝓕_{s_n})_n`; `integral_occ_harmonicH` (`E H^a_t(w) = h_δ(a) ∫ w`),
  `integral_abs_occ_harmonicH_le` (`E|H^a_t(w)| ≤ h_δ(a) ‖w‖₁`).
* Orthogonal increments `integral_sq_occ_sub_eq`: `E(H_t − H_s)² = E H_t² − E H_s²` (`0 ≤ s ≤ t`).
* **C.10.1 (ii)** `integral_sq_occ_harmonicH_le`: for every `t ≥ 0`,
  `E H^a_t(w)² ≤ (h_δ(a) ∫ w)² + harmL2Const d γ δ a · C_w ‖w‖₁` (`|w| ≤ C_w`, `w ∈ L¹`), uniformly in `t` (stronger than
  the blueprint's grid-wise bound). Proof: increments over the integer grid (F5 (b)), the kernel form of `P_t h_δ²`
  (K2 (a)), Lemma 11.1 (a) (`ℓ = 1`), G1 and `h_δ(z) ≤ e^{−γz}/(2δ)`; then monotonicity of `t ↦ E H_t²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (harmonicH)
open MinkowskiContent.Filtration

namespace MinkowskiContent.Chaos

/-! ## Parameters -/

/-- **The standing parameters of §10** (subcritical case): `γ > 0`, `δ > 0`, `Q = γ + δ`, `γQ = d + γ²/2`. For
`0 < γ < √(2d)` the paper's `Q = d/γ + γ/2`, `δ = Q − γ` qualify (`isParam_of`). -/
structure IsParam (d : ℕ) (γ δ Q : ℝ) : Prop where
  γ_pos : 0 < γ
  δ_pos : 0 < δ
  Q_eq : Q = γ + δ
  hd : γ * Q = d + γ ^ 2 / 2

/-- The paper's parameters `Q = d/γ + γ/2`, `δ = d/γ − γ/2` for `0 < γ`, `γ² < 2d`. -/
theorem isParam_of {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * d) :
    IsParam d γ (d / γ - γ / 2) (d / γ + γ / 2) := by
  refine ⟨hγ, ?_, by ring, ?_⟩
  · have h1 : γ / 2 < d / γ := by
      rw [div_lt_div_iff₀ (by norm_num) hγ]
      nlinarith
    linarith
  · field_simp

namespace IsParam

variable {d : ℕ} {γ δ Q : ℝ}

theorem sq_sub (hp : IsParam d γ δ Q) : Q ^ 2 - 2 * d = δ ^ 2 :=
  MinkowskiContent.Killed.sq_sub_two_mul_eq hp.Q_eq hp.hd

theorem Q_pos (hp : IsParam d γ δ Q) : 0 < Q := by
  rw [hp.Q_eq]; linarith [hp.γ_pos, hp.δ_pos]

/-- `√(2d) < Q` (subcriticality). -/
theorem sqrt_lt (hp : IsParam d γ δ Q) : √(2 * d) < Q := by
  rw [Real.sqrt_lt' hp.Q_pos]
  have := hp.sq_sub
  have := hp.δ_pos
  nlinarith

end IsParam

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Pointwise facts -/

theorem stepVar_harmonicH_eq_pos (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (γ δ : ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W Q a t (harmonicH γ δ) x ω = stepVar P W Q a t (harmonicHPos γ δ) x ω :=
  stepVar_congr_pos Q a ht (fun _ hy => (harmonicHPos_eq hy).symm) x ω

/-- `V^t_x = e^{dt} h_δ(Y^a_t(x)) 1{t < τ_a(x)} ≥ 0`. -/
theorem stepVar_harmonicH_nonneg (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d)
    (ω : Ω) : 0 ≤ stepVar P W Q a t (harmonicH γ δ) x ω := by
  by_cases h : ω ∈ alive P W Q a t x
  · rw [stepVar, indicator_of_mem h]
    exact mul_nonneg (Real.exp_pos _).le
      (MinkowskiContent.Killed.harmonicH_nonneg γ hδ (h t ⟨ht, le_rfl⟩).le)
  · rw [stepVar, indicator_of_notMem h]

theorem abs_stepVar_harmonicH_le {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : Rd d) (ω : Ω) : |stepVar P W Q a t (harmonicH γ δ) x ω| ≤ Real.exp (d * t) * (1 / (2 * δ)) := by
  rw [stepVar_harmonicH_eq_pos Q a ht]
  exact abs_stepVar_le Q a t (abs_harmonicHPos_le hγ hδ) x ω

theorem measurable_stepVar_harmonicH_left (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (γ δ : ℝ) (ω : Ω) :
    Measurable fun x : Rd d => stepVar P W Q a t (harmonicH γ δ) x ω :=
  (measurable_stepVar_uncurry Q a ht (MinkowskiContent.Killed.measurable_harmonicH γ δ)).comp
    (measurable_id.prodMk measurable_const)

theorem integrable_mul_stepVar_harmonicH {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    Integrable fun x => w x * stepVar P W Q a t (harmonicH γ δ) x ω :=
  hw.mul_bdd (c := Real.exp (d * t) * (1 / (2 * δ)))
    (measurable_stepVar_harmonicH_left Q a ht γ δ ω).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_stepVar_harmonicH_le hγ hδ Q a ht x ω)

/-- `|H^a_t(w)| ≤ e^{dt} (2δ)⁻¹ ‖w‖₁`. -/
theorem abs_occ_harmonicH_le {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    |occ P W Q a t (harmonicH γ δ) w ω| ≤ Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x| := by
  rw [occ, ← Real.norm_eq_abs]
  calc ‖∫ x, w x * stepVar P W Q a t (harmonicH γ δ) x ω‖
      ≤ ∫ x, |w x| * (Real.exp (d * t) * (1 / (2 * δ))) :=
        norm_integral_le_of_norm_le (hw.abs.mul_const _) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_stepVar_harmonicH_le hγ hδ Q a ht x ω) (abs_nonneg _))
    _ = Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x| := by rw [integral_mul_const]; ring

/-- `|H^a_t(w)| ≤ H^a_t(|w|)`. -/
theorem abs_occ_le_occ_abs (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (w : Rd d → ℝ)
    (ω : Ω) : |occ P W Q a t (harmonicH γ δ) w ω| ≤ occ P W Q a t (harmonicH γ δ) (fun x => |w x|) ω := by
  rw [occ, occ, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stepVar_harmonicH_nonneg γ hδ Q a ht x ω)]

/-- `H^a_t(w) ≥ 0` for `w ≥ 0`. -/
theorem occ_harmonicH_nonneg (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {w : Rd d → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (ω : Ω) : 0 ≤ occ P W Q a t (harmonicH γ δ) w ω :=
  integral_nonneg fun x => mul_nonneg (hw0 x) (stepVar_harmonicH_nonneg γ hδ Q a ht x ω)

/-- `H^a_0(w) = h_δ(a) ∫ w` (`a > 0`). -/
theorem occ_harmonicH_zero (γ δ Q : ℝ) {a : ℝ} (ha : 0 < a) (w : Rd d → ℝ) (ω : Ω) :
    occ P W Q a 0 (harmonicH γ δ) w ω = harmonicH γ δ a * ∫ x, w x := by
  simp only [occ, stepVar_zero Q ha]
  rw [integral_mul_const, mul_comm]

/-- Linearity: `H^a_t(w₁ + w₂) = H^a_t(w₁) + H^a_t(w₂)`. -/
theorem occ_harmonicH_add {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w₁ w₂ : Rd d → ℝ} (hw₁ : Integrable w₁) (hw₂ : Integrable w₂) (ω : Ω) :
    occ P W Q a t (harmonicH γ δ) (fun x => w₁ x + w₂ x) ω =
      occ P W Q a t (harmonicH γ δ) w₁ ω + occ P W Q a t (harmonicH γ δ) w₂ ω := by
  simp only [occ, add_mul]
  exact integral_add (integrable_mul_stepVar_harmonicH hγ hδ Q a ht hw₁ ω)
    (integrable_mul_stepVar_harmonicH hγ hδ Q a ht hw₂ ω)

/-- Homogeneity: `H^a_t(c w) = c H^a_t(w)`. -/
theorem occ_harmonicH_smul (γ δ Q a t c : ℝ) (w : Rd d → ℝ) (ω : Ω) :
    occ P W Q a t (harmonicH γ δ) (fun x => c * w x) ω = c * occ P W Q a t (harmonicH γ δ) w ω := by
  simp only [occ, mul_assoc]
  exact integral_const_mul c _

/-! ## The martingale property (C.10.1 (i)) -/

/-- **The filtration `n ↦ 𝓕_{s_n}`** along a monotone sequence of times. -/
def gridFilt (P : Measure Ω) (W : WN d → Ω → ℝ) {s : ℕ → ℝ} (hs : Monotone s) :
    Filtration ℕ (‹MeasurableSpace Ω›) :=
  ⟨fun n => filt P W (s n), fun _ _ hij => MinkowskiContent.Field.filt_mono (hs hij),
    fun n => MinkowskiContent.Field.filt_le (s n)⟩

theorem gridFilt_apply {s : ℕ → ℝ} (hs : Monotone s) (n : ℕ) : gridFilt P W hs n = filt P W (s n) := rfl

theorem integrable_occ_harmonicH (hW : IsWhiteNoise P W) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (Q a : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    Integrable (occ P W Q a t (harmonicH γ δ) w) P := by
  have := hW.isProbabilityMeasure
  exact integrable_of_abs_le (measurable_occ Q a ht (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm)
    (abs_occ_harmonicH_le hγ hδ Q a ht hw)

/-- **C.10.1 (i), the martingale property**: along every monotone sequence of times `s_n ≥ 0`, `(H^a_{s_n}(w))_n` is a
martingale for `(𝓕_{s_n})_n` (`w` Borel and integrable). -/
theorem martingale_occ_harmonicH (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a : ℝ)
    {s : ℕ → ℝ} (hs : Monotone s) (hs0 : 0 ≤ s 0) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    Martingale (fun n => occ P W Q a (s n) (harmonicH γ δ) w) (gridFilt P W hs) P := by
  have := hW.isProbabilityMeasure
  have hsn : ∀ n, 0 ≤ s n := fun n => hs0.trans (hs (Nat.zero_le n))
  refine ⟨fun n => stronglyMeasurable_occ_filt hW Q a (hsn n) le_rfl
    (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((gridFilt P W hs).le i)
    (integrable_occ_harmonicH hW hp.γ_pos.le hp.δ_pos Q a (hsn j) hwm hw)
    (fun A _ _ => (integrable_occ_harmonicH hW hp.γ_pos.le hp.δ_pos Q a (hsn i) hwm hw).integrableOn)
    (fun A hA _ => ?_) ?_).symm
  · exact (setIntegral_occ_harmonicH_eq hW hp.γ_pos.le hp.δ_pos hp.Q_eq hp.hd a (hsn i) (hs hij) hwm hw hA).symm
  · exact (stronglyMeasurable_occ_filt hW Q a (hsn i) le_rfl
      (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).aestronglyMeasurable

/-- **C.10.1 (iii), the mean**: `E H^a_t(w) = h_δ(a) ∫ w` (`a > 0`, `t ≥ 0`). -/
theorem integral_occ_harmonicH (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ∂P = harmonicH γ δ a * ∫ x, w x := by
  have := hW.isProbabilityMeasure
  have h := integral_mul_occ_harmonicH_eq hW hp.γ_pos.le hp.δ_pos hp.Q_eq hp.hd a le_rfl ht hwm hw
    (Z := fun _ => (1 : ℝ)) measurable_const (K := 1) (fun _ => by norm_num)
  simp only [one_mul] at h
  rw [h]
  simp_rw [occ_harmonicH_zero γ δ Q ha w]
  rw [integral_const, probReal_univ, one_smul]

/-- **C.10.1 (i), the `L¹` bound**: `E|H^a_t(w)| ≤ h_δ(a) ‖w‖₁`. -/
theorem integral_abs_occ_harmonicH_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∫ ω, |occ P W Q a t (harmonicH γ δ) w ω| ∂P ≤ harmonicH γ δ a * ∫ x, |w x| := by
  rw [← integral_occ_harmonicH hW hp ha ht hwm.abs hw.abs]
  exact integral_mono (integrable_occ_harmonicH hW hp.γ_pos.le hp.δ_pos Q a ht hwm hw).abs
    (integrable_occ_harmonicH hW hp.γ_pos.le hp.δ_pos Q a ht hwm.abs hw.abs)
    (abs_occ_le_occ_abs γ hp.δ_pos Q a ht w)

/-! ## Orthogonal increments -/

/-- **Orthogonal increments**: `E(H_t − H_s)² = E H_t² − E H_s²` for `0 ≤ s ≤ t`. -/
theorem integral_sq_occ_sub_eq (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∫ ω, (occ P W Q a t (harmonicH γ δ) w ω - occ P W Q a s (harmonicH γ δ) w ω) ^ 2 ∂P =
      ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P - ∫ ω, occ P W Q a s (harmonicH γ δ) w ω ^ 2 ∂P := by
  have := hW.isProbabilityMeasure
  have ht : 0 ≤ t := hs.trans hst
  set Ht := occ P W Q a t (harmonicH γ δ) w with hHt
  set Hs := occ P W Q a s (harmonicH γ δ) w with hHs
  have hmt : Measurable Ht := measurable_occ Q a ht (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm
  have hms' : Measurable[filt P W s] Hs := (stronglyMeasurable_occ_filt hW Q a hs le_rfl
    (MinkowskiContent.Killed.measurable_harmonicH γ δ) hwm).measurable
  have hms : Measurable Hs := hms'.mono (MinkowskiContent.Field.filt_le s) le_rfl
  set Bt := Real.exp (d * t) * (1 / (2 * δ)) * ∫ x, |w x| with hBt
  set Bs := Real.exp (d * s) * (1 / (2 * δ)) * ∫ x, |w x| with hBs
  have hbt : ∀ ω, |Ht ω| ≤ Bt := abs_occ_harmonicH_le hp.γ_pos.le hp.δ_pos Q a ht hw
  have hbs : ∀ ω, |Hs ω| ≤ Bs := abs_occ_harmonicH_le hp.γ_pos.le hp.δ_pos Q a hs hw
  have hBs0 : 0 ≤ Bs := mul_nonneg (mul_nonneg (Real.exp_pos _).le (by have := hp.δ_pos; positivity))
    (integral_nonneg fun x => abs_nonneg (w x))
  -- `E[H_s H_t] = E[H_s H_s]`
  have hF4 : ∫ ω, Hs ω * Ht ω ∂P = ∫ ω, Hs ω * Hs ω ∂P :=
    integral_mul_occ_harmonicH_eq hW hp.γ_pos.le hp.δ_pos hp.Q_eq hp.hd a hs hst hwm hw hms' hbs
  have hi1 : Integrable (fun ω => Ht ω ^ 2) P := integrable_of_abs_le (hmt.pow_const 2) (C := Bt ^ 2)
    fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbt ω) 2
  have hi2 : Integrable (fun ω => Hs ω ^ 2) P := integrable_of_abs_le (hms.pow_const 2) (C := Bs ^ 2)
    fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbs ω) 2
  have hi3 : Integrable (fun ω => Hs ω * Ht ω) P := integrable_of_abs_le (hms.mul hmt) (C := Bs * Bt)
    fun ω => by rw [abs_mul]; exact mul_le_mul (hbs ω) (hbt ω) (abs_nonneg _) hBs0
  have hi4 : Integrable (fun ω => Hs ω * Hs ω) P := integrable_of_abs_le (hms.mul hms) (C := Bs * Bs)
    fun ω => by rw [abs_mul]; exact mul_le_mul (hbs ω) (hbs ω) (abs_nonneg _) hBs0
  have hexp : ∀ ω, (Ht ω - Hs ω) ^ 2 = (Ht ω ^ 2 - Hs ω ^ 2) - 2 * (Hs ω * Ht ω - Hs ω * Hs ω) := by
    intro ω; ring
  simp_rw [hexp]
  have e1 : ∫ ω, (Ht ω ^ 2 - Hs ω ^ 2 - 2 * (Hs ω * Ht ω - Hs ω * Hs ω)) ∂P =
      ∫ ω, (Ht ω ^ 2 - Hs ω ^ 2) ∂P - ∫ ω, 2 * (Hs ω * Ht ω - Hs ω * Hs ω) ∂P :=
    integral_sub (hi1.sub hi2) ((hi3.sub hi4).const_mul 2)
  have e2 : ∫ ω, (Ht ω ^ 2 - Hs ω ^ 2) ∂P = ∫ ω, Ht ω ^ 2 ∂P - ∫ ω, Hs ω ^ 2 ∂P := integral_sub hi1 hi2
  have e3 : ∫ ω, (Hs ω * Ht ω - Hs ω * Hs ω) ∂P = ∫ ω, Hs ω * Ht ω ∂P - ∫ ω, Hs ω * Hs ω ∂P :=
    integral_sub hi3 hi4
  rw [e1, e2, integral_const_mul, e3, hF4, sub_self, mul_zero, sub_zero]

/-- `t ↦ E H^a_t(w)²` is nondecreasing on `[0, ∞)`. -/
theorem integral_sq_occ_mono (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∫ ω, occ P W Q a s (harmonicH γ δ) w ω ^ 2 ∂P ≤ ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P := by
  have h := integral_sq_occ_sub_eq hW hp a hs hst hwm hw
  have h0 : 0 ≤ ∫ ω, (occ P W Q a t (harmonicH γ δ) w ω - occ P W Q a s (harmonicH γ δ) w ω) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-! ## The `L²` bound (C.10.1 (ii)) -/

/-- The increment of `H^a` over `[s, t]` is the spatial integral of F5's centred variable for the bounded `h_δ⁺`. -/
theorem occ_sub_eq_integral_cVar {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    occ P W Q a t (harmonicH γ δ) w ω - occ P W Q a s (harmonicH γ δ) w ω =
      ∫ x, w x * cVar P W Q a s t (harmonicHPos γ δ) x ω := by
  have hharm : ∀ y, 0 < y → killedOpR d Q (t - s) (harmonicHPos γ δ) y = harmonicHPos γ δ y := by
    intro y hy
    rw [killedOpR_congr_pos d Q (t - s) (sub_nonneg.2 hst) (fun y hy => harmonicHPos_eq hy) y,
      killedOpR_harmonicH d hp.δ_pos hp.Q_eq hp.hd hy (sub_nonneg.2 hst), harmonicHPos_eq hy]
  have e : ∀ x, w x * cVar P W Q a s t (harmonicHPos γ δ) x ω =
      w x * stepVar P W Q a t (harmonicH γ δ) x ω - w x * stepVar P W Q a s (harmonicH γ δ) x ω := by
    intro x
    rw [cVar, stepVar_congr_pos Q a hs hharm x ω, stepVar_harmonicH_eq_pos Q a (hs.trans hst),
      stepVar_harmonicH_eq_pos Q a hs, mul_sub]
  simp_rw [e]
  rw [integral_sub (integrable_mul_stepVar_harmonicH hp.γ_pos.le hp.δ_pos Q a (hs.trans hst) hw ω)
    (integrable_mul_stepVar_harmonicH hp.γ_pos.le hp.δ_pos Q a hs hw ω)]
  rfl

/-- `ofReal (P_r f)(y) = P_r (ofReal ∘ f)(y)` for bounded nonnegative Borel `f`. -/
theorem ofReal_killedOpR_eq (d : ℕ) (Q r : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {M : ℝ}
    (hM : ∀ y, f y ≤ M) (y : ℝ) :
    ENNReal.ofReal (killedOpR d Q r f y) = killedOp d Q r (fun y => ENNReal.ofReal (f y)) y := by
  rw [killedOpR, killedOp, ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hm : Measurable fun w : C(ℝ≥0, ℝ) => f (y + Q * r + w r.toNNReal) :=
    hf.comp (measurable_const.add (continuous_eval_const _).measurable)
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun w => hf0 _)
  exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hM _)

/-- The sampled kernel bound behind C.10.1 (ii): `Σ_{n<N} (P_{n+1} h_δ⁺²)(a) ≤ 2√2 e^{δ²/2} h_δ(a)/(2δ²γ)`. -/
theorem sum_killedOpR_sq_le {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    ∑ n ∈ Finset.range N, killedOpR d Q ((n : ℝ) + 1) (fun y => harmonicHPos γ δ y ^ 2) a ≤
      2 * √2 * Real.exp (δ ^ 2 / 2) * harmonicH γ δ a / (2 * δ ^ 2 * γ) := by
  have hγ := hp.γ_pos
  have hδ := hp.δ_pos
  set g : ℝ → ℝ := fun y => harmonicHPos γ δ y ^ 2 with hg
  have hgm : Measurable g := (measurable_harmonicHPos γ δ).pow_const 2
  have hg0 : ∀ y, 0 ≤ g y := fun y => sq_nonneg _
  have hgM : ∀ y, g y ≤ (1 / (2 * δ)) ^ 2 := fun y => by
    show harmonicHPos γ δ y ^ 2 ≤ _
    rw [← sq_abs (harmonicHPos γ δ y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_harmonicHPos_le hγ.le hδ y) 2
  have hk0 : ∀ n : ℕ, 0 ≤ killedOpR d Q ((n : ℝ) + 1) g a := fun n => by
    rw [killedOpR]
    exact mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg (measurableSet_survPath _ _ _) fun w _ => hg0 _)
  set C₁ : ℝ := 2 * √2 * Real.exp (δ ^ 2 * 1 / 2) / 1 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  -- the kernel form, termwise
  have hterm : ∀ n : ℕ, ENNReal.ofReal (killedOpR d Q ((n : ℝ) + 1) g a) =
      ∫⁻ z in Ioi 0, ENNReal.ofReal (g z) * (ENNReal.ofReal (Real.exp (Q * (z - a))) *
        ENNReal.ofReal (Real.exp (-(δ ^ 2 * ((n : ℝ) + 1) / 2)) *
          MinkowskiContent.Killed.killedDens ((n : ℝ) + 1) a z)) := by
    intro n
    rw [ofReal_killedOpR_eq d Q _ hgm hg0 hgM, killedOp_eq_lintegral_kernel d Q a (by positivity)
      (f := fun y => ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hgm)]
    refine lintegral_congr fun z => ?_
    rw [MinkowskiContent.Killed.exp_mul_killedDriftDens_eq hp.sq_sub, ENNReal.ofReal_mul (Real.exp_pos _).le]
  -- sum over `n` inside the integral, Lemma 11.1 (a) with `t₀ = ℓ = 1`
  have hsum : ∑' n : ℕ, ENNReal.ofReal (killedOpR d Q ((n : ℝ) + 1) g a) ≤
      ∫⁻ z in Ioi 0, ENNReal.ofReal (g z) * (ENNReal.ofReal (Real.exp (Q * (z - a))) *
        ENNReal.ofReal (C₁ * MinkowskiContent.Killed.resolventR δ a z)) := by
    simp_rw [hterm]
    rw [← lintegral_tsum fun n => by
      refine (Measurable.mul (ENNReal.measurable_ofReal.comp hgm) (Measurable.mul ?_ ?_)).aemeasurable
      · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
          (measurable_id.sub measurable_const)))
      · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
          (MinkowskiContent.Killed.measurable_killedDens _ _))]
    refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    have h := MinkowskiContent.Killed.tsum_ite_ofReal_exp_mul_killedDens_le hδ one_pos zero_le_one ha
      (le_of_lt hz) (t₀ := 1)
    refine le_trans (le_of_eq ?_) h
    refine tsum_congr fun n => ?_
    have h1 : (1 : ℝ) ≤ n + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
    have e : (1 : ℝ) + n * 1 = n + 1 := by ring
    rw [e]
    simp only [h1, ↓reduceIte]
  -- pointwise bound by `e^{-γz}`
  have hha : 0 ≤ harmonicH γ δ a := MinkowskiContent.Killed.harmonicH_nonneg γ hδ ha
  have hK0 : 0 ≤ C₁ * harmonicH γ δ a / (2 * δ ^ 2) := by positivity
  have hpt : ∀ z ∈ Ioi (0 : ℝ), ENNReal.ofReal (g z) * (ENNReal.ofReal (Real.exp (Q * (z - a))) *
      ENNReal.ofReal (C₁ * MinkowskiContent.Killed.resolventR δ a z)) ≤
        ENNReal.ofReal (C₁ * harmonicH γ δ a / (2 * δ ^ 2)) * ENNReal.ofReal (Real.exp (-γ * z)) := by
    intro z hz
    have hz0 : (0 : ℝ) < z := hz
    have hR0 : 0 ≤ MinkowskiContent.Killed.resolventR δ a z :=
      MinkowskiContent.Killed.resolventR_nonneg hδ ha hz0.le
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (hg0 z), ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG1 := MinkowskiContent.Killed.exp_mul_resolventR_le hδ hp.Q_eq a z
    have hhz : harmonicHPos γ δ z = harmonicH γ δ z := harmonicHPos_eq hz0
    have hh0 : 0 ≤ harmonicH γ δ z := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hz0.le
    have hh1 : harmonicH γ δ z ≤ Real.exp (-(γ * z)) / (2 * δ) :=
      MinkowskiContent.Killed.harmonicH_le_exp_div γ hδ z
    have hsq : g z ≤ (Real.exp (-(γ * z)) / (2 * δ)) ^ 2 := by
      show harmonicHPos γ δ z ^ 2 ≤ _
      rw [hhz]; exact pow_le_pow_left₀ hh0 hh1 2
    have hexp : Real.exp (-(γ * z)) ^ 2 * Real.exp (γ * z) = Real.exp (-γ * z) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    calc g z * (Real.exp (Q * (z - a)) * (C₁ * MinkowskiContent.Killed.resolventR δ a z))
        = C₁ * g z * (Real.exp (Q * (z - a)) * MinkowskiContent.Killed.resolventR δ a z) := by ring
      _ ≤ C₁ * (Real.exp (-(γ * z)) / (2 * δ)) ^ 2 * (2 * harmonicH γ δ a * Real.exp (γ * z)) := by
          gcongr
      _ = C₁ * harmonicH γ δ a / (2 * δ ^ 2) * (Real.exp (-(γ * z)) ^ 2 * Real.exp (γ * z)) := by
          field_simp
      _ = C₁ * harmonicH γ δ a / (2 * δ ^ 2) * Real.exp (-γ * z) := by rw [hexp]
  have hint : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-γ * z)) = ENNReal.ofReal (1 / γ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
      (Eventually.of_forall fun z => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) 0]
    congr 1
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have htot : ∑' n : ℕ, ENNReal.ofReal (killedOpR d Q ((n : ℝ) + 1) g a) ≤
      ENNReal.ofReal (2 * √2 * Real.exp (δ ^ 2 / 2) * harmonicH γ δ a / (2 * δ ^ 2 * γ)) := by
    refine hsum.trans ((setLIntegral_mono' measurableSet_Ioi hpt).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint, ← ENNReal.ofReal_mul hK0]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [hC₁]
    field_simp
  have hfin := (ENNReal.sum_le_tsum (Finset.range N)).trans htot
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hk0 n] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have := MinkowskiContent.Killed.harmonicH_nonneg γ hδ ha; positivity)).1 hfin

/-- **The constant of the `L²` bound** (C.10.1 (ii)): `|B(0,1)| 2^d e^d · 2√2 e^{δ²/2} h_δ(a)/(2δ²γ)`. -/
def harmL2Const (d : ℕ) (γ δ a : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp d *
    (2 * √2 * Real.exp (δ ^ 2 / 2) * harmonicH γ δ a / (2 * δ ^ 2 * γ))

theorem harmL2Const_nonneg {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ harmL2Const d γ δ a := by
  have := MinkowskiContent.Killed.harmonicH_nonneg γ hp.δ_pos ha
  have := hp.γ_pos
  have := hp.δ_pos
  unfold harmL2Const
  positivity

/-- The `L²` bound along the integer grid. -/
theorem integral_sq_occ_nat_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) (N : ℕ) :
    ∫ ω, occ P W Q a N (harmonicH γ δ) w ω ^ 2 ∂P ≤
      (harmonicH γ δ a * ∫ x, w x) ^ 2 + harmL2Const d γ δ a * Cw * ∫ x, |w x| := by
  have := hW.isProbabilityMeasure
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hw1 : 0 ≤ ∫ x, |w x| := integral_nonneg fun x => abs_nonneg _
  set c : ℝ := volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp d * Cw * ∫ x, |w x| with hc
  -- one step
  have hstep : ∀ n : ℕ, ∫ ω, occ P W Q a ((n : ℝ) + 1) (harmonicH γ δ) w ω ^ 2 ∂P ≤
      ∫ ω, occ P W Q a n (harmonicH γ δ) w ω ^ 2 ∂P +
        c * killedOpR d Q ((n : ℝ) + 1) (fun y => harmonicHPos γ δ y ^ 2) a := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnn : (n : ℝ) ≤ n + 1 := by linarith
    have horth := integral_sq_occ_sub_eq hW hp a hn0 hnn hwm hw
    have hF5 := integral_sq_integral_cVar_le hW Q ha hn0 hnn (measurable_harmonicHPos γ δ)
      (abs_harmonicHPos_le hp.γ_pos.le hp.δ_pos) hwm hw hCw
    simp_rw [← occ_sub_eq_integral_cVar hp a hn0 hnn hw] at hF5
    have e : (2 * Real.exp (-(n : ℝ))) ^ d * Real.exp (d * ((n : ℝ) + 1)) = 2 ^ d * Real.exp d := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hF5' : ∫ ω, (occ P W Q a ((n : ℝ) + 1) (harmonicH γ δ) w ω -
        occ P W Q a n (harmonicH γ δ) w ω) ^ 2 ∂P ≤
          c * killedOpR d Q ((n : ℝ) + 1) (fun y => harmonicHPos γ δ y ^ 2) a := by
      refine hF5.trans (le_of_eq ?_)
      rw [hc]
      linear_combination (volume.real (Metric.ball (0 : Rd d) 1) * Cw * (∫ x, |w x|) *
        killedOpR d Q ((n : ℝ) + 1) (fun y => harmonicHPos γ δ y ^ 2) a) * e
    linarith
  -- telescoping
  have htel : ∀ N : ℕ, ∫ ω, occ P W Q a N (harmonicH γ δ) w ω ^ 2 ∂P ≤
      (harmonicH γ δ a * ∫ x, w x) ^ 2 +
        c * ∑ n ∈ Finset.range N, killedOpR d Q ((n : ℝ) + 1) (fun y => harmonicHPos γ δ y ^ 2) a := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      simp_rw [occ_harmonicH_zero γ δ Q ha w]
      rw [integral_const, probReal_univ, one_smul]
    | succ N ih =>
      have h := hstep N
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linarith
  refine (htel N).trans ?_
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hs := sum_killedOpR_sq_le hp ha.le N
  have e : c * (2 * √2 * Real.exp (δ ^ 2 / 2) * harmonicH γ δ a / (2 * δ ^ 2 * γ)) =
      harmL2Const d γ δ a * Cw * ∫ x, |w x| := by
    rw [hc, harmL2Const]; ring
  nlinarith [mul_le_mul_of_nonneg_left hs hc0]

/-- **C.10.1 (ii), the uniform `L²` bound**: for every `t ≥ 0`,
`E H^a_t(w)² ≤ (h_δ(a) ∫ w)² + harmL2Const d γ δ a · C_w ‖w‖₁` (`a > 0`, `w` Borel, integrable, `|w| ≤ C_w`). -/
theorem integral_sq_occ_harmonicH_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, occ P W Q a t (harmonicH γ δ) w ω ^ 2 ∂P ≤
      (harmonicH γ δ a * ∫ x, w x) ^ 2 + harmL2Const d γ δ a * Cw * ∫ x, |w x| :=
  (integral_sq_occ_mono hW hp a ht (Nat.le_ceil t) hwm hw).trans
    (integral_sq_occ_nat_le hW hp ha hwm hw hCw ⌈t⌉₊)

end MinkowskiContent.Chaos
