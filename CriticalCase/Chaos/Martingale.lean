import CriticalCase.MK.Filtration.HarmonicH0
import MinkowskiContent.Filtration.Decorrelation
import Mathlib.Probability.Martingale.Basic
import CriticalCase.Prob.ContMart

/-!
# Lemma 10.1 at `δ = 0`: the critical harmonic martingale `H^a_t(w)` (packet CH-L101, plan `planning/PACKETS-MK.md`)

Source: MK (`source/minkowski-content-2026-11-24.pdf`) §10, Lemma 10.1, l. 1341–1404, at `δ = 0` (`Q = γ = β`,
`β² = 2d`); blueprint `blueprint/CHAOS.md` §4.6. Notation: `H^a_t(w) = occ P W β a t (harmonicH0 β) w
= ∫ w(x) e^{dt} h₀(Y^a_t(x)) 1{t < τ_a(x)} dx` (`MinkowskiContent.Filtration.occ`), `𝓕_t = filt P W t`.
The route is the subcritical one of `MinkowskiContent.Chaos.Martingale` with `h_δ` replaced by `h₀` (KC-K,
`CriticalCase.MK.Filtration.HarmonicH0`), plus real-time convergence by P-CT:

* **node `lem10.1#martingale-property`**: `martingale_occ_harmonicH0Pos` (`t ↦ H^a_{t⁺}(w)` is a martingale for
  `(𝓕_{t⁺})_{t ∈ ℝ}`), and the contract's conditional-expectation forms `condExp_occ_harmonicH0_eq` (`E[H_t | 𝓕_s] = H_s`)
  and `condExp_stepVar_harmonicH0_eq` (pointwise in `x`);
* **node `lem10.1#l2-bounded`, `L²` clause**: `integral_sq_occ_harmonicH0Pos_le`, `sup_{t ≥ 0} E H^a_t(w)² ≤
  (h₀(a)∫w)² + harmL2ConstCrit d β a · C_w ‖w‖₁`, by F5 decorrelation on the integer grid
  (`MinkowskiContent.Filtration.integral_sq_integral_cVar_le`) and the summable kernel bound `(P_{n+1} h₀⁺²)(a) ≤ C a
  (n+1)^{-3/2}` (SIMPLER S2: no stochastic integral; the Itô-representation clause of the node is the subject of the
  plan's amendment AM-2 and is not proved here);
* path continuity `continuous_occ_harmonicH0Pos` (repair of IMPRECISE I2: the indicator switches off only where
  `Y^a = 0`, and `h₀(0) = 0`);
* **node `lem10.1#fixed-test-convergence`**: `exists_tendsto_occ_harmonicH0` (`*_of_ct`: P-CT as a hypothesis),
  almost sure and `L²` convergence of `H^a_t(w)` as real `t → ∞`;
* the martingale mean `integral_occ_harmonicH0` (`E H^a_t(w) = h₀(a) ∫ w`);
* **graph-contract form of `MK:lem10.1`**: `exists_isHarmLimCrit_l2_mean_of_ct` (one limit
  with `IsHarmLimCrit`, measurable, `L²`, `L²` convergence, `E H^a_∞(w) = h₀(a) ∫ w`) and
  `forall_integral_isHarmLimCrit_eq_of_ct` (the mean identity for every `IsHarmLimCrit` limit: CH-NU's binder `hMean`);
* **headline** `exists_isHarmLimCrit` (unconditional, P-CT's `CriticalCase.Prob.ae_tendsto_of_continuous_martingale`
  plugged in), with the unconditional `exists_isHarmLimCrit_l2_mean`, `forall_integral_isHarmLimCrit_eq` and
  `exists_tendsto_occ_harmonicH0`; the early-start forms `exists_isHarmLimCrit_of` and `*_of_ct` (P-CT's headline as a
  hypothesis, sample space in the universe of `Ω`) are kept. The limit is `Hinf w ω = limUnder atTop (n ↦ H^a_n(w)(ω))`,
  measurable for every Borel `w`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

open MinkowskiContent.Filtration
open MinkowskiContent.Field (filt)
open CriticalCase.MK.Filtration

section Process

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem measurable_stepVar_harmonicH0Pos_left (β a : ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Measurable fun x : Rd d => stepVar P W β a t (harmonicH0Pos β) x ω :=
  (measurable_stepVar_uncurry β a ht (measurable_harmonicH0Pos β)).comp (measurable_id.prodMk measurable_const)

theorem abs_stepVar_harmonicH0Pos_le {β : ℝ} (hβ : 0 < β) (a t : ℝ) (x : Rd d) (ω : Ω) :
    |stepVar P W β a t (harmonicH0Pos β) x ω| ≤ Real.exp (d * t) * (1 / β) :=
  abs_stepVar_le β a t (abs_harmonicH0Pos_le hβ) x ω

theorem integrable_mul_stepVar_harmonicH0Pos {β : ℝ} (hβ : 0 < β) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    Integrable fun x => w x * stepVar P W β a t (harmonicH0Pos β) x ω :=
  hw.mul_bdd (c := Real.exp (d * t) * (1 / β))
    (measurable_stepVar_harmonicH0Pos_left β a ht ω).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_stepVar_harmonicH0Pos_le hβ a t x ω)

/-- `|H^a_t(w)| ≤ e^{dt} β⁻¹ ‖w‖₁`. -/
theorem abs_occ_harmonicH0Pos_le {β : ℝ} (hβ : 0 < β) (a t : ℝ) {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    |occ P W β a t (harmonicH0Pos β) w ω| ≤ Real.exp (d * t) * (1 / β) * ∫ x, |w x| := by
  rw [occ, ← Real.norm_eq_abs]
  calc ‖∫ x, w x * stepVar P W β a t (harmonicH0Pos β) x ω‖
      ≤ ∫ x, |w x| * (Real.exp (d * t) * (1 / β)) :=
        norm_integral_le_of_norm_le (hw.abs.mul_const _) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_stepVar_harmonicH0Pos_le hβ a t x ω) (abs_nonneg _))
    _ = Real.exp (d * t) * (1 / β) * ∫ x, |w x| := by rw [integral_mul_const]; ring

/-- `H^a_0(w) = h₀(a) ∫ w` (`a > 0`). -/
theorem occ_harmonicH0Pos_zero (β : ℝ) {a : ℝ} (ha : 0 < a) (w : Rd d → ℝ) (ω : Ω) :
    occ P W β a 0 (harmonicH0Pos β) w ω = harmonicH0 β a * ∫ x, w x := by
  simp only [occ, stepVar_zero β ha]
  rw [integral_mul_const, mul_comm, harmonicH0Pos_eq ha]

theorem integrable_occ_harmonicH0Pos (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    Integrable (occ P W β a t (harmonicH0Pos β) w) P := by
  have := hW.isProbabilityMeasure
  exact integrable_of_abs_le (measurable_occ β a ht (measurable_harmonicH0Pos β) hwm)
    (abs_occ_harmonicH0Pos_le hβ a t hw)

/-! ### The martingale property in real time (node `lem10.1#martingale-property`) -/

/-- The filtration `t ↦ 𝓕_{max(t, 0)}` indexed by `ℝ`. -/
def filtPos (P : Measure Ω) (W : WN d → Ω → ℝ) : Filtration ℝ (‹MeasurableSpace Ω›) :=
  ⟨fun t => filt P W (max t 0), fun _ _ hij => MinkowskiContent.Field.filt_mono (max_le_max hij le_rfl),
    fun t => MinkowskiContent.Field.filt_le (max t 0)⟩

/-- **Node `lem10.1#martingale-property`** (δ = 0): `t ↦ H^a_{t⁺}(w)` is a martingale for `(𝓕_{t⁺})_{t ∈ ℝ}`. -/
theorem martingale_occ_harmonicH0Pos (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    Martingale (fun t => occ P W β a (max t 0) (harmonicH0Pos β) w) (filtPos P W) P := by
  have := hW.isProbabilityMeasure
  refine ⟨fun t => stronglyMeasurable_occ_filt hW β a (le_max_right t 0) le_rfl
    (measurable_harmonicH0Pos β) hwm, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((filtPos P W).le i)
    (integrable_occ_harmonicH0Pos hW hβ a (le_max_right j 0) hwm hw)
    (fun A _ _ => (integrable_occ_harmonicH0Pos hW hβ a (le_max_right i 0) hwm hw).integrableOn)
    (fun A hA _ => ?_) ?_).symm
  · exact (setIntegral_occ_harmonicH0Pos_eq hW hβ hβd a (le_max_right i 0) (max_le_max hij le_rfl)
      hwm hw hA).symm
  · exact (stronglyMeasurable_occ_filt hW β a (le_max_right i 0) le_rfl
      (measurable_harmonicH0Pos β) hwm).aestronglyMeasurable

/-! ### Orthogonal increments and the `L²` bound (node `lem10.1#l2-bounded`) -/

/-- Orthogonal increments: `E(H_t − H_s)² = E H_t² − E H_s²` (`0 ≤ s ≤ t`). -/
theorem integral_sq_occ_harmonicH0Pos_sub_eq (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∫ ω, (occ P W β a t (harmonicH0Pos β) w ω - occ P W β a s (harmonicH0Pos β) w ω) ^ 2 ∂P =
      ∫ ω, occ P W β a t (harmonicH0Pos β) w ω ^ 2 ∂P - ∫ ω, occ P W β a s (harmonicH0Pos β) w ω ^ 2 ∂P := by
  have := hW.isProbabilityMeasure
  have ht : 0 ≤ t := hs.trans hst
  set Ht := occ P W β a t (harmonicH0Pos β) w with hHt
  set Hs := occ P W β a s (harmonicH0Pos β) w with hHs
  have hmt : Measurable Ht := measurable_occ β a ht (measurable_harmonicH0Pos β) hwm
  have hms' : Measurable[filt P W s] Hs := (stronglyMeasurable_occ_filt hW β a hs le_rfl
    (measurable_harmonicH0Pos β) hwm).measurable
  have hms : Measurable Hs := hms'.mono (MinkowskiContent.Field.filt_le s) le_rfl
  set Bt := Real.exp (d * t) * (1 / β) * ∫ x, |w x| with hBt
  set Bs := Real.exp (d * s) * (1 / β) * ∫ x, |w x| with hBs
  have hbt : ∀ ω, |Ht ω| ≤ Bt := abs_occ_harmonicH0Pos_le hβ a t hw
  have hbs : ∀ ω, |Hs ω| ≤ Bs := abs_occ_harmonicH0Pos_le hβ a s hw
  have hBs0 : 0 ≤ Bs := mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
    (integral_nonneg fun x => abs_nonneg (w x))
  have hF4 : ∫ ω, Hs ω * Ht ω ∂P = ∫ ω, Hs ω * Hs ω ∂P :=
    integral_mul_occ_harmonicH0Pos_eq hW hβ hβd a hs hst hwm hw hms' hbs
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

theorem integral_sq_occ_harmonicH0Pos_mono (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∫ ω, occ P W β a s (harmonicH0Pos β) w ω ^ 2 ∂P ≤ ∫ ω, occ P W β a t (harmonicH0Pos β) w ω ^ 2 ∂P := by
  have h := integral_sq_occ_harmonicH0Pos_sub_eq hW hβ hβd a hs hst hwm hw
  have h0 : 0 ≤ ∫ ω, (occ P W β a t (harmonicH0Pos β) w ω - occ P W β a s (harmonicH0Pos β) w ω) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- The increment of `H^a` over `[s, t]` is the spatial integral of F5's centred variable for `h₀⁺`. -/
theorem occ_harmonicH0Pos_sub_eq_integral_cVar {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (a : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hw : Integrable w) (ω : Ω) :
    occ P W β a t (harmonicH0Pos β) w ω - occ P W β a s (harmonicH0Pos β) w ω =
      ∫ x, w x * cVar P W β a s t (harmonicH0Pos β) x ω := by
  have hharm : ∀ y, 0 < y → killedOpR d β (t - s) (harmonicH0Pos β) y = harmonicH0Pos β y :=
    fun _ hy => killedOpR_harmonicH0Pos hβd hy (sub_nonneg.2 hst)
  have e : ∀ x, w x * cVar P W β a s t (harmonicH0Pos β) x ω =
      w x * stepVar P W β a t (harmonicH0Pos β) x ω - w x * stepVar P W β a s (harmonicH0Pos β) x ω := by
    intro x
    rw [cVar, stepVar_congr_pos β a hs hharm x ω, mul_sub]
  simp_rw [e]
  rw [integral_sub (integrable_mul_stepVar_harmonicH0Pos hβ a (hs.trans hst) hw ω)
    (integrable_mul_stepVar_harmonicH0Pos hβ a hs hw ω)]
  rfl

end Process

/-! ### The summed kernel bound -/

theorem summable_inv_rpow_three_halves : Summable fun n : ℕ => (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
  have h := (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
    (add_left_injective 1)
  refine h.congr fun n => ?_
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]

theorem kernel_term_crit_eq (a K : ℝ) (n : ℕ) :
    (√(2 * Real.pi * ((n : ℝ) + 1)))⁻¹ * (2 * a / ((n : ℝ) + 1)) * K =
      2 * a * K / √(2 * Real.pi) * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) = ((n : ℝ) + 1) * √((n : ℝ) + 1) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one, Real.sqrt_eq_rpow]
  have h2 : √(2 * Real.pi * ((n : ℝ) + 1)) = √(2 * Real.pi) * √((n : ℝ) + 1) :=
    Real.sqrt_mul (by positivity) _
  rw [h1, h2]
  have : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 hn
  have : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- `Σ_n (2π(n+1))^{-1/2} (2a/(n+1)) K₃(β)`, the summed `δ = 0` kernel bound. -/
def kerSumCrit (β a : ℝ) : ℝ :=
  2 * a * cubeMoment β / √(2 * Real.pi) * ∑' n : ℕ, (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹

theorem sum_killedOpR_sq_harmonicH0Pos_le {β : ℝ} (hβ : 0 < β) {d : ℕ} (hβd : β ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 ≤ a) (N : ℕ) :
    ∑ n ∈ Finset.range N, killedOpR d β ((n : ℝ) + 1) (fun y => harmonicH0Pos β y ^ 2) a ≤ kerSumCrit β a := by
  have hterm : ∀ n : ℕ, killedOpR d β ((n : ℝ) + 1) (fun y => harmonicH0Pos β y ^ 2) a ≤
      2 * a * cubeMoment β / √(2 * Real.pi) * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := fun n => by
    rw [← kernel_term_crit_eq]; exact killedOpR_sq_harmonicH0Pos_le hβ hβd ha (by positivity)
  have hc0 : 0 ≤ 2 * a * cubeMoment β / √(2 * Real.pi) := by have := cubeMoment_nonneg β; positivity
  calc _ ≤ ∑ n ∈ Finset.range N, 2 * a * cubeMoment β / √(2 * Real.pi) * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = 2 * a * cubeMoment β / √(2 * Real.pi) * ∑ n ∈ Finset.range N, (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ kerSumCrit β a := by
        rw [kerSumCrit]
        exact mul_le_mul_of_nonneg_left
          (summable_inv_rpow_three_halves.sum_le_tsum _ (fun n _ => by positivity)) hc0

theorem kerSumCrit_nonneg (β : ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ kerSumCrit β a := by
  have := cubeMoment_nonneg β
  have : 0 ≤ ∑' n : ℕ, (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := tsum_nonneg fun n => by positivity
  unfold kerSumCrit; positivity

/-- The constant of the `δ = 0` `L²` bound: `|B(0,1)| 2^d e^d · kerSumCrit β a`. -/
def harmL2ConstCrit (d : ℕ) (β a : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp d * kerSumCrit β a

theorem harmL2ConstCrit_nonneg (d : ℕ) (β : ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ harmL2ConstCrit d β a := by
  have := kerSumCrit_nonneg β ha
  unfold harmL2ConstCrit; positivity

section Process2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The `L²` bound along the integer grid (F5 decorrelation; no Itô calculus). -/
theorem integral_sq_occ_harmonicH0Pos_nat_le (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β)
    (hβd : β ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) (N : ℕ) :
    ∫ ω, occ P W β a N (harmonicH0Pos β) w ω ^ 2 ∂P ≤
      (harmonicH0 β a * ∫ x, w x) ^ 2 + harmL2ConstCrit d β a * Cw * ∫ x, |w x| := by
  have := hW.isProbabilityMeasure
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hw1 : 0 ≤ ∫ x, |w x| := integral_nonneg fun x => abs_nonneg _
  set c : ℝ := volume.real (Metric.ball (0 : Rd d) 1) * 2 ^ d * Real.exp d * Cw * ∫ x, |w x| with hc
  have hstep : ∀ n : ℕ, ∫ ω, occ P W β a ((n : ℝ) + 1) (harmonicH0Pos β) w ω ^ 2 ∂P ≤
      ∫ ω, occ P W β a n (harmonicH0Pos β) w ω ^ 2 ∂P +
        c * killedOpR d β ((n : ℝ) + 1) (fun y => harmonicH0Pos β y ^ 2) a := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnn : (n : ℝ) ≤ n + 1 := by linarith
    have horth := integral_sq_occ_harmonicH0Pos_sub_eq hW hβ hβd a hn0 hnn hwm hw
    have hF5 := integral_sq_integral_cVar_le hW β ha hn0 hnn (measurable_harmonicH0Pos β)
      (abs_harmonicH0Pos_le hβ) hwm hw hCw
    simp_rw [← occ_harmonicH0Pos_sub_eq_integral_cVar hβ hβd a hn0 hnn hw] at hF5
    have e : (2 * Real.exp (-(n : ℝ))) ^ d * Real.exp (d * ((n : ℝ) + 1)) = 2 ^ d * Real.exp d := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hF5' : ∫ ω, (occ P W β a ((n : ℝ) + 1) (harmonicH0Pos β) w ω -
        occ P W β a n (harmonicH0Pos β) w ω) ^ 2 ∂P ≤
          c * killedOpR d β ((n : ℝ) + 1) (fun y => harmonicH0Pos β y ^ 2) a := by
      refine hF5.trans (le_of_eq ?_)
      rw [hc]
      linear_combination (volume.real (Metric.ball (0 : Rd d) 1) * Cw * (∫ x, |w x|) *
        killedOpR d β ((n : ℝ) + 1) (fun y => harmonicH0Pos β y ^ 2) a) * e
    linarith
  have htel : ∀ N : ℕ, ∫ ω, occ P W β a N (harmonicH0Pos β) w ω ^ 2 ∂P ≤
      (harmonicH0 β a * ∫ x, w x) ^ 2 +
        c * ∑ n ∈ Finset.range N, killedOpR d β ((n : ℝ) + 1) (fun y => harmonicH0Pos β y ^ 2) a := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      simp_rw [occ_harmonicH0Pos_zero β ha w]
      rw [integral_const, probReal_univ, one_smul]
    | succ N ih =>
      have h := hstep N
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linarith
  refine (htel N).trans ?_
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hs := sum_killedOpR_sq_harmonicH0Pos_le hβ hβd ha.le N (d := d)
  have e : c * kerSumCrit β a = harmL2ConstCrit d β a * Cw * ∫ x, |w x| := by
    rw [hc, harmL2ConstCrit]; ring
  nlinarith [mul_le_mul_of_nonneg_left hs hc0]

/-- **Node `lem10.1#l2-bounded`** (δ = 0, `L²` clause, uniform in `t ≥ 0`):
`E H^a_t(w)² ≤ (h₀(a) ∫ w)² + harmL2ConstCrit d β a · C_w ‖w‖₁`. -/
theorem integral_sq_occ_harmonicH0Pos_le (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, occ P W β a t (harmonicH0Pos β) w ω ^ 2 ∂P ≤
      (harmonicH0 β a * ∫ x, w x) ^ 2 + harmL2ConstCrit d β a * Cw * ∫ x, |w x| :=
  (integral_sq_occ_harmonicH0Pos_mono hW hβ hβd a ht (Nat.le_ceil t) hwm hw).trans
    (integral_sq_occ_harmonicH0Pos_nat_le hW hβ hβd ha hwm hw hCw ⌈t⌉₊)

end Process2

section Continuity

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Path continuity** (repair of IMPRECISE I2): for every `x` and `ω`, `t ↦ e^{dt} h₀⁺(Y^a_t(x)) 1{t < τ_a(x)}` is
continuous on `ℝ` (the indicator switches off only where `Y^a = 0`, and `h₀⁺(0) = 0`). -/
theorem continuous_stepVar_harmonicH0Pos_time (β : ℝ) {a : ℝ} (ha : 0 < a) (x : Rd d) (ω : Ω) :
    Continuous fun t => stepVar P W β a t (harmonicH0Pos β) x ω := by
  set S : Set ℝ := {t | ω ∈ alive P W β a t x} with hS
  set g : ℝ → ℝ := fun t => Real.exp (d * t) * harmonicH0Pos β (height P W β a t x ω) with hg
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_harmonicH0Pos β).comp (continuous_height_time P W β a x ω))
  have e : (fun t => stepVar P W β a t (harmonicH0Pos β) x ω) = S.indicator g := by
    funext t
    by_cases h : ω ∈ alive P W β a t x
    · rw [stepVar, indicator_of_mem h, indicator_of_mem (show t ∈ S from h)]
    · rw [stepVar, indicator_of_notMem h, indicator_of_notMem (show t ∉ S from h)]
  rw [e]
  refine hgc.indicator fun t ht => ?_
  have key : height P W β a t x ω ≤ 0 := by
    by_contra hpos
    push Not at hpos
    rw [frontier, Set.mem_sdiff] at ht
    obtain ⟨hcl, hint⟩ := ht
    by_cases htS : t ∈ S
    · apply hint
      rw [mem_interior_iff_mem_nhds]
      have hT : 0 < height P W β a (max t 0) x ω := by
        rcases le_total 0 t with h0 | h0
        · rw [max_eq_left h0]; exact hpos
        · rw [max_eq_right h0, height_zero]; exact ha
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((continuous_height_time P W β a x ω).continuousAt.eventually (lt_mem_nhds hT))
      refine mem_of_superset (Iio_mem_nhds (show t < max t 0 + ε by linarith [le_max_left t 0]))
        fun t' ht' => ?_
      show ∀ u ∈ Icc (0 : ℝ) t', 0 < height P W β a u x ω
      intro u hu
      rcases le_or_gt u (max t 0) with huT | huT
      · rcases le_total 0 t with h0 | h0
        · rw [max_eq_left h0] at huT
          exact htS u ⟨hu.1, huT⟩
        · rw [max_eq_right h0] at huT
          rw [le_antisymm huT hu.1, height_zero]; exact ha
      · apply hball
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have h1 := hu.2
        have h2 : t' < max t 0 + ε := ht'
        linarith
    · have hex : ∃ u ∈ Icc (0 : ℝ) t, height P W β a u x ω ≤ 0 := by
        by_contra hne
        push Not at hne
        exact htS hne
      obtain ⟨u, hu, hle⟩ := hex
      have hut : u < t := lt_of_le_of_ne hu.2 (fun h => by rw [h] at hle; linarith)
      obtain ⟨t', ht'u, ht'S⟩ := mem_closure_iff.1 hcl (Ioi u) isOpen_Ioi hut
      have h3 := ht'S u ⟨hu.1, le_of_lt ht'u⟩
      linarith
  simp only [hg, harmonicH0Pos_of_nonpos β key, mul_zero]

/-- **Path continuity of `t ↦ H^a_{t⁺}(w)`** for every `ω` (dominated convergence). -/
theorem continuous_occ_harmonicH0Pos {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : 0 < a) {w : Rd d → ℝ}
    (hwm : Measurable w) (hw : Integrable w) (ω : Ω) :
    Continuous fun t => occ P W β a (max t 0) (harmonicH0Pos β) w ω := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hmax : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  refine continuousAt_of_dominated
    (bound := fun x => |w x| * (Real.exp (d * (max t₀ 0 + 1)) * (1 / β))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (hwm.mul (measurable_stepVar_harmonicH0Pos_left β a (le_max_right t 0) ω)).aestronglyMeasurable
  · have hev : ∀ᶠ t in 𝓝 t₀, max t 0 < max t₀ 0 + 1 :=
      hmax.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with t ht
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_stepVar_harmonicH0Pos_le hβ a _ x ω).trans ?_) (abs_nonneg _)
    have : Real.exp (d * max t 0) ≤ Real.exp (d * (max t₀ 0 + 1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg d))
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · exact hw.abs.mul_const _
  · exact Eventually.of_forall fun x =>
      (continuous_const.mul ((continuous_stepVar_harmonicH0Pos_time β ha x ω).comp hmax)).continuousAt

end Continuity

/-! ### Conditional-expectation forms of the martingale property (contract of `lem10.1#martingale-property`) -/

section CondExp

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Node `lem10.1#martingale-property`**, pointwise form: for every `x` and `0 ≤ s ≤ t`,
`E[e^{dt} h₀(Y^a_t(x)) 1{t < τ_a(x)} | 𝓕_s] = e^{ds} h₀(Y^a_s(x)) 1{s < τ_a(x)}` a.s. -/
theorem condExp_stepVar_harmonicH0_eq (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Rd d) :
    P[stepVar P W β a t (harmonicH0 β) x | filt P W s] =ᵐ[P] stepVar P W β a s (harmonicH0 β) x := by
  have := hW.isProbabilityMeasure
  have ht : 0 ≤ t := hs.trans hst
  have hpos : ∀ y, 0 < y → harmonicH0 β y = harmonicH0Pos β y := fun _ hy => (harmonicH0Pos_eq hy).symm
  have et : stepVar P W β a t (harmonicH0 β) x = stepVar P W β a t (harmonicH0Pos β) x :=
    funext fun ω => stepVar_congr_pos β a ht hpos x ω
  have es : stepVar P W β a s (harmonicH0 β) x = stepVar P W β a s (harmonicH0Pos β) x :=
    funext fun ω => stepVar_congr_pos β a hs hpos x ω
  rw [et, es]
  have hint : ∀ u, 0 ≤ u → Integrable (stepVar P W β a u (harmonicH0Pos β) x) P := fun u hu =>
    integrable_of_abs_le (measurable_stepVar β a hu (measurable_harmonicH0Pos β) x)
      (abs_stepVar_harmonicH0Pos_le hβ a u x)
  have hharm : ∀ y, 0 < y → killedOpR d β (t - s) (harmonicH0Pos β) y = harmonicH0Pos β y :=
    fun _ hy => killedOpR_harmonicH0Pos hβd hy (sub_nonneg.2 hst)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MinkowskiContent.Field.filt_le s) (hint t ht)
    (fun A _ _ => (hint s hs).integrableOn) (fun A hA _ => ?_)
    (measurable_stepVar_filt hW β a hs le_rfl (measurable_harmonicH0Pos β) x).aestronglyMeasurable).symm
  have hAm : MeasurableSet A := MinkowskiContent.Field.filt_le s _ hA
  have h := integral_mul_stepVar_eq hW β a hs hst x (measurable_harmonicH0Pos β) (abs_harmonicH0Pos_le hβ)
    (Z := A.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hA) (K := 1) (abs_indicator_one_le A)
  have e : stepVar P W β a s (killedOpR d β (t - s) (harmonicH0Pos β)) x = stepVar P W β a s (harmonicH0Pos β) x :=
    funext fun ω => stepVar_congr_pos β a hs hharm x ω
  simp_rw [indicator_one_mul_eq] at h
  rw [e] at h
  rw [← integral_indicator hAm, ← integral_indicator hAm]
  exact h.symm

/-- **Node `lem10.1#martingale-property`**: `E[H^a_t(w) | 𝓕_s] = H^a_s(w)` a.s. for `0 ≤ s ≤ t` (integrable Borel
`w`, in particular every bounded compactly supported Borel `w`). -/
theorem condExp_occ_harmonicH0_eq (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    P[occ P W β a t (harmonicH0 β) w | filt P W s] =ᵐ[P] occ P W β a s (harmonicH0 β) w := by
  have ht : 0 ≤ t := hs.trans hst
  have h : P[occ P W β a (max t 0) (harmonicH0Pos β) w | filtPos P W s] =ᵐ[P]
      occ P W β a (max s 0) (harmonicH0Pos β) w :=
    (martingale_occ_harmonicH0Pos hW hβ hβd a hwm hw).condExp_ae_eq hst
  have e1 : occ P W β a (max t 0) (harmonicH0Pos β) w = occ P W β a t (harmonicH0 β) w :=
    funext fun ω => by rw [max_eq_left ht, occ_harmonicH0_eq_pos β a ht]
  have e2 : occ P W β a (max s 0) (harmonicH0Pos β) w = occ P W β a s (harmonicH0 β) w :=
    funext fun ω => by rw [max_eq_left hs, occ_harmonicH0_eq_pos β a hs]
  have e3 : (filtPos P W) s = filt P W s := by
    show filt P W (max s 0) = filt P W s
    rw [max_eq_left hs]
  rw [e1, e2, e3] at h
  exact h

/-- **The martingale mean**: `E H^a_t(w) = h₀(a) ∫ w` (`a > 0`, `t ≥ 0`, integrable Borel `w`). -/
theorem integral_occ_harmonicH0 (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) :
    ∫ ω, occ P W β a t (harmonicH0 β) w ω ∂P = harmonicH0 β a * ∫ x, w x := by
  have := hW.isProbabilityMeasure
  have h := setIntegral_occ_harmonicH0Pos_eq hW hβ hβd a le_rfl ht hwm hw (A := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  simp_rw [occ_harmonicH0_eq_pos (P := P) (W := W) β a ht, h, occ_harmonicH0Pos_zero β ha w]
  rw [integral_const, probReal_univ, one_smul]

end CondExp

/-- A bounded Borel function with compact support is integrable. -/
theorem integrable_of_abs_le_of_hasCompactSupport {d : ℕ} {w : Rd d → ℝ} (hwm : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) : Integrable w := by
  refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport w)).1 ?_
  exact Measure.integrableOn_of_bounded hwc.isCompact.measure_lt_top.ne hwm.aestronglyMeasurable
    (M := C) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-! ## Real-time convergence and the headline (early start, plan rule D-6)

The hypothesis `hCT` below is P-CT's headline `CriticalCase.Prob.ae_tendsto_of_continuous_martingale` (plan
`planning/PACKETS-MK.md`, packet P-CT), copied verbatim except that its sample space lives in the universe `u` of the
white-noise space (a `Type*` binder inside a hypothesis would be a second, unrelated universe). -/

universe u

/-- **Node `lem10.1#fixed-test-convergence`** (conditional on P-CT's headline): for every bounded compactly supported
Borel `w`, `H^a_t(w)` converges almost surely and in `L²` as real `t → ∞`. -/
theorem exists_tendsto_occ_harmonicH0_of_ct {d : ℕ} {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a)
    (hCT : ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ)
      (hc : ∀ ω, Continuous fun t => M t ω) (hL2 : ∀ t, MemLp (M t) 2 μ) {C : ℝ}
      (hC : ∀ t, ∫ ω, M t ω ^ 2 ∂μ ≤ C),
      ∃ M' : Ω → ℝ, MemLp M' 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω))) ∧
        Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0))
    {w : Rd d → ℝ} (hwm : Measurable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) (hwc : HasCompactSupport w) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ => occ P W β a t (harmonicH0 β) w ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun t : ℝ => eLpNorm (occ P W β a t (harmonicH0 β) w - L) 2 P) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hw : Integrable w := integrable_of_abs_le_of_hasCompactSupport hwm hCw hwc
  set M : ℝ → Ω → ℝ := fun t => occ P W β a (max t 0) (harmonicH0Pos β) w with hMdef
  have hL2 : ∀ t, MemLp (M t) 2 P := fun t =>
    MemLp.of_bound (measurable_occ β a (le_max_right t 0) (measurable_harmonicH0Pos β) hwm).aestronglyMeasurable
      _ (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_occ_harmonicH0Pos_le hβ a _ hw ω)
  obtain ⟨L, hLm, hconv, hL2conv⟩ := hCT (martingale_occ_harmonicH0Pos hW hβ hβd a hwm hw)
    (continuous_occ_harmonicH0Pos hβ ha hwm hw) hL2
    (C := (harmonicH0 β a * ∫ x, w x) ^ 2 + harmL2ConstCrit d β a * Cw * ∫ x, |w x|)
    (fun t => integral_sq_occ_harmonicH0Pos_le hW hβ hβd ha hwm hw hCw (le_max_right t 0))
  have hev : ∀ᶠ t in atTop, M t = occ P W β a t (harmonicH0 β) w := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    funext ω
    show occ P W β a (max t 0) (harmonicH0Pos β) w ω = _
    rw [max_eq_left ht, occ_harmonicH0_eq_pos β a ht]
  refine ⟨L, hLm, ?_, ?_⟩
  · filter_upwards [hconv] with ω hω
    exact hω.congr' (hev.mono fun t ht => congrFun ht ω)
  · exact hL2conv.congr' (hev.mono fun t ht => congrArg (fun f => eLpNorm (f - L) 2 P) ht)

/-- CH-L101 with P-CT's headline as a hypothesis (the only predecessor statement the proof uses). The limit is
`Hinf w ω = limUnder atTop (n ↦ H^a_n(w)(ω))`. -/
theorem exists_isHarmLimCrit_of_ct {d : ℕ} {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a)
    (hCT : ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ)
      (hc : ∀ ω, Continuous fun t => M t ω) (hL2 : ∀ t, MemLp (M t) 2 μ) {C : ℝ}
      (hC : ∀ t, ∫ ω, M t ω ^ 2 ∂μ ≤ C),
      ∃ M' : Ω → ℝ, MemLp M' 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω))) ∧
        Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0)) :
    ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf ∧
      ∀ w : Rd d → ℝ, Measurable w → Measurable (Hinf w) := by
  have hh0m : Measurable (harmonicH0 β) := by unfold harmonicH0; fun_prop
  refine ⟨fun w ω => limUnder atTop (fun n : ℕ => occ P W β a n (harmonicH0 β) w ω), ?_, fun w hwm => ?_⟩
  · intro w hwm ⟨Cw, hCw⟩ hwc
    obtain ⟨L, -, hconv, -⟩ := exists_tendsto_occ_harmonicH0_of_ct hβ hβd hW ha hCT hwm hCw hwc
    filter_upwards [hconv] with ω h1
    have h2 : Tendsto (fun n : ℕ => occ P W β a n (harmonicH0 β) w ω) atTop (𝓝 (L ω)) :=
      h1.comp tendsto_natCast_atTop_atTop
    rw [h2.limUnder_eq]
    exact h1
  · exact (StronglyMeasurable.limUnder fun n : ℕ =>
      (measurable_occ β a (Nat.cast_nonneg n) hh0m hwm).stronglyMeasurable).measurable

/-- **Graph-contract form of Lemma 10.1 at δ = 0** (nodes `MK:lem10.1` conclusion clauses,
`#fixed-test-convergence`, `#l2-bounded` (`L²` clause); blueprint `CHAOS.md` §4.6 form), conditional on P-CT's headline:
one limit `Hinf`, measurable for every Borel `w`, with `IsHarmLimCrit`, and for every bounded compactly supported Borel `w`:
`Hinf w ∈ L²`, `H^a_t(w) → Hinf w` in `L²`, and `E Hinf(w) = h₀(a) ∫ w`. -/
theorem exists_isHarmLimCrit_l2_mean_of_ct {d : ℕ} {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a)
    (hCT : ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ)
      (hc : ∀ ω, Continuous fun t => M t ω) (hL2 : ∀ t, MemLp (M t) 2 μ) {C : ℝ}
      (hC : ∀ t, ∫ ω, M t ω ^ 2 ∂μ ≤ C),
      ∃ M' : Ω → ℝ, MemLp M' 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω))) ∧
        Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0)) :
    ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf ∧
      (∀ w : Rd d → ℝ, Measurable w → Measurable (Hinf w)) ∧
      ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
        MemLp (Hinf w) 2 P ∧
        Tendsto (fun t : ℝ => eLpNorm (occ P W β a t (harmonicH0 β) w - Hinf w) 2 P) atTop (𝓝 0) ∧
        ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x := by
  have := hW.isProbabilityMeasure
  obtain ⟨Hinf, hH, hHm⟩ := exists_isHarmLimCrit_of_ct hβ hβd hW ha hCT
  refine ⟨Hinf, hH, hHm, fun w hwm ⟨Cw, hCw⟩ hwc => ?_⟩
  have hw : Integrable w := integrable_of_abs_le_of_hasCompactSupport hwm hCw hwc
  obtain ⟨L, hLm, hconv, hL2⟩ := exists_tendsto_occ_harmonicH0_of_ct hβ hβd hW ha hCT hwm hCw hwc
  have hae : L =ᵐ[P] Hinf w := by
    filter_upwards [hconv, hH w hwm ⟨Cw, hCw⟩ hwc] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have hH2 : MemLp (Hinf w) 2 P := hLm.ae_eq hae
  have hL2' : Tendsto (fun t : ℝ => eLpNorm (occ P W β a t (harmonicH0 β) w - Hinf w) 2 P) atTop (𝓝 0) := by
    refine hL2.congr' (Eventually.of_forall fun t => eLpNorm_congr_ae ?_)
    filter_upwards [hae] with ω hω
    simp only [Pi.sub_apply, hω]
  refine ⟨hH2, hL2', ?_⟩
  -- the mean: `L¹` convergence of `H^a_t(w)` (from `L²`) and the constant martingale mean
  have hmeas : ∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (occ P W β a t (harmonicH0 β) w - Hinf w) P := fun t ht =>
    ((measurable_occ β a ht (show Measurable (harmonicH0 β) by unfold harmonicH0; fun_prop) hwm).sub
      (hHm w hwm)).aestronglyMeasurable
  have hL1 : Tendsto (fun t : ℝ => eLpNorm (occ P W β a t (harmonicH0 β) w - Hinf w) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2' (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hmeas t ht)
  have hint : ∀ᶠ t in atTop, Integrable (occ P W β a t (harmonicH0 β) w) P := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have e : occ P W β a t (harmonicH0 β) w = occ P W β a t (harmonicH0Pos β) w :=
      funext fun ω => occ_harmonicH0_eq_pos β a ht w ω
    rw [e]; exact integrable_occ_harmonicH0Pos hW hβ a ht hwm hw
  have hlim := tendsto_integral_of_L1' (Hinf w) hH2.aestronglyMeasurable hint hL1
  have hconst : ∀ᶠ t in atTop, ∫ ω, occ P W β a t (harmonicH0 β) w ω ∂P = harmonicH0 β a * ∫ x, w x := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact integral_occ_harmonicH0 hW hβ hβd ha ht hwm hw
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))

/-- **The mean identity for every martingale limit** (the binder `hMean` of CH-NU's `exists_barrierLimit_of`), conditional
on P-CT's headline: for every `Hinf` with `IsHarmLimCrit` and every bounded compactly supported Borel `w`,
`E Hinf(w) = h₀(a) ∫ w` (limits agree almost surely). -/
theorem forall_integral_isHarmLimCrit_eq_of_ct {d : ℕ} {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a)
    (hCT : ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ)
      (hc : ∀ ω, Continuous fun t => M t ω) (hL2 : ∀ t, MemLp (M t) 2 μ) {C : ℝ}
      (hC : ∀ t, ∫ ω, M t ω ^ 2 ∂μ ≤ C),
      ∃ M' : Ω → ℝ, MemLp M' 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω))) ∧
        Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0)) :
    ∀ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf → ∀ w : Rd d → ℝ, Measurable w →
      (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w → ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x := by
  obtain ⟨Hinf₀, hH₀, -, hprop⟩ := exists_isHarmLimCrit_l2_mean_of_ct hβ hβd hW ha hCT
  intro Hinf hH w hwm hwb hwc
  rw [← (hprop w hwm hwb hwc).2.2]
  refine integral_congr_ae ?_
  filter_upwards [hH w hwm hwb hwc, hH₀ w hwm hwb hwc] with ω h1 h2
  exact tendsto_nhds_unique h1 h2

section Headline

variable {d : ℕ}

/-- **CH-L101 headline, conditional form** (early start, plan rule D-6; Lemma 10.1 martingale part at δ = 0). The
predecessor CH-DEF has landed (its definitions are imported; its headline is not needed by this proof), so the only extra
hypothesis is `hCT` = P-CT's headline `CriticalCase.Prob.ae_tendsto_of_continuous_martingale` (plan
`planning/PACKETS-MK.md`; sample spaces in the universe `u` of `Ω`). -/
theorem exists_isHarmLimCrit_of [NeZero d] (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a)
    (hCT : ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {ℱ : Filtration ℝ m0} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ)
      (hc : ∀ ω, Continuous fun t => M t ω) (hL2 : ∀ t, MemLp (M t) 2 μ) {C : ℝ}
      (hC : ∀ t, ∫ ω, M t ω ^ 2 ∂μ ≤ C),
      ∃ M' : Ω → ℝ, MemLp M' 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t => M t ω) atTop (𝓝 (M' ω))) ∧
        Tendsto (fun t => eLpNorm (M t - M') 2 μ) atTop (𝓝 0)) :
    ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf ∧ ∀ w : Rd d → ℝ, Measurable w → Measurable (Hinf w) :=
  exists_isHarmLimCrit_of_ct hβ hβd hW ha hCT

/-! ## Unconditional forms (P-CT landed: `CriticalCase.Prob.ae_tendsto_of_continuous_martingale`) -/

/-- **CH-L101 headline** (Lemma 10.1 martingale part at δ = 0). -/
theorem exists_isHarmLimCrit [NeZero d] (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a) :
    ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf ∧ ∀ w : Rd d → ℝ, Measurable w → Measurable (Hinf w) := by
  exact exists_isHarmLimCrit_of hd hβ hβd hW ha
    CriticalCase.Prob.ae_tendsto_of_continuous_martingale

/-- **Node `MK:lem10.1#fixed-test-convergence`** (unconditional): for every bounded compactly supported Borel `w`,
`H^a_t(w)` converges almost surely and in `L²` as real `t → ∞`. -/
theorem exists_tendsto_occ_harmonicH0 {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a) {w : Rd d → ℝ} (hwm : Measurable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) (hwc : HasCompactSupport w) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ => occ P W β a t (harmonicH0 β) w ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun t : ℝ => eLpNorm (occ P W β a t (harmonicH0 β) w - L) 2 P) atTop (𝓝 0) :=
  exists_tendsto_occ_harmonicH0_of_ct hβ hβd hW ha
    CriticalCase.Prob.ae_tendsto_of_continuous_martingale hwm hCw hwc

/-- **Graph-contract form of Lemma 10.1 at δ = 0** (unconditional; node `MK:lem10.1` conclusion clauses,
`#fixed-test-convergence`, `#l2-bounded` `L²` clause; blueprint `CHAOS.md` §4.6): one limit `Hinf`, measurable for every
Borel `w`, with `IsHarmLimCrit`, and for every bounded compactly supported Borel `w`: `Hinf w ∈ L²`, `H^a_t(w) → Hinf w`
in `L²`, and `E Hinf(w) = h₀(a) ∫ w`. -/
theorem exists_isHarmLimCrit_l2_mean {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a) :
    ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf ∧
      (∀ w : Rd d → ℝ, Measurable w → Measurable (Hinf w)) ∧
      ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
        MemLp (Hinf w) 2 P ∧
        Tendsto (fun t : ℝ => eLpNorm (occ P W β a t (harmonicH0 β) w - Hinf w) 2 P) atTop (𝓝 0) ∧
        ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x :=
  exists_isHarmLimCrit_l2_mean_of_ct hβ hβd hW ha
    CriticalCase.Prob.ae_tendsto_of_continuous_martingale

/-- **The mean identity for every martingale limit** (unconditional; CH-NU's binder `hMean`): for every `Hinf` with
`IsHarmLimCrit` and every bounded compactly supported Borel `w`, `E Hinf(w) = h₀(a) ∫ w`. -/
theorem forall_integral_isHarmLimCrit_eq {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a) :
    ∀ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf → ∀ w : Rd d → ℝ, Measurable w →
      (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w → ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x :=
  forall_integral_isHarmLimCrit_eq_of_ct hβ hβd hW ha
    CriticalCase.Prob.ae_tendsto_of_continuous_martingale

end Headline

end CriticalCase.Chaos
