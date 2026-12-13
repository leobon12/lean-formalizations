import CriticalCase.MK.Gauss.Chaining
import CriticalCase.MK.Gauss.Tilt
import Mathlib.Probability.BrownianMotion.Basic

/-!
# OT (MK (6.2)): the oscillation-tilting comparison for killed Brownian weights

Packet OT of `planning/PACKETS-MK.md` (headline `lintegral_exp_sup_killed_le`, graph contract decision A27). Graph nodes:
`MK:eq6.2`, `#chaining-decomposition` (in `Chaining.lean`), `#level-holder` and `#per-level-tilt` (in `Tilt.lean`),
`#uniform-finite-M`, `#deterministic-mean`, `#finite-tuple` (here). Route: MK l. 584–622 / blueprint MK-B §3.1.

* `forall_le_iff_forall_tGrid`: for a continuous path the barrier event on `[0, T]` is the event along the rational grid
  `τ_T(q) = min(T, q⁺)` (which contains `T`).
* `lintegral_killed_prod_le_uniform` (node `#uniform-finite-M`): for a centred measurable Gaussian process on the countable
  index set `Idx k d = ℚ ⊕ (Fin k × Lab d)` (rational times; chaining labels of `k` fields), with level-`m` pair families of
  size `≤ (B 2^m)^d` whose increments have variance `≤ C (L 2^{-m})²` and covariance `≤ C L 2^{-m}` with every sampled time,
  and base values of variance `≤ C` and covariance `≤ C`: the killed expectation of `Π_i e^{λ|base_i|} Π_{m ≤ N} e^{λ M_{i,m}}`
  is at most `C_* E[F_A]`, with `A`, `C_*` independent of `N` (and of `a`, `T`, `f` beyond `c`). Weights `wb` (base) and
  `wb r_m`, `r_m = (1 − 2^{-1/2}) 2^{-m/2}` (levels), `wb = 1/(2k + 2)`; per-factor bounds by the per-level tilts.
* `lintegral_exp_sup_killed_le` (**headline**, node `#finite-tuple`): reduction to a measurable modification on `Idx k d`
  (a countable index set, so all modifications agree almost surely), pathwise chaining for every sample, monotone
  convergence in the depth `N`.
* `lintegral_exp_sup_killed_le_mean` (node `#deterministic-mean`), `lintegral_exp_sup_killed_le_one` (node `eq6.2`): the
  one-field instances.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd)

namespace CriticalCase.MK.Gauss

variable {d : ℕ}

/-! ### The rational time grid -/

/-- Rational sampling times `τ_T(q) = min(T, q⁺) ∈ [0, T]`. -/
def tGrid (T : ℝ≥0) (q : ℚ) : ℝ≥0 := min T (Real.toNNReal q)

/-- A rational label of the end time: `τ_T(qEnd T) = T`. -/
def qEnd (T : ℝ≥0) : ℚ := (⌈(T : ℝ)⌉₊ : ℚ)

theorem tGrid_le (T : ℝ≥0) (q : ℚ) : tGrid T q ≤ T := min_le_left _ _

theorem tGrid_qEnd (T : ℝ≥0) : tGrid T (qEnd T) = T := by
  unfold tGrid qEnd
  refine min_eq_left ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  push_cast
  exact Nat.le_ceil _

/-- For a continuous path, the barrier event on `[0, T]` equals the barrier event along the rational grid. -/
theorem forall_le_iff_forall_tGrid {T : ℝ≥0} {y : ℝ≥0 → ℝ} (hy : Continuous y) (A : ℝ) :
    (∀ t ≤ T, -A ≤ y t) ↔ ∀ q : ℚ, -A ≤ y (tGrid T q) := by
  refine ⟨fun h q => h _ (tGrid_le T q), fun h t ht => ?_⟩
  have hc : Continuous fun r : ℝ => y (min T (Real.toNNReal r)) :=
    hy.comp (continuous_const.min continuous_real_toNNReal)
  have hcl : IsClosed {r : ℝ | -A ≤ y (min T (Real.toNNReal r))} := isClosed_le continuous_const hc
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {r : ℝ | -A ≤ y (min T (Real.toNNReal r))} := by
    rintro _ ⟨q, rfl⟩
    exact h q
  have hall := hcl.closure_subset_iff.2 hsub
  rw [Rat.denseRange_cast.closure_range] at hall
  have := hall (Set.mem_univ (t : ℝ))
  simp only [Set.mem_ofPred_eq, Real.toNNReal_coe, min_eq_right ht] at this
  exact this

/-! ### Series bounds for the weights `r_m = (1 − q) q^m` -/

theorem sum_geom_weights_le {q : ℝ} (hq0 : 0 ≤ q) (n : ℕ) :
    ∑ m ∈ Finset.range n, (1 - q) * q ^ m ≤ 1 := by
  rw [← Finset.mul_sum]
  have h := geom_sum_mul q n
  have hpow : 0 ≤ q ^ n := pow_nonneg hq0 n
  nlinarith [h]

theorem sum_mul_geom_weights_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, (1 - q) * ((m : ℝ) * q ^ m) ≤ q / (1 - q) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hs : Summable fun m : ℕ => (m : ℝ) * q ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h1 : ∑ m ∈ Finset.range n, (m : ℝ) * q ^ m ≤ q / (1 - q) ^ 2 := by
    rw [← tsum_coe_mul_geometric_of_norm_lt_one hn]
    exact hs.sum_le_tsum _ fun m _ => mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hq0 m)
  rw [← Finset.mul_sum]
  have h1q : 0 < 1 - q := by linarith
  calc (1 - q) * ∑ m ∈ Finset.range n, (m : ℝ) * q ^ m ≤ (1 - q) * (q / (1 - q) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 h1q.le
    _ = q / (1 - q) := by field_simp

theorem ofReal_exp_rpow (u p : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal (Real.exp u) ^ p = ENNReal.ofReal (Real.exp (u * p)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos u).le hp, ← Real.exp_mul]

/-! ### Constants of the finite-depth bound -/

/-- `q = 2^{-1/2}`: the level weights are `r_m = (1 − q) q^m`, proportional to `2^{-m/2}` (MK l. 590). -/
def qW : ℝ := (√(2 : ℝ))⁻¹

theorem one_lt_sqrt_two : (1 : ℝ) < √(2 : ℝ) := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem qW_pos : 0 < qW := by unfold qW; positivity

theorem qW_lt_one : qW < 1 := inv_lt_one_of_one_lt₀ one_lt_sqrt_two

theorem one_le_two_mul_qW : 1 ≤ 2 * qW := by
  have hsq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √(2 : ℝ) := by positivity
  have h1 := one_lt_sqrt_two
  unfold qW
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
  nlinarith

/-- The base weight `1/(2k + 2)` of each field. -/
def wB (k : ℕ) : ℝ := 1 / (2 * k + 2)

theorem wB_pos (k : ℕ) : 0 < wB k := by unfold wB; positivity

/-- Hölder weights: `wB` for the base factor (`none`) and `wB r_m` for the level-`m` factor (`some m`). -/
def wt (k : ℕ) : Option ℕ → ℝ
  | none => wB k
  | some m => wB k * ((1 - qW) * qW ^ m)

theorem wt_pos (k : ℕ) (o : Option ℕ) : 0 < wt k o := by
  cases o with
  | none => exact wB_pos k
  | some m => exact mul_pos (wB_pos k) (mul_pos (by linarith [qW_lt_one]) (pow_pos qW_pos m))

/-- The tilt scale `β = λ L / (wB (1 − q))` bounding every `θ_m L 2^{-m}`. -/
def betaC (k : ℕ) (lam L : ℝ) : ℝ := lam * L / (wB k * (1 - qW))

/-- The shift `A = σ C β`. -/
def shiftA (k : ℕ) (lam L Cc σ : ℝ) : ℝ := σ * (Cc * betaC k lam L)

/-- The level normalizing exponent `β² C/2 + cσβC`. -/
def levE0 (k : ℕ) (lam L Cc σ c : ℝ) : ℝ := betaC k lam L ^ 2 * Cc / 2 + c * (σ * (betaC k lam L * Cc))

/-- Per-factor constants: `2 e^{θ_b² C/2 + cσθ_b C}` (base) and `2 (B 2^m)^d e^{levE0}` (level `m`). -/
def Kc (k d : ℕ) (B lam L Cc σ c : ℝ) : Option ℕ → ℝ
  | none => 2 * Real.exp ((lam / wB k) ^ 2 * Cc / 2 + c * (σ * ((lam / wB k) * Cc)))
  | some m => 2 * (B * 2 ^ m) ^ d * Real.exp (levE0 k lam L Cc σ c)

theorem Kc_pos (k d : ℕ) {B : ℝ} (hB : 1 ≤ B) (lam L Cc σ c : ℝ) (o : Option ℕ) : 0 < Kc k d B lam L Cc σ c o := by
  cases o with
  | none => exact mul_pos two_pos (Real.exp_pos _)
  | some m => exact mul_pos (mul_pos two_pos (pow_pos (by positivity) _)) (Real.exp_pos _)

/-- The exponent `ℓ = k wB (log K_b + a₀ + a₁ q/(1 − q))` of the final constant `C_* = e^ℓ`. -/
def ellC (k d : ℕ) (B lam L Cc σ c : ℝ) : ℝ :=
  k * (wB k * (Real.log (Kc k d B lam L Cc σ c none) +
    (Real.log 2 + d * Real.log B + levE0 k lam L Cc σ c) + d * Real.log 2 * (qW / (1 - qW))))

theorem sum_wt_le (k N : ℕ) : ∑ o ∈ Finset.insertNone (Finset.range (N + 1)), wt k o ≤ 2 * wB k := by
  rw [Finset.sum_insertNone]
  simp only [wt]
  rw [← Finset.mul_sum]
  have h1 := sum_geom_weights_le qW_pos.le (N + 1)
  have h2 := wB_pos k
  nlinarith

theorem card_mul_two_wB_le (k : ℕ) : (k : ℝ) * (2 * wB k) ≤ 1 := by
  unfold wB
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [show (k : ℝ) * (2 * (1 / (2 * k + 2))) = k / (k + 1) by field_simp, div_le_one (by positivity)]
  linarith

theorem betaC_nonneg (k : ℕ) {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) : 0 ≤ betaC k lam L := by
  have hw := wB_pos k
  have hq := qW_lt_one
  unfold betaC
  refine div_nonneg (mul_nonneg hlam hL) (mul_nonneg hw.le ?_)
  linarith

theorem lam_div_wB_le_betaC (k : ℕ) {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 1 ≤ L) : lam / wB k ≤ betaC k lam L := by
  have hw := wB_pos k
  have hq := qW_lt_one
  have hq0 := qW_pos
  unfold betaC
  rw [div_le_div_iff₀ hw (mul_pos hw (by linarith))]
  have h1 : wB k * (1 - qW) ≤ wB k * L := mul_le_mul_of_nonneg_left (by linarith) hw.le
  have h2 : lam * (wB k * (1 - qW)) ≤ lam * (wB k * L) := mul_le_mul_of_nonneg_left h1 hlam
  linarith

theorem theta_level_le (k : ℕ) {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (m : ℕ) :
    lam / wt k (some m) * (L / 2 ^ m) ≤ betaC k lam L := by
  have hw := wB_pos k
  have hq := qW_lt_one
  have hq0 := qW_pos
  have he : lam / wt k (some m) * (L / 2 ^ m) = betaC k lam L / (2 * qW) ^ m := by
    simp only [wt, betaC]
    rw [mul_pow]
    have : (1 - qW) ≠ 0 := by linarith
    field_simp
  rw [he]
  exact div_le_self (betaC_nonneg k hlam hL) (one_le_pow₀ one_le_two_mul_qW)

theorem log_Kc_some (k d : ℕ) {B : ℝ} (hB : 1 ≤ B) (lam L Cc σ c : ℝ) (m : ℕ) :
    Real.log (Kc k d B lam L Cc σ c (some m)) =
      (Real.log 2 + d * Real.log B + levE0 k lam L Cc σ c) + d * Real.log 2 * m := by
  have hB0 : 0 < B := by linarith
  simp only [Kc]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul two_ne_zero (by positivity), Real.log_exp,
    Real.log_pow, Real.log_mul hB0.ne' (by positivity), Real.log_pow]
  ring

theorem levE0_nonneg (k : ℕ) {lam L Cc σ c : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hCc : 0 ≤ Cc) (hσ : 0 ≤ σ)
    (hc : 0 ≤ c) : 0 ≤ levE0 k lam L Cc σ c := by
  have := betaC_nonneg k hlam hL
  unfold levE0
  positivity

/-- **The summability of `Σ_m r_m log C_m`** (MK l. 612–618): `Σ_{o} log K_o · w_o ≤ wB (log K_b + a₀ + a₁ q/(1 − q))`. -/
theorem sum_log_Kc_mul_wt_le (k d : ℕ) {B lam L Cc σ c : ℝ} (hB : 1 ≤ B) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hCc : 0 ≤ Cc) (hσ : 0 ≤ σ) (hc : 0 ≤ c) (N : ℕ) :
    ∑ o ∈ Finset.insertNone (Finset.range (N + 1)), Real.log (Kc k d B lam L Cc σ c o) * wt k o ≤
      wB k * (Real.log (Kc k d B lam L Cc σ c none) +
        (Real.log 2 + d * Real.log B + levE0 k lam L Cc σ c) + d * Real.log 2 * (qW / (1 - qW))) := by
  set a₀ : ℝ := Real.log 2 + d * Real.log B + levE0 k lam L Cc σ c with ha₀
  set a₁ : ℝ := d * Real.log 2 with ha₁
  have ha₀0 : 0 ≤ a₀ := by
    have := Real.log_nonneg hB
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := levE0_nonneg k hlam hL hCc hσ hc
    positivity
  have ha₁0 : 0 ≤ a₁ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  rw [Finset.sum_insertNone]
  have hlog : ∀ m ∈ Finset.range (N + 1), Real.log (Kc k d B lam L Cc σ c (some m)) * wt k (some m) =
      wB k * (a₀ * ((1 - qW) * qW ^ m) + a₁ * ((1 - qW) * ((m : ℝ) * qW ^ m))) := by
    intro m _
    rw [log_Kc_some k d hB, wt]
    ring
  have e : ∑ m ∈ Finset.range (N + 1), wB k * (a₀ * ((1 - qW) * qW ^ m) + a₁ * ((1 - qW) * ((m : ℝ) * qW ^ m))) =
      wB k * (a₀ * ∑ m ∈ Finset.range (N + 1), (1 - qW) * qW ^ m +
        a₁ * ∑ m ∈ Finset.range (N + 1), (1 - qW) * ((m : ℝ) * qW ^ m)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hlog, e]
  have g1 := sum_geom_weights_le qW_pos.le (N + 1)
  have g2 := sum_mul_geom_weights_le qW_pos.le qW_lt_one (N + 1)
  have h3 : a₀ * ∑ m ∈ Finset.range (N + 1), (1 - qW) * qW ^ m +
      a₁ * ∑ m ∈ Finset.range (N + 1), (1 - qW) * ((m : ℝ) * qW ^ m) ≤ a₀ + a₁ * (qW / (1 - qW)) := by
    have := mul_le_mul_of_nonneg_left g1 ha₀0
    have := mul_le_mul_of_nonneg_left g2 ha₁0
    linarith
  have hw := wB_pos k
  simp only [wt]
  have := mul_le_mul_of_nonneg_left h3 hw.le
  linarith

/-! ### The uniform finite-depth bound (node `MK:eq6.2#uniform-finite-M`) -/

/-- Countable index set: rational times, and the chaining labels of the `k` fields. -/
abbrev Idx (k d : ℕ) : Type := ℚ ⊕ (Fin k × Lab d)

/-- Exponent of the factor `(i, o)` of the depth-`N` product: `|Z(i, ∘)|` (`o = none`) or `M_{i,m}` (`o = some m`). -/
def facY {Ω : Type*} {k : ℕ} (Z : Idx k d → Ω → ℝ) (E : Fin k → ℕ → Finset (Lab d × Lab d))
    (j : Fin k × Option ℕ) (ω : Ω) : ℝ :=
  Option.elim j.2 (|Z (Sum.inr (j.1, none)) ω|) fun m => lvlMax (fun o => Z (Sum.inr (j.1, o)) ω) (E j.1 m)

section Factors

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ} {Z : Idx k d → Ω → ℝ}
  (hZ : IsGaussianProcess Z P) (hZm : ∀ j, Measurable (Z j)) (hZc : ∀ j, ∫ ω, Z j ω ∂P = 0)
  (τ : ℚ → ℝ) (qT : ℚ) (a μd TT : ℝ) (f : ℝ → ℝ)

include hZm in
theorem measurable_facY (E : Fin k → ℕ → Finset (Lab d × Lab d)) (j : Fin k × Option ℕ) :
    Measurable (facY Z E j) := by
  rcases j with ⟨i, _ | m⟩
  · exact (hZm _).abs
  · show Measurable fun ω => ((((E i m).sup fun e => ‖Z (Sum.inr (i, e.1)) ω - Z (Sum.inr (i, e.2)) ω‖₊ : ℝ≥0)) : ℝ)
    refine measurable_coe_nnreal_real.comp ?_
    induction (E i m) using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact measurable_const
    | insert e S _ ih =>
      simp only [Finset.sup_insert]
      exact (((hZm _).sub (hZm _)).nnnorm).sup ih

include hZ hZm hZc in
/-- **Per-factor bound** (the tilts of node `MK:eq6.2#per-level-tilt` with the weights of `#level-holder`):
`E[F_0 (e^{λ Y_j})^{1/w_j}] ≤ K_j E[F_A]` for every factor `j`. -/
theorem factor_le {B L Cc σ lam c : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hCc : 0 ≤ Cc) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 ≤ c) (hfm : Measurable f) (hfpos : ∀ y, 0 < f y)
    (hfl : ∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|)
    (E : Fin k → ℕ → Finset (Lab d × Lab d)) (hEne : ∀ i m, (E i m).Nonempty)
    (hEcard : ∀ i m, ((E i m).card : ℝ) ≤ (B * 2 ^ m) ^ d)
    (hvb : ∀ i, ∫ ω, Z (Sum.inr (i, none)) ω ^ 2 ∂P ≤ Cc)
    (hbb : ∀ i q, |∫ ω, Z (Sum.inl q) ω * Z (Sum.inr (i, none)) ω ∂P| ≤ Cc)
    (hvp : ∀ i m, ∀ e ∈ E i m, ∫ ω, (Z (Sum.inr (i, e.1)) ω - Z (Sum.inr (i, e.2)) ω) ^ 2 ∂P ≤ Cc * (L / 2 ^ m) ^ 2)
    (hbp : ∀ i m, ∀ e ∈ E i m, ∀ q,
      |∫ ω, Z (Sum.inl q) ω * (Z (Sum.inr (i, e.1)) ω - Z (Sum.inr (i, e.2)) ω) ∂P| ≤ Cc * (L / 2 ^ m))
    (j : Fin k × Option ℕ) :
    ∫⁻ ω, killedFun Sum.inl τ qT a σ μd TT 0 f (fun j => Z j ω) *
        ENNReal.ofReal (Real.exp (lam * facY Z E j ω)) ^ (1 / wt k j.2) ∂P ≤
      ENNReal.ofReal (Kc k d B lam L Cc σ c j.2) *
        ∫⁻ ω, killedFun Sum.inl τ qT a σ μd TT (shiftA k lam L Cc σ) f (fun j => Z j ω) ∂P := by
  have hβ0 := betaC_nonneg k hlam.le (by linarith : (0 : ℝ) ≤ L)
  have hmono : ∀ A', A' ≤ shiftA k lam L Cc σ →
      ∫⁻ ω, killedFun Sum.inl τ qT a σ μd TT A' f (fun j => Z j ω) ∂P ≤
        ∫⁻ ω, killedFun Sum.inl τ qT a σ μd TT (shiftA k lam L Cc σ) f (fun j => Z j ω) ∂P := fun A' hA' =>
    lintegral_mono fun ω => killedFun_anti Sum.inl τ qT a σ μd TT f hA' _
  rcases j with ⟨i, _ | m⟩
  · -- the base factor
    have hθ := lam_div_wB_le_betaC k hlam.le hL
    have hrw : ∀ ω, killedFun Sum.inl τ qT a σ μd TT 0 f (fun j => Z j ω) *
        ENNReal.ofReal (Real.exp (lam * facY Z E (i, none) ω)) ^ (1 / wt k none) =
          killedFun Sum.inl τ qT a σ μd TT 0 f (fun j => Z j ω) *
            ENNReal.ofReal (Real.exp ((lam / wB k) * |Z (Sum.inr (i, none)) ω|)) := by
      intro ω
      rw [ofReal_exp_rpow _ _ (by have := wB_pos k; simp only [wt]; positivity)]
      simp only [facY, wt, Option.elim]
      congr 3
      ring
    simp_rw [hrw]
    refine (lintegral_killedFun_mul_exp_abs_le hZ hZm hZc Sum.inl τ qT a σ μd TT f hc hσ hfm hfpos hfl 0
      (Sum.inr (i, none)) (θ := lam / wB k) (div_pos hlam (wB_pos k)).le Cc Cc (hvb i) (fun q => hbb i q)).trans
      (mul_le_mul' (le_of_eq rfl) (hmono _ ?_))
    rw [zero_add, shiftA]
    refine mul_le_mul_of_nonneg_left ?_ hσ.le
    rw [mul_comm Cc]
    exact mul_le_mul_of_nonneg_right hθ hCc
  · -- the level-m factor
    have hθ := theta_level_le k hlam.le (by linarith : (0 : ℝ) ≤ L) m
    set θm : ℝ := lam / wt k (some m) with hθm
    have hθm0 : 0 ≤ θm := (div_pos hlam (wt_pos k _)).le
    have hrw : ∀ ω, killedFun Sum.inl τ qT a σ μd TT 0 f (fun j => Z j ω) *
        ENNReal.ofReal (Real.exp (lam * facY Z E (i, some m) ω)) ^ (1 / wt k (some m)) =
          killedFun Sum.inl τ qT a σ μd TT 0 f (fun j => Z j ω) *
            ENNReal.ofReal (Real.exp (θm * ((((E i m).sup fun e =>
              ‖Z ((fun e : Lab d × Lab d => (Sum.inr (i, e.1) : Idx k d)) e) ω -
                Z ((fun e : Lab d × Lab d => (Sum.inr (i, e.2) : Idx k d)) e) ω‖₊ : ℝ≥0)) : ℝ))) := by
      intro ω
      rw [ofReal_exp_rpow _ _ (one_div_pos.2 (wt_pos k _)).le, hθm]
      simp only [facY, Option.elim, lvlMax]
      congr 3
      ring
    simp_rw [hrw]
    refine (lintegral_killedFun_mul_exp_max_le hZ hZm hZc Sum.inl τ qT a σ μd TT f hc hσ hfm hfpos hfl 0
      (E i m) (hEne i m) (fun e => Sum.inr (i, e.1)) (fun e => Sum.inr (i, e.2)) hθm0 (Cc * (L / 2 ^ m) ^ 2)
      (Cc * (L / 2 ^ m)) (hvp i m) (hbp i m)).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hmono _ ?_))
    · have hx0 : 0 ≤ θm * (L / 2 ^ m) := mul_nonneg hθm0 (by positivity)
      have hsq : (θm * (L / 2 ^ m)) ^ 2 ≤ betaC k lam L ^ 2 := pow_le_pow_left₀ hx0 hθ 2
      have e1 : θm ^ 2 * (Cc * (L / 2 ^ m) ^ 2) / 2 = Cc * (θm * (L / 2 ^ m)) ^ 2 / 2 := by ring
      have e2 : θm * (Cc * (L / 2 ^ m)) = Cc * (θm * (L / 2 ^ m)) := by ring
      have h3 : Cc * (θm * (L / 2 ^ m)) ^ 2 ≤ Cc * betaC k lam L ^ 2 := mul_le_mul_of_nonneg_left hsq hCc
      have h4 : c * (σ * (Cc * (θm * (L / 2 ^ m)))) ≤ c * (σ * (betaC k lam L * Cc)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hσ.le) hc
        rw [mul_comm (betaC k lam L)]
        exact mul_le_mul_of_nonneg_left hθ hCc
      have h1 : θm ^ 2 * (Cc * (L / 2 ^ m) ^ 2) / 2 + c * (σ * (θm * (Cc * (L / 2 ^ m)))) ≤
          levE0 k lam L Cc σ c := by
        rw [e1, e2, levE0]
        linarith
      simp only [Kc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hEcard i m) two_pos.le) (Real.exp_le_exp.2 h1)
        (Real.exp_pos _).le (by positivity)
    · rw [zero_add, shiftA]
      refine mul_le_mul_of_nonneg_left ?_ hσ.le
      rw [show θm * (Cc * (L / 2 ^ m)) = Cc * (θm * (L / 2 ^ m)) by ring, mul_comm Cc (betaC k lam L),
        mul_comm (betaC k lam L) Cc]
      exact mul_le_mul_of_nonneg_left hθ hCc

end Factors

/-- **Uniform finite-depth bound** (node `MK:eq6.2#uniform-finite-M`, MK l. 612–619). For a centred measurable Gaussian
process `Z` on `Idx k d` with base values `Z(i, ∘)` (`E Z² ≤ C`, `|E[Z_t Z]| ≤ C`) and level-`m` pair families `E i m` of
size `≤ (B 2^m)^d` (increments: variance `≤ C (L 2^{-m})²`, covariance with every `Z_t` at most `C L 2^{-m}`): for every
depth `N`, `E[F_0 Π_i e^{λ|Z(i, ∘)|} Π_{m ≤ N} e^{λ M_{i,m}}] ≤ C_* E[F_A]`, with `A`, `C_*` independent of `N`, of the
times, of `a`, `μ`, `T` and of `f` beyond `c`. -/
theorem lintegral_killed_prod_le_uniform (k : ℕ) {B L Cc σ lam c : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hCc : 0 ≤ Cc)
    (hσ : 0 < σ) (hlam : 0 < lam) (hc : 0 ≤ c) :
    ∃ A Cst : ℝ, 0 ≤ A ∧ 0 ≤ Cst ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Idx k d → Ω → ℝ)
      (E : Fin k → ℕ → Finset (Lab d × Lab d)) (τ : ℚ → ℝ) (qT : ℚ) (a μd TT : ℝ) (f : ℝ → ℝ),
      IsGaussianProcess Z P → (∀ j, Measurable (Z j)) → (∀ j, ∫ ω, Z j ω ∂P = 0) → Measurable f →
      (∀ y, 0 < f y) → (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
      (∀ i m, (E i m).Nonempty) → (∀ i m, ((E i m).card : ℝ) ≤ (B * 2 ^ m) ^ d) →
      (∀ i, ∫ ω, Z (Sum.inr (i, none)) ω ^ 2 ∂P ≤ Cc) →
      (∀ i q, |∫ ω, Z (Sum.inl q) ω * Z (Sum.inr (i, none)) ω ∂P| ≤ Cc) →
      (∀ i m, ∀ e ∈ E i m, ∫ ω, (Z (Sum.inr (i, e.1)) ω - Z (Sum.inr (i, e.2)) ω) ^ 2 ∂P ≤ Cc * (L / 2 ^ m) ^ 2) →
      (∀ i m, ∀ e ∈ E i m, ∀ q,
        |∫ ω, Z (Sum.inl q) ω * (Z (Sum.inr (i, e.1)) ω - Z (Sum.inr (i, e.2)) ω) ∂P| ≤ Cc * (L / 2 ^ m)) →
      ∀ N : ℕ, ∫⁻ ω, killedFun Sum.inl τ qT a σ μd TT 0 f (fun j => Z j ω) *
          ∏ i, (ENNReal.ofReal (Real.exp (lam * |Z (Sum.inr (i, none)) ω|)) *
            ∏ m ∈ Finset.range (N + 1),
              ENNReal.ofReal (Real.exp (lam * lvlMax (fun o => Z (Sum.inr (i, o)) ω) (E i m)))) ∂P ≤
        ENNReal.ofReal Cst * ∫⁻ ω, killedFun Sum.inl τ qT a σ μd TT A f (fun j => Z j ω) ∂P := by
  have hβ0 := betaC_nonneg k hlam.le (by linarith : (0 : ℝ) ≤ L)
  refine ⟨shiftA k lam L Cc σ, Real.exp (ellC k d B lam L Cc σ c), by unfold shiftA; positivity,
    (Real.exp_pos _).le, ?_⟩
  intro Ω _ P Z E τ qT a μd TT f hZ hZm hZc hfm hfpos hfl hEne hEcard hvb hbb hvp hbp N
  set A := shiftA k lam L Cc σ with hA
  have hA0 : 0 ≤ A := by rw [hA]; unfold shiftA; positivity
  set F : Ω → ℝ≥0∞ := fun ω => killedFun Sum.inl τ qT a σ μd TT 0 f (fun j => Z j ω) with hFdef
  set EA : ℝ≥0∞ := ∫⁻ ω, killedFun Sum.inl τ qT a σ μd TT A f (fun j => Z j ω) ∂P with hEA
  set s : Finset (Fin k × Option ℕ) := (Finset.univ : Finset (Fin k)) ×ˢ Finset.insertNone (Finset.range (N + 1))
    with hs
  set X : Fin k × Option ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (Real.exp (lam * facY Z E j ω)) with hX
  set w : Fin k × Option ℕ → ℝ := fun j => wt k j.2 with hw
  have hw0 : ∀ j, 0 < w j := fun j => wt_pos k j.2
  have hprod : ∀ ω, (∏ i, (ENNReal.ofReal (Real.exp (lam * |Z (Sum.inr (i, none)) ω|)) *
      ∏ m ∈ Finset.range (N + 1),
        ENNReal.ofReal (Real.exp (lam * lvlMax (fun o => Z (Sum.inr (i, o)) ω) (E i m))))) =
      ∏ j ∈ s, X j ω := by
    intro ω
    rw [hs, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_insertNone]
    rfl
  simp_rw [hprod]
  have hKm : Measurable F :=
    (measurable_killedFun Sum.inl τ qT a σ μd TT f 0 hfm).comp (measurable_pi_iff.2 hZm)
  have hXm : ∀ j, Measurable (X j) := fun j =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_facY hZm E j).const_mul lam))
  have hsumw : ∑ j ∈ s, w j ≤ 1 := by
    rw [hs, Finset.sum_product]
    calc ∑ i : Fin k, ∑ o ∈ Finset.insertNone (Finset.range (N + 1)), w (i, o) ≤ ∑ _i : Fin k, 2 * wB k :=
          Finset.sum_le_sum fun i _ => sum_wt_le k N
      _ = k * (2 * wB k) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 := card_mul_two_wB_le k
  have hH := lintegral_mul_prod_le (μ := P) s hKm.aemeasurable (fun j _ => (hXm j).aemeasurable)
    (fun j _ => hw0 j) hsumw
  have hfac : ∀ j ∈ s, ∫⁻ ω, F ω * X j ω ^ (1 / w j) ∂P ≤ ENNReal.ofReal (Kc k d B lam L Cc σ c j.2) * EA :=
    fun j _ => factor_le hZ hZm hZc τ qT a μd TT f hB hL hCc hσ hlam hc hfm hfpos hfl E hEne hEcard hvb hbb hvp
      hbp j
  have hrest : ∫⁻ ω, F ω ∂P ≤ EA := lintegral_mono fun ω => killedFun_anti Sum.inl τ qT a σ μd TT f hA0 _
  have hK0 : ∀ j : Fin k × Option ℕ, 0 < Kc k d B lam L Cc σ c j.2 := fun j => Kc_pos k d hB lam L Cc σ c j.2
  have hexp : ∑ j ∈ s, Real.log (Kc k d B lam L Cc σ c j.2) * w j ≤ ellC k d B lam L Cc σ c := by
    rw [hs, Finset.sum_product]
    calc ∑ i : Fin k, ∑ o ∈ Finset.insertNone (Finset.range (N + 1)), Real.log (Kc k d B lam L Cc σ c o) * wt k o
        ≤ ∑ _i : Fin k, wB k * (Real.log (Kc k d B lam L Cc σ c none) +
            (Real.log 2 + d * Real.log B + levE0 k lam L Cc σ c) + d * Real.log 2 * (qW / (1 - qW))) :=
          Finset.sum_le_sum fun i _ => sum_log_Kc_mul_wt_le k d hB hlam.le (by linarith) hCc hσ.le hc N
      _ = ellC k d B lam L Cc σ c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ellC]
  refine hH.trans ?_
  calc (∏ j ∈ s, (∫⁻ ω, F ω * X j ω ^ (1 / w j) ∂P) ^ w j) * (∫⁻ ω, F ω ∂P) ^ (1 - ∑ j ∈ s, w j)
      ≤ (∏ j ∈ s, (ENNReal.ofReal (Kc k d B lam L Cc σ c j.2) * EA) ^ w j) * EA ^ (1 - ∑ j ∈ s, w j) :=
        mul_le_mul' (Finset.prod_le_prod fun j hj => ENNReal.rpow_le_rpow (hfac j hj) (hw0 j).le)
          (ENNReal.rpow_le_rpow hrest (by linarith))
    _ = (∏ j ∈ s, ENNReal.ofReal (Kc k d B lam L Cc σ c j.2) ^ w j) * EA := by
        rw [Finset.prod_congr rfl fun j _ => ENNReal.mul_rpow_of_nonneg _ _ (hw0 j).le, Finset.prod_mul_distrib,
          prod_rpow_eq_rpow_sum s EA fun j _ => (hw0 j).le, mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (Finset.sum_nonneg fun j _ => (hw0 j).le) (by linarith),
          add_sub_cancel, ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (Real.exp (ellC k d B lam L Cc σ c)) * EA := by
        refine mul_le_mul' ?_ le_rfl
        rw [Finset.prod_congr rfl fun j _ => ENNReal.ofReal_rpow_of_nonneg (hK0 j).le (hw0 j).le,
          ← ENNReal.ofReal_prod_of_nonneg fun j _ => Real.rpow_nonneg (hK0 j).le _]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.prod_congr rfl fun j _ => Real.rpow_def_of_pos (hK0 j) (w j), ← Real.exp_sum]
        exact Real.exp_le_exp.2 hexp

/-! ### Deterministic inputs of the headline -/

/-- A finite family of compact sets lies in one closed ball centred at `0`. -/
theorem exists_closedBall_of_isCompact {k : ℕ} {V : Fin k → Set (Rd d)} (hV : ∀ i, IsCompact (V i)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i, V i ⊆ closedBall (0 : Rd d) R := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion hV).isBounded.subset_closedBall 0
  exact ⟨max R 0, le_max_right _ _, fun i =>
    (Set.subset_iUnion V i).trans (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))⟩

/-- `f > 0` with Lipschitz logarithm is continuous. -/
theorem continuous_of_log_lipschitz {f : ℝ → ℝ} {c : ℝ} (hfpos : ∀ y, 0 < f y)
    (hfl : ∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) : Continuous f := by
  have hlog : Continuous fun y => Real.log (f y) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c) fun y y' => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
    exact (hfl y y').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have e : f = fun y => Real.exp (Real.log (f y)) := funext fun y => (Real.exp_log (hfpos y)).symm
  rw [e]
  exact Real.continuous_exp.comp hlog

/-- **Pathwise reduction** (nodes `#chaining-decomposition`, `#deterministic-mean`, `#finite-tuple`): for continuous `g i` on
bounded `V i` and means `|m i| ≤ M₀`, `Π_i sup_{V i} e^{λ|g_i + m_i|} ≤ e^{kλM₀} ⨆_N Π_i e^{λ|g_i(z₀ᵢ)|} Π_{n ≤ N} e^{λ M_{i,n}}`. -/
theorem prod_iSup_exp_le {k : ℕ} {V : Fin k → Set (Rd d)} (hVb : ∀ i, Bornology.IsBounded (V i))
    {z₀ : Fin k → Rd d} (hz₀ : ∀ i, z₀ i ∈ V i) (g : Fin k → Rd d → ℝ) (hg : ∀ i, ContinuousOn (g i) (V i))
    (m : Fin k → Rd d → ℝ) {M₀ : ℝ} (hm : ∀ i z, z ∈ V i → |m i z| ≤ M₀) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |g i z + m i z|)) ≤
      ENNReal.ofReal (Real.exp (k * (lam * M₀))) * ⨆ N : ℕ, ∏ i,
        (ENNReal.ofReal (Real.exp (lam * |g i (z₀ i)|)) * ∏ n ∈ Finset.range (N + 1),
          ENNReal.ofReal (Real.exp (lam * lvlMax (fun o => g i (ptOf (V i) (z₀ i) o)) (lvlPairs (V i) (z₀ i) n)))) := by
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * M₀)) with hc₀
  set b : Fin k → ℝ≥0∞ := fun i => ENNReal.ofReal (Real.exp (lam * |g i (z₀ i)|)) with hb
  set an : Fin k → ℕ → ℝ≥0∞ := fun i N => ∏ n ∈ Finset.range (N + 1),
    ENNReal.ofReal (Real.exp (lam * lvlMax (fun o => g i (ptOf (V i) (z₀ i) o)) (lvlPairs (V i) (z₀ i) n))) with han
  have hmono : ∀ i, Monotone (an i) := by
    intro i
    refine monotone_nat_of_le_succ fun N => ?_
    simp only [han]
    rw [Finset.prod_range_succ (n := N + 1)]
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2
      (Real.one_le_exp (mul_nonneg hlam (lvlMax_nonneg _ _))))
  have hi : ∀ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |g i z + m i z|)) ≤ c₀ * (b i * ⨆ N, an i N) := by
    intro i
    refine iSup₂_le fun z hz => ?_
    have hch := ofReal_exp_abs_sub_le_iSup (hVb i) (hz₀ i) (hg i) hz hlam
    have hsum : ∀ N : ℕ, ENNReal.ofReal (Real.exp (lam * ∑ n ∈ Finset.range (N + 1),
        lvlMax (fun o => g i (ptOf (V i) (z₀ i) o)) (lvlPairs (V i) (z₀ i) n))) = an i N := by
      intro N
      rw [han, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun n _ => (Real.exp_pos _).le]
    simp_rw [hsum] at hch
    have hle : |g i z + m i z| ≤ M₀ + |g i (z₀ i)| + |g i z - g i (z₀ i)| := by
      have h1 := hm i z hz
      calc |g i z + m i z| ≤ |m i z| + |g i z| := by rw [add_comm]; exact abs_add_le _ _
        _ ≤ M₀ + (|g i (z₀ i)| + |g i z - g i (z₀ i)|) := by
            refine add_le_add h1 ?_
            calc |g i z| = |g i (z₀ i) + (g i z - g i (z₀ i))| := by ring_nf
              _ ≤ _ := abs_add_le _ _
        _ = _ := by ring
    calc ENNReal.ofReal (Real.exp (lam * |g i z + m i z|))
        ≤ ENNReal.ofReal (Real.exp (lam * M₀) * Real.exp (lam * |g i (z₀ i)|) *
            Real.exp (lam * |g i z - g i (z₀ i)|)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hle hlam])
      _ = c₀ * (b i * ENNReal.ofReal (Real.exp (lam * |g i z - g i (z₀ i)|))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ c₀ * (b i * ⨆ N, an i N) := by gcongr
  calc ∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |g i z + m i z|))
      ≤ ∏ i, c₀ * (b i * ⨆ N, an i N) := Finset.prod_le_prod fun i _ => hi i
    _ = c₀ ^ k * ((∏ i, b i) * ∏ i, ⨆ N, an i N) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
    _ ≤ c₀ ^ k * ((∏ i, b i) * ⨆ N, ∏ i, an i N) := by
        gcongr
        exact prod_iSup_le_iSup_prod _ hmono
    _ = ENNReal.ofReal (Real.exp (k * (lam * M₀))) * ⨆ N : ℕ, ∏ i, (b i * an i N) := by
        rw [hc₀, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ENNReal.mul_iSup]
        congr 1
        refine iSup_congr fun N => ?_
        rw [Finset.prod_mul_distrib]

/-- For a continuous path the barrier-killed endpoint weight equals the killed functional of the rational samples. -/
theorem indicator_eq_killedFun {Ω ι : Type*} {Bm : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ι → ℝ} {tm : ℚ → ι} (ω : Ω)
    (hcont : Continuous fun t => Bm t ω) (hx : ∀ q, x (tm q) = Bm (tGrid T q) ω) (a σ μd A' : ℝ) (f : ℝ → ℝ) :
    {ω | ∀ t ≤ T, -A' ≤ a + σ * Bm t ω + μd * t}.indicator (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω =
      killedFun tm (fun q => (tGrid T q : ℝ)) (qEnd T) a σ μd T A' f x := by
  have hy : Continuous fun t : ℝ≥0 => a + σ * Bm t ω + μd * t := by fun_prop
  have key : (∀ t ≤ T, -A' ≤ a + σ * Bm t ω + μd * t) ↔ ∀ q, -A' ≤ a + σ * x (tm q) + μd * (tGrid T q : ℝ) := by
    rw [forall_le_iff_forall_tGrid hy A']
    simp only [hx]
  unfold killedFun
  by_cases hmem : ∀ t ≤ T, -A' ≤ a + σ * Bm t ω + μd * t
  · rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ t ≤ T, -A' ≤ a + σ * Bm t ω + μd * t} from hmem),
      Set.indicator_of_mem (show x ∈ {x : ι → ℝ | ∀ q, -A' ≤ a + σ * x (tm q) + μd * (tGrid T q : ℝ)} from key.1 hmem),
      hx, tGrid_qEnd]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∀ t ≤ T, -A' ≤ a + σ * Bm t ω + μd * t} from hmem),
      Set.indicator_of_notMem (show x ∉ {x : ι → ℝ | ∀ q, -A' ≤ a + σ * x (tm q) + μd * (tGrid T q : ℝ)} from
        fun h => hmem (key.2 h))]

/-! ### The headline (node `MK:eq6.2#finite-tuple`) -/

/-- **OT headline** (MK (6.2) l. 597–640 with `#deterministic-mean` and `#finite-tuple`; graph contract, decision A27).
`Bm` standard Brownian motion, `B_t = a + σ Bm_t + μ t`; `(Bm, G⁰)` jointly Gaussian; `G⁰ᵢ` centred, continuous on the
compact box `Vᵢ`, increment variance `≤ C|z − w|²`, cross-covariance with the path `≤ C|z − w|`, base values bounded;
means `mᵢ` bounded by `M₀`; `f > 0` with `c`-Lipschitz logarithm. Constants depend only on the fixed data. -/
theorem lintegral_exp_sup_killed_le (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
    (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
      (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
      IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
      (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
      (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
      (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
      (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
      (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
      (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
      ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
          (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
            ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
        ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
          (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P := by
  -- fixed data: a ball containing every box; the net constants
  obtain ⟨R, hR0, hVR⟩ := exists_closedBall_of_isCompact hV
  have hVb : ∀ i, Bornology.IsBounded (V i) := fun i => (hV i).isBounded
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hB : (1 : ℝ) ≤ 2 * R + 3 := by linarith
  have hL : (1 : ℝ) ≤ 2 * R + 3 * √(d : ℝ) + 1 := by linarith
  obtain ⟨A, Cst, hA, hCst, hcore⟩ :=
    lintegral_killed_prod_le_uniform (d := d) k hB hL (abs_nonneg Cc) hσ hlam hc.le
  refine ⟨A, Real.exp (k * (lam * |M₀|)) * Cst, hA, by positivity, ?_⟩
  intro Ω _ P _ Bm G m z₀ f a T _ _ hBm hGP hcent hcont hz₀ hvar hcross hbase hbcross hm hfpos hfl
  -- the measurable modification on the countable index set
  set emb : Idx k d → ℝ≥0 ⊕ (Fin k × Rd d) := Sum.map (tGrid T) fun p => (p.1, ptOf (V p.1) (z₀ p.1) p.2) with hemb
  set Zf : ℝ≥0 ⊕ (Fin k × Rd d) → Ω → ℝ := fun i ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i
    with hZf
  have hZc : IsGaussianProcess (Zf ∘ emb) P := hGP.comp_right emb
  set Z : Idx k d → Ω → ℝ := fun j => (hZc.aemeasurable j).mk ((Zf ∘ emb) j) with hZdef
  have hZm : ∀ j, Measurable (Z j) := fun j => (hZc.aemeasurable j).measurable_mk
  have hZae : ∀ j, (Zf ∘ emb) j =ᵐ[P] Z j := fun j => (hZc.aemeasurable j).ae_eq_mk
  have hZ : IsGaussianProcess Z P := hZc.congr hZae
  have hint1 : ∀ j, ∫ ω, Z j ω ∂P = ∫ ω, (Zf ∘ emb) j ω ∂P := fun j => integral_congr_ae (hZae j).symm
  have hint2 : ∀ j₁ j₂, ∫ ω, Z j₁ ω * Z j₂ ω ∂P = ∫ ω, (Zf ∘ emb) j₁ ω * (Zf ∘ emb) j₂ ω ∂P := by
    intro j₁ j₂
    refine integral_congr_ae ?_
    filter_upwards [hZae j₁, hZae j₂] with ω h1 h2
    rw [h1, h2]
  have hint2' : ∀ j, ∫ ω, Z j ω ^ 2 ∂P = ∫ ω, (Zf ∘ emb) j ω ^ 2 ∂P := by
    intro j
    refine integral_congr_ae ?_
    filter_upwards [hZae j] with ω h1
    rw [h1]
  have hint3 : ∀ j₀ j₁ j₂, ∫ ω, Z j₀ ω * (Z j₁ ω - Z j₂ ω) ∂P =
      ∫ ω, (Zf ∘ emb) j₀ ω * ((Zf ∘ emb) j₁ ω - (Zf ∘ emb) j₂ ω) ∂P := by
    intro j₀ j₁ j₂
    refine integral_congr_ae ?_
    filter_upwards [hZae j₀, hZae j₁, hZae j₂] with ω h0 h1 h2
    rw [h0, h1, h2]
  have hint4 : ∀ j₁ j₂, ∫ ω, (Z j₁ ω - Z j₂ ω) ^ 2 ∂P = ∫ ω, ((Zf ∘ emb) j₁ ω - (Zf ∘ emb) j₂ ω) ^ 2 ∂P := by
    intro j₁ j₂
    refine integral_congr_ae ?_
    filter_upwards [hZae j₁, hZae j₂] with ω h1 h2
    rw [h1, h2]
  -- hypotheses of the uniform bound
  set E : Fin k → ℕ → Finset (Lab d × Lab d) := fun i n => lvlPairs (V i) (z₀ i) n with hE
  have hZcen : ∀ j, ∫ ω, Z j ω ∂P = 0 := by
    intro j
    rw [hint1]
    rcases j with q | ⟨i, o⟩
    · exact hBm.toIsPreBrownianReal.integral_eval (tGrid T q)
    · exact hcent i _
  have hfm : Measurable f := (continuous_of_log_lipschitz hfpos hfl).measurable
  have hEne : ∀ i n, (E i n).Nonempty := fun i n => lvlPairs_nonempty (hVb i) (hz₀ i) n
  have hEcard : ∀ i n, ((E i n).card : ℝ) ≤ ((2 * R + 3) * 2 ^ n) ^ d := fun i n =>
    card_lvlPairs_le hR0 (hVR i) (z₀ i) n
  have hvb : ∀ i, ∫ ω, Z (Sum.inr (i, none)) ω ^ 2 ∂P ≤ |Cc| := by
    intro i
    rw [hint2']
    exact (hbase i).trans (le_abs_self Cc)
  have hbb : ∀ i q, |∫ ω, Z (Sum.inl q) ω * Z (Sum.inr (i, none)) ω ∂P| ≤ |Cc| := by
    intro i q
    rw [hint2]
    exact (hbcross i (tGrid T q) (tGrid_le T q)).trans (le_abs_self Cc)
  have hdist : ∀ i n, ∀ e ∈ E i n, ptOf (V i) (z₀ i) e.1 ∈ V i ∧ ptOf (V i) (z₀ i) e.2 ∈ V i ∧
      dist (ptOf (V i) (z₀ i) e.1) (ptOf (V i) (z₀ i) e.2) ≤ (2 * R + 3 * √(d : ℝ) + 1) / 2 ^ n := by
    intro i n e he
    obtain ⟨h1, h2, h3⟩ := lvlPairs_dist_le (hVR i) (hz₀ i) he
    refine ⟨h1, h2, h3.trans ?_⟩
    exact (div_le_div_iff_of_pos_right (by positivity)).2 (by linarith)
  have hvp : ∀ i n, ∀ e ∈ E i n, ∫ ω, (Z (Sum.inr (i, e.1)) ω - Z (Sum.inr (i, e.2)) ω) ^ 2 ∂P ≤
      |Cc| * ((2 * R + 3 * √(d : ℝ) + 1) / 2 ^ n) ^ 2 := by
    intro i n e he
    obtain ⟨h1, h2, h3⟩ := hdist i n e he
    rw [hint4]
    refine (hvar i _ _ h1 h2).trans ?_
    calc Cc * dist (ptOf (V i) (z₀ i) e.1) (ptOf (V i) (z₀ i) e.2) ^ 2
        ≤ |Cc| * dist (ptOf (V i) (z₀ i) e.1) (ptOf (V i) (z₀ i) e.2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self Cc) (sq_nonneg _)
      _ ≤ |Cc| * ((2 * R + 3 * √(d : ℝ) + 1) / 2 ^ n) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h3 2) (abs_nonneg Cc)
  have hbp : ∀ i n, ∀ e ∈ E i n, ∀ q, |∫ ω, Z (Sum.inl q) ω * (Z (Sum.inr (i, e.1)) ω - Z (Sum.inr (i, e.2)) ω) ∂P| ≤
      |Cc| * ((2 * R + 3 * √(d : ℝ) + 1) / 2 ^ n) := by
    intro i n e he q
    obtain ⟨h1, h2, h3⟩ := hdist i n e he
    rw [hint3]
    refine (hcross i _ _ (tGrid T q) h1 h2 (tGrid_le T q)).trans ?_
    calc Cc * dist (ptOf (V i) (z₀ i) e.1) (ptOf (V i) (z₀ i) e.2)
        ≤ |Cc| * dist (ptOf (V i) (z₀ i) e.1) (ptOf (V i) (z₀ i) e.2) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cc) dist_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg Cc)
  have hcoreN := hcore P Z E (fun q => (tGrid T q : ℝ)) (qEnd T) a μd T f hZ hZm hZcen hfm hfpos hfl hEne hEcard hvb
    hbb hvp hbp
  -- the good event: the modification agrees with the field at every label, and the path is continuous
  have hgood : ∀ᵐ ω ∂P, (∀ j, Z j ω = (Zf ∘ emb) j ω) ∧ Continuous fun t => Bm t ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ j, Z j ω = (Zf ∘ emb) j ω := ae_all_iff.2 fun j => (hZae j).mono fun ω h => h.symm
    filter_upwards [h1, hBm.cont] with ω h1 h2 using ⟨h1, h2⟩
  have hkill : ∀ A', ∀ᵐ ω ∂P, {ω | ∀ t ≤ T, -A' ≤ a + σ * Bm t ω + μd * t}.indicator
      (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω =
        killedFun Sum.inl (fun q => (tGrid T q : ℝ)) (qEnd T) a σ μd T A' f (fun j => Z j ω) := by
    intro A'
    filter_upwards [hgood] with ω hω
    exact indicator_eq_killedFun ω hω.2 (fun q => hω.1 (Sum.inl q)) a σ μd A' f
  -- the depth-`N` products and their monotonicity
  set H : ℕ → Ω → ℝ≥0∞ := fun N ω => ∏ i, (ENNReal.ofReal (Real.exp (lam * |Z (Sum.inr (i, none)) ω|)) *
    ∏ n ∈ Finset.range (N + 1), ENNReal.ofReal (Real.exp (lam * lvlMax (fun o => Z (Sum.inr (i, o)) ω) (E i n))))
    with hH
  set K0 : Ω → ℝ≥0∞ := fun ω => killedFun Sum.inl (fun q => (tGrid T q : ℝ)) (qEnd T) a σ μd T 0 f (fun j => Z j ω)
    with hK0
  have hHmono : ∀ ω, Monotone fun N => H N ω := by
    intro ω
    refine monotone_nat_of_le_succ fun N => ?_
    refine Finset.prod_le_prod fun i _ => ?_
    refine mul_le_mul' le_rfl ?_
    rw [Finset.prod_range_succ _ (N + 1)]
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2
      (Real.one_le_exp (mul_nonneg hlam.le (lvlMax_nonneg _ _))))
  have hHm : ∀ N, Measurable fun ω => K0 ω * H N ω := by
    intro N
    refine ((measurable_killedFun Sum.inl _ (qEnd T) a σ μd T f 0 hfm).comp (measurable_pi_iff.2 hZm)).mul ?_
    refine Finset.measurable_prod _ fun i _ => ?_
    refine (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_facY hZm E (i, none)).const_mul lam))).mul ?_
    refine Finset.measurable_prod _ fun n _ => ?_
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_facY hZm E (i, some n)).const_mul lam))
  -- pathwise bound
  have hpt : ∀ᵐ ω ∂P, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
      (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
        ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ≤
      ENNReal.ofReal (Real.exp (k * (lam * |M₀|))) * ⨆ N, K0 ω * H N ω := by
    filter_upwards [hgood, hkill 0] with ω hω hk
    have hprod := prod_iSup_exp_le hVb hz₀ (fun i z => G i z ω) (fun i => hcont i ω) m
      (fun i z hz => (hm i z hz).trans (le_abs_self M₀)) hlam.le
    have hlab : ∀ i, (fun o => G i (ptOf (V i) (z₀ i) o) ω) = fun o => Z (Sum.inr (i, o)) ω :=
      fun i => funext fun o => (hω.1 (Sum.inr (i, o))).symm
    have hbase' : ∀ i, G i (z₀ i) ω = Z (Sum.inr (i, none)) ω := fun i => (hω.1 (Sum.inr (i, none))).symm
    simp only [hlab, hbase'] at hprod
    have hS : {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t} = {ω | ∀ t ≤ T, -(0 : ℝ) ≤ a + σ * Bm t ω + μd * t} := by
      simp only [neg_zero]
    have hind : {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
        (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
          ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω =
        (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) * K0 ω := by
      have hk' : K0 ω = {ω | ∀ t ≤ T, -(0 : ℝ) ≤ a + σ * Bm t ω + μd * t}.indicator
          (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω := hk.symm
      rw [hk', ← hS]
      by_cases h : ω ∈ {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [hind]
    calc (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) * K0 ω
        ≤ (ENNReal.ofReal (Real.exp (k * (lam * |M₀|))) * ⨆ N, H N ω) * K0 ω := mul_le_mul' hprod le_rfl
      _ = ENNReal.ofReal (Real.exp (k * (lam * |M₀|))) * ⨆ N, K0 ω * H N ω := by
          rw [← ENNReal.mul_iSup]
          ring
  -- integrate
  have hRHS : ∫⁻ ω, killedFun Sum.inl (fun q => (tGrid T q : ℝ)) (qEnd T) a σ μd T A f (fun j => Z j ω) ∂P =
      ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
        (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P :=
    lintegral_congr_ae ((hkill A).mono fun ω h => h.symm)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (k * (lam * |M₀|))) * ⨆ N, K0 ω * H N ω ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (k * (lam * |M₀|))) * ⨆ N, ∫⁻ ω, K0 ω * H N ω ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_iSup hHm]
        exact fun N N' hNN' ω => mul_le_mul' le_rfl (hHmono ω hNN')
    _ ≤ ENNReal.ofReal (Real.exp (k * (lam * |M₀|))) *
          (ENNReal.ofReal Cst * ∫⁻ ω, killedFun Sum.inl (fun q => (tGrid T q : ℝ)) (qEnd T) a σ μd T A f
            (fun j => Z j ω) ∂P) := by
        gcongr
        exact iSup_le fun N => hcoreN N
    _ = _ := by
        rw [hRHS, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ### One-field instances (nodes `MK:eq6.2#deterministic-mean` and `MK:eq6.2`) -/

/-- **(6.2) with a uniformly bounded deterministic mean** (node `MK:eq6.2#deterministic-mean`, MK l. 619–620): one field
`G⁰ + m` on a compact `V` with `|m| ≤ M₀`; the `k = 1` instance of the headline. -/
theorem lintegral_exp_sup_killed_le_mean (V : Set (Rd d)) (hV : IsCompact V) (σ μd Cc M₀ : ℝ) (hσ : 0 < σ)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → ℝ) (G : Rd d → Ω → ℝ) (m : Rd d → ℝ) (z₀ : Rd d) (f : ℝ → ℝ) (a : ℝ) (T : ℝ≥0),
      0 ≤ a → 0 < T → IsBrownianReal Bm P →
      IsGaussianProcess (fun (i : ℝ≥0 ⊕ Rd d) ω => Sum.elim (fun t => Bm t ω) (fun z => G z ω) i) P →
      (∀ z, ∫ ω, G z ω ∂P = 0) → (∀ ω, ContinuousOn (fun z => G z ω) V) → z₀ ∈ V →
      (∀ z w, z ∈ V → w ∈ V → ∫ ω, (G z ω - G w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
      (∀ z w (t : ℝ≥0), z ∈ V → w ∈ V → t ≤ T → |∫ ω, Bm t ω * (G z ω - G w ω) ∂P| ≤ Cc * dist z w) →
      ∫ ω, G z₀ ω ^ 2 ∂P ≤ Cc → (∀ t : ℝ≥0, t ≤ T → |∫ ω, Bm t ω * G z₀ ω ∂P| ≤ Cc) →
      (∀ z, z ∈ V → |m z| ≤ M₀) → (∀ y, 0 < f y) →
      (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
      ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
          (fun ω => (⨆ z ∈ V, ENNReal.ofReal (Real.exp (lam * |G z ω + m z|))) *
            ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
        ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
          (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P := by
  obtain ⟨A, C, hA, hC, h⟩ := lintegral_exp_sup_killed_le 1 (fun _ => V) (fun _ => hV) σ μd Cc M₀ hσ hlam hc
  refine ⟨A, C, hA, hC, ?_⟩
  intro Ω _ P _ Bm G m z₀ f a T ha hT hBm hGP hcent hcont hz₀ hvar hcross hbase hbcross hm hfpos hfl
  have hGP1 : IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin 1 × Rd d)) ω =>
      Sum.elim (fun t => Bm t ω) (fun p => (fun _ : Fin 1 => G) p.1 p.2 ω) i) P := by
    have e : (fun (i : ℝ≥0 ⊕ (Fin 1 × Rd d)) ω =>
        Sum.elim (fun t => Bm t ω) (fun p => (fun _ : Fin 1 => G) p.1 p.2 ω) i) =
          (fun (i : ℝ≥0 ⊕ Rd d) ω => Sum.elim (fun t => Bm t ω) (fun z => G z ω) i) ∘
            (Sum.map id Prod.snd : ℝ≥0 ⊕ (Fin 1 × Rd d) → ℝ≥0 ⊕ Rd d) := by
      funext i ω
      rcases i with t | ⟨i, z⟩ <;> rfl
    rw [e]
    exact hGP.comp_right _
  have h1 := h P Bm (fun _ => G) (fun _ => m) (fun _ => z₀) f a T ha hT hBm hGP1 (fun _ z => hcent z)
    (fun _ ω => hcont ω) (fun _ => hz₀) (fun _ => hvar) (fun _ => hcross) (fun _ => hbase) (fun _ => hbcross)
    (fun _ => hm) hfpos hfl
  simpa only [Fin.prod_univ_one] using h1

/-- **(6.2)** (node `MK:eq6.2`, MK l. 570–619): one centred continuous Gaussian field on a compact `V`, jointly Gaussian
with the Brownian path; `E[e^{λ sup_V |G|} f(B_T) 1{min B ≥ 0}] ≤ C E[f(B_T) 1{min B ≥ −A}]` (here
`sup_V e^{λ|G|} = e^{λ sup_V |G|}`), uniformly in `a ≥ 0`, `T > 0` and `f` with `Lip(log f) ≤ c`. -/
theorem lintegral_exp_sup_killed_le_one (V : Set (Rd d)) (hV : IsCompact V) (σ μd Cc : ℝ) (hσ : 0 < σ)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → ℝ) (G : Rd d → Ω → ℝ) (z₀ : Rd d) (f : ℝ → ℝ) (a : ℝ) (T : ℝ≥0),
      0 ≤ a → 0 < T → IsBrownianReal Bm P →
      IsGaussianProcess (fun (i : ℝ≥0 ⊕ Rd d) ω => Sum.elim (fun t => Bm t ω) (fun z => G z ω) i) P →
      (∀ z, ∫ ω, G z ω ∂P = 0) → (∀ ω, ContinuousOn (fun z => G z ω) V) → z₀ ∈ V →
      (∀ z w, z ∈ V → w ∈ V → ∫ ω, (G z ω - G w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
      (∀ z w (t : ℝ≥0), z ∈ V → w ∈ V → t ≤ T → |∫ ω, Bm t ω * (G z ω - G w ω) ∂P| ≤ Cc * dist z w) →
      ∫ ω, G z₀ ω ^ 2 ∂P ≤ Cc → (∀ t : ℝ≥0, t ≤ T → |∫ ω, Bm t ω * G z₀ ω ∂P| ≤ Cc) →
      (∀ y, 0 < f y) → (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
      ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
          (fun ω => (⨆ z ∈ V, ENNReal.ofReal (Real.exp (lam * |G z ω|))) *
            ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
        ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
          (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P := by
  obtain ⟨A, C, hA, hC, h⟩ := lintegral_exp_sup_killed_le_mean V hV σ μd Cc 0 hσ hlam hc
  refine ⟨A, C, hA, hC, ?_⟩
  intro Ω _ P _ Bm G z₀ f a T ha hT hBm hGP hcent hcont hz₀ hvar hcross hbase hbcross hfpos hfl
  have h1 := h P Bm G (fun _ => 0) z₀ f a T ha hT hBm hGP hcent hcont hz₀ hvar hcross hbase hbcross
    (fun z _ => by simp) hfpos hfl
  simpa only [add_zero] using h1

end CriticalCase.MK.Gauss
