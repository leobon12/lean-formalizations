import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Measurable hulls of tails and moment bookkeeping (blueprint A §A4.6 step 3; packet MA-3)

Source: [MC] §4.3 (moments of local metric functionals); blueprint `blueprint/A.md` §A4.6, step 3 ("measurable
domination") and step 4 (moments).

The path functionals of ConformalDimension's `MetricTails` (`setDistIn`, `aroundDist`) are not known to be measurable;
their tails are outer-measure bounds. This file turns such tails into **measurable dominators** with explicit moments,
and records the elementary `ℝ≥0∞` inequalities used to sum moments over scales.

* `tailHull P Y := max(1, sup_k 2^{k+1} 1_{hull{2^k < Y}})` (`hull` = `toMeasurable P`): measurable, `Y ≤ tailHull P Y`
  everywhere, and if `P(Y > t) ≤ C t^{-(p+1)}` for `t ≥ 1` then `E (tailHull P Y)^p ≤ 1 + 2^{p+1} C`
  (`lintegral_tailHull_rpow_le`).
* `iSup_rpow_le_tsum`, `add_rpow_le_two_rpow_mul`, `finset_sum_rpow_le`: `(sup f)^p ≤ Σ f^p`, `(a+b)^p ≤ 2^p(a^p+b^p)`,
  `(Σ_F a)^p ≤ #F^p Σ_F a^p`.
* `tsum_rpow_le_geom` (geometric weights): `(Σ aₙ)^s ≤ (1−θ)^{-s} Σ (θ^{-n} aₙ)^s` for every `s > 0`, `θ ∈ (0,1)`.
* `lintegral_tsum_mul_rpow_lt_top`: if `‖Sₙ^s‖_{L^p} ≤ A κ^n` (`κ < 1`) and `‖Yₙ^s‖_{L^q} ≤ B` (`p, q` conjugate), then
  `E (Σ Sₙ Yₙ)^s < ∞` (Hölder in each term, geometric weights across terms).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Moments

/-! ## Elementary `ℝ≥0∞` power inequalities -/

/-- `(sup f)^p ≤ Σ f^p` for `p > 0`. -/
theorem iSup_rpow_le_tsum {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ k, f k) ^ p ≤ ∑' k, f k ^ p := by
  have h : (⨆ k, f k) ≤ (∑' k, f k ^ p) ^ p⁻¹ := by
    refine iSup_le fun k => ?_
    rw [ENNReal.le_rpow_inv_iff hp]
    exact ENNReal.le_tsum (f := fun k => f k ^ p) k
  calc (⨆ k, f k) ^ p ≤ ((∑' k, f k ^ p) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow h hp.le
    _ = ∑' k, f k ^ p := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- `(a + b)^p ≤ 2^p (a^p + b^p)` for `p ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul (a b : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow h hp
    _ = 2 ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
      gcongr
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; exact le_add_self
      · rw [max_eq_left hab]; exact le_self_add

/-- `(Σ_{i ∈ F} aᵢ)^p ≤ (#F)^p Σ_{i ∈ F} aᵢ^p` for `p > 0`. -/
theorem finset_sum_rpow_le {ι : Type*} (F : Finset ι) (a : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ F, a i) ^ p ≤ (F.card : ℝ≥0∞) ^ p * ∑ i ∈ F, a i ^ p := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp [ENNReal.zero_rpow_of_pos hp]
  obtain ⟨i₀, hi₀, hmax⟩ := F.exists_max_image a hF
  have h1 : ∑ i ∈ F, a i ≤ F.card * a i₀ := by
    have := Finset.sum_le_card_nsmul F a (a i₀) hmax
    simpa [nsmul_eq_mul] using this
  calc (∑ i ∈ F, a i) ^ p ≤ ((F.card : ℝ≥0∞) * a i₀) ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = (F.card : ℝ≥0∞) ^ p * a i₀ ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
    _ ≤ (F.card : ℝ≥0∞) ^ p * ∑ i ∈ F, a i ^ p := by
      gcongr
      exact Finset.single_le_sum (f := fun i => a i ^ p) (fun _ _ => zero_le) hi₀

/-- **Geometric weights**: `(Σₙ aₙ)^s ≤ (1 − θ)^{-s} Σₙ (θ^{-n} aₙ)^s` for `s > 0`, `0 < θ < 1`. -/
theorem tsum_rpow_le_geom (a : ℕ → ℝ≥0∞) {s θ : ℝ} (hs : 0 < s) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑' n, a n) ^ s ≤
      ENNReal.ofReal ((1 - θ)⁻¹) ^ s * ∑' n, (ENNReal.ofReal (θ⁻¹ ^ n) * a n) ^ s := by
  set M := (∑' n, (ENNReal.ofReal (θ⁻¹ ^ n) * a n) ^ s) ^ s⁻¹ with hM
  have hb : ∀ n, ENNReal.ofReal (θ⁻¹ ^ n) * a n ≤ M := fun n => by
    rw [hM, ENNReal.le_rpow_inv_iff hs]
    exact ENNReal.le_tsum (f := fun n => (ENNReal.ofReal (θ⁻¹ ^ n) * a n) ^ s) n
  have ha : ∀ n, a n ≤ ENNReal.ofReal (θ ^ n) * M := fun n => by
    calc a n = ENNReal.ofReal (θ ^ n) * (ENNReal.ofReal (θ⁻¹ ^ n) * a n) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hθ0.ne',
            one_pow, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (θ ^ n) * M := mul_le_mul_right (hb n) _
  have hsum : ∑' n, a n ≤ ENNReal.ofReal ((1 - θ)⁻¹) * M := by
    calc ∑' n, a n ≤ ∑' n, ENNReal.ofReal (θ ^ n) * M := ENNReal.tsum_le_tsum ha
      _ = (∑' n, ENNReal.ofReal (θ ^ n)) * M := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ((1 - θ)⁻¹) * M := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one hθ0.le hθ1), tsum_geometric_of_lt_one hθ0.le hθ1]
  calc (∑' n, a n) ^ s ≤ (ENNReal.ofReal ((1 - θ)⁻¹) * M) ^ s := ENNReal.rpow_le_rpow hsum hs.le
    _ = ENNReal.ofReal ((1 - θ)⁻¹) ^ s * M ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs.le
    _ = _ := by rw [hM, ← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]

/-! ## The measurable dominator of a tail -/

section Hull

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The measurable hull of the level set `{2^k < Y}`. -/
def levelHull (P : Measure Ω) (Y : Ω → ℝ≥0∞) (k : ℕ) : Set Ω :=
  toMeasurable P {ω | ENNReal.ofReal (2 ^ k) < Y ω}

/-- **The measurable dominator** `Ỹ = max(1, sup_k 2^{k+1} 1_{hull{2^k < Y}})` of an arbitrary `Y`. -/
def tailHull (P : Measure Ω) (Y : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  max 1 (⨆ k : ℕ, (levelHull P Y k).indicator (fun _ => ENNReal.ofReal (2 ^ (k + 1))) ω)

theorem measurable_tailHull (P : Measure Ω) (Y : Ω → ℝ≥0∞) : Measurable (tailHull P Y) := by
  unfold tailHull
  exact measurable_const.max
    (Measurable.iSup fun k => measurable_const.indicator (measurableSet_toMeasurable _ _))

theorem natCast_lt_two_pow_real (k : ℕ) : (k : ℝ) < 2 ^ k := by
  exact_mod_cast Nat.lt_two_pow_self

/-- `Y ≤ tailHull P Y` everywhere. -/
theorem le_tailHull (P : Measure Ω) (Y : Ω → ℝ≥0∞) (ω : Ω) : Y ω ≤ tailHull P Y ω := by
  unfold tailHull
  rcases le_or_gt (Y ω) 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hmem : ∀ k : ℕ, ENNReal.ofReal (2 ^ k) < Y ω → ENNReal.ofReal (2 ^ (k + 1)) ≤
      ⨆ k : ℕ, (levelHull P Y k).indicator (fun _ => ENNReal.ofReal (2 ^ (k + 1))) ω := fun k hk => by
    refine le_iSup_of_le k (le_of_eq ?_)
    rw [indicator_of_mem (show ω ∈ levelHull P Y k from subset_toMeasurable P _ hk)]
  rcases eq_or_ne (Y ω) ⊤ with htop | htop
  · rw [htop, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
    refine le_trans ?_ (hmem k (by rw [htop]; exact ENNReal.ofReal_lt_top))
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    linarith [natCast_lt_two_pow_real k]
  · have hex : ∃ k : ℕ, Y ω ≤ ENNReal.ofReal (2 ^ k) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (Y ω).toReal
      refine ⟨k, ?_⟩
      rw [← ENNReal.ofReal_toReal htop]
      apply ENNReal.ofReal_le_ofReal
      linarith [natCast_lt_two_pow_real k]
    classical
    have hk : Y ω ≤ ENNReal.ofReal (2 ^ Nat.find hex) := Nat.find_spec hex
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, pow_zero, ENNReal.ofReal_one] at hk
      exact absurd hk (not_le.2 h1)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hjlt : ¬ Y ω ≤ ENNReal.ofReal (2 ^ j) := Nat.find_min hex (by omega)
    rw [hj] at hk
    exact hk.trans (hmem j (not_le.1 hjlt))

/-- The dyadic identity `(2^{k+1})^p (2^k)^{-(p+1)} = 2^p (1/2)^k`. -/
theorem two_pow_rpow_mul_rpow_neg (p : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (k + 1)) ^ p * ((2 : ℝ) ^ k) ^ (-(p + 1)) = 2 ^ p * (1 / 2) ^ k := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [pow_succ, Real.mul_rpow h2k.le (by norm_num), mul_comm (((2 : ℝ) ^ k) ^ p), mul_assoc,
    ← Real.rpow_add h2k, show p + -(p + 1) = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div, inv_pow]

/-- **Moments of the dominator**: if `P(Y > t) ≤ C t^{-(p+1)}` for `t ≥ 1` (outer measure; no measurability of
`Y`), then `E (tailHull P Y)^p ≤ 1 + 2^{p+1} C`. -/
theorem lintegral_tailHull_rpow_le (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ≥0∞) {p C : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C)
    (hT : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal t < Y ω} ≤ ENNReal.ofReal (C * t ^ (-(p + 1)))) :
    ∫⁻ ω, tailHull P Y ω ^ p ∂P ≤ ENNReal.ofReal (1 + 2 ^ (p + 1) * C) := by
  set f : ℕ → Ω → ℝ≥0∞ := fun k => (levelHull P Y k).indicator fun _ => ENNReal.ofReal ((2 ^ (k + 1)) ^ p)
    with hf
  have hpt : ∀ ω, tailHull P Y ω ^ p ≤ 1 + ∑' k, f k ω := by
    intro ω
    unfold tailHull
    rcases le_total 1 (⨆ k : ℕ, (levelHull P Y k).indicator (fun _ => ENNReal.ofReal (2 ^ (k + 1))) ω)
      with h | h
    · rw [max_eq_right h]
      refine (iSup_rpow_le_tsum _ hp).trans (le_trans (le_of_eq ?_) le_add_self)
      refine tsum_congr fun k => ?_
      by_cases hk : ω ∈ levelHull P Y k
      · rw [hf]
        simp only [indicator_of_mem hk]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
      · rw [hf]
        simp only [indicator_of_notMem hk, ENNReal.zero_rpow_of_pos hp]
    · rw [max_eq_left h, ENNReal.one_rpow]
      exact le_self_add
  have hmeas : ∀ k, Measurable (f k) := fun k =>
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hk : ∀ k : ℕ, ∫⁻ ω, f k ω ∂P ≤ ENNReal.ofReal (2 ^ p * C * (1 / 2) ^ k) := by
    intro k
    have hmL : MeasurableSet (levelHull P Y k) := measurableSet_toMeasurable _ _
    show ∫⁻ ω, (levelHull P Y k).indicator (fun _ => ENNReal.ofReal ((2 ^ (k + 1)) ^ p)) ω ∂P ≤ _
    rw [lintegral_indicator_const hmL, levelHull, measure_toMeasurable]
    calc ENNReal.ofReal ((2 ^ (k + 1)) ^ p) * P {ω | ENNReal.ofReal (2 ^ k) < Y ω}
        ≤ ENNReal.ofReal ((2 ^ (k + 1)) ^ p) * ENNReal.ofReal (C * (2 ^ k) ^ (-(p + 1))) :=
          mul_le_mul_right (hT _ (one_le_pow₀ (by norm_num))) _
      _ = ENNReal.ofReal (2 ^ p * C * (1 / 2) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_left_comm, two_pow_rpow_mul_rpow_neg]
          ring
  calc ∫⁻ ω, tailHull P Y ω ^ p ∂P ≤ ∫⁻ ω, (1 + ∑' k, f k ω) ∂P := lintegral_mono hpt
    _ = 1 + ∑' k, ∫⁻ ω, f k ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun k => (hmeas k).aemeasurable]
    _ ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (2 ^ p * C * (1 / 2) ^ k) := by gcongr with k; exact hk k
    _ = ENNReal.ofReal (1 + 2 ^ (p + 1) * C) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_two).mul_left _), tsum_mul_left, tsum_geometric_two,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        ring

/-- The real identity behind the geometric weights: `((θ⁻¹)^n)^s · (A κ^n · B) = A B (κ^{1/2})^n` for
`θ = κ^{1/(2s)}`. -/
theorem geom_weight_identity {κ s A B : ℝ} (hκ : 0 < κ) (hs : 0 < s) (n : ℕ) :
    ((κ ^ (1 / (2 * s)))⁻¹ ^ n) ^ s * (A * κ ^ n * B) = A * B * (κ ^ (1 / 2 : ℝ)) ^ n := by
  have hθ : 0 < κ ^ (1 / (2 * s)) := Real.rpow_pos_of_pos hκ _
  have h1 : ((κ ^ (1 / (2 * s)))⁻¹ ^ n) ^ s = ((κ ^ (1 / 2 : ℝ))⁻¹) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hθ).le, mul_comm (n : ℝ) s, Real.rpow_mul (inv_pos.2 hθ).le,
      Real.inv_rpow hθ.le, ← Real.rpow_mul hκ.le, show 1 / (2 * s) * s = (1 / 2 : ℝ) by field_simp,
      Real.rpow_natCast]
  have h2 : κ ^ n = (κ ^ (1 / 2 : ℝ)) ^ n * (κ ^ (1 / 2 : ℝ)) ^ n := by
    rw [← mul_pow, ← Real.rpow_add hκ, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  rw [h1, h2, inv_pow]
  have h3 : (κ ^ (1 / 2 : ℝ)) ^ n ≠ 0 := pow_ne_zero _ (Real.rpow_pos_of_pos hκ _).ne'
  field_simp

/-- **Summing moments over scales**: let `Sₙ, Yₙ ≥ 0` be a.e.-measurable, `s > 0`, `p, q` conjugate exponents,
`(E Sₙ^{sp})^{1/p} ≤ A κ^n` with `0 < κ < 1` and `(E Yₙ^{sq})^{1/q} ≤ B`. Then `E (Σₙ Sₙ Yₙ)^s < ∞`. -/
theorem lintegral_tsum_mul_rpow_lt_top (P : Measure Ω) {S Y : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, AEMeasurable (S n) P) (hY : ∀ n, AEMeasurable (Y n) P) {s p q A B κ : ℝ} (hs : 0 < s)
    (hpq : p.HolderConjugate q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hSb : ∀ n, (∫⁻ ω, S n ω ^ (s * p) ∂P) ^ (1 / p) ≤ ENNReal.ofReal (A * κ ^ n))
    (hYb : ∀ n, (∫⁻ ω, Y n ω ^ (s * q) ∂P) ^ (1 / q) ≤ ENNReal.ofReal B) :
    ∫⁻ ω, (∑' n, S n ω * Y n ω) ^ s ∂P < ⊤ := by
  set θ : ℝ := κ ^ (1 / (2 * s)) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hκ0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one hκ0.le hκ1 (by positivity)
  have hσ0 : 0 < κ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hκ0 _
  have hσ1 : κ ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hκ0.le hκ1 (by norm_num)
  have hpt : ∀ ω, (∑' n, S n ω * Y n ω) ^ s ≤
      ENNReal.ofReal ((1 - θ)⁻¹) ^ s * ∑' n, (ENNReal.ofReal (θ⁻¹ ^ n) * (S n ω * Y n ω)) ^ s :=
    fun ω => tsum_rpow_le_geom _ hs hθ0 hθ1
  have hmeas : ∀ n, AEMeasurable (fun ω => (ENNReal.ofReal (θ⁻¹ ^ n) * (S n ω * Y n ω)) ^ s) P := fun n =>
    (((hS n).mul (hY n)).const_mul _).pow_const s
  have hterm : ∀ n, ∫⁻ ω, (ENNReal.ofReal (θ⁻¹ ^ n) * (S n ω * Y n ω)) ^ s ∂P ≤
      ENNReal.ofReal (A * B * (κ ^ (1 / 2 : ℝ)) ^ n) := by
    intro n
    have e : ∀ ω, (ENNReal.ofReal (θ⁻¹ ^ n) * (S n ω * Y n ω)) ^ s =
        ENNReal.ofReal ((θ⁻¹ ^ n) ^ s) * (S n ω ^ s * Y n ω ^ s) := fun ω => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq ((hS n).pow_const s) ((hY n).pow_const s)
    simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hH
    calc ENNReal.ofReal ((θ⁻¹ ^ n) ^ s) * ∫⁻ ω, S n ω ^ s * Y n ω ^ s ∂P
        ≤ ENNReal.ofReal ((θ⁻¹ ^ n) ^ s) * (ENNReal.ofReal (A * κ ^ n) * ENNReal.ofReal B) := by
          gcongr
          exact hH.trans (mul_le_mul' (hSb n) (hYb n))
      _ = ENNReal.ofReal (A * B * (κ ^ (1 / 2 : ℝ)) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
            hθdef, mul_assoc _ (A * κ ^ n) B, geom_weight_identity hκ0 hs n]
  have hfin : ∑' n : ℕ, ENNReal.ofReal (A * B * (κ ^ (1 / 2 : ℝ)) ^ n) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hσ0.le hσ1).mul_left _)]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ ω, (∑' n, S n ω * Y n ω) ^ s ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((1 - θ)⁻¹) ^ s *
          ∑' n, (ENNReal.ofReal (θ⁻¹ ^ n) * (S n ω * Y n ω)) ^ s ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal ((1 - θ)⁻¹) ^ s *
          ∑' n, ∫⁻ ω, (ENNReal.ofReal (θ⁻¹ ^ n) * (S n ω * Y n ω)) ^ s ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top),
          lintegral_tsum hmeas]
    _ ≤ ENNReal.ofReal ((1 - θ)⁻¹) ^ s * ∑' n : ℕ, ENNReal.ofReal (A * B * (κ ^ (1 / 2 : ℝ)) ^ n) := by
        gcongr with n
        exact hterm n
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.ofReal_ne_top) hfin

end Hull

end MinkowskiContent.Moments
