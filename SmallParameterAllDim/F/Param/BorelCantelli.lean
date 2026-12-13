import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Borel–Cantelli along dyadic slabs (packet PF-BC of `planning/PLAN-F.md`)

F p. 18–19, proof of Proposition 7.1 (and of Proposition 6.1 via §7): the slab bounds
`P(∃ ξ ∈ [a, 2a], Y_ξ > C a^{1+β}) ≤ C a^m` at the dyadic scales `a = a₀ 2^{-k}` are summable, so by Borel–Cantelli,
almost surely `Y_ξ = O(ξ^{1+β})` through all real `ξ ↓ 0`; a sequence `β_j ↑ θ` gives every `β < θ` on one null set.

Deterministic plus Mathlib's Borel–Cantelli (`MeasureTheory.ae_eventually_notMem`, valid for the outer measure, so
**no measurability** of the slab events is needed: the plan's optional `NullMeasurableSet` hypotheses are not used).

Main results:
* `ae_eventually_le_of_slab`: one exponent `β`, any slab rate `a^m` with `m > 0`;
* `ae_isBigO_of_slab_pow`: every `β < θ` on one null set, slab rate `a^m`, `m > 0`;
* `ae_isBigO_of_slab`: the plan's statement (slab rate `a^2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- The dyadic scales `a₀ 2^{-k}` reach below every positive level, from any starting index. -/
private lemma exists_dyadic_le {a₀ ξ : ℝ} (ha₀ : 0 < a₀) (hξ : 0 < ξ) (K : ℕ) :
    ∃ n : ℕ, a₀ * (1 / 2 : ℝ) ^ (K + n) ≤ ξ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hξ ha₀) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  have h1 : (1 / 2 : ℝ) ^ (K + n) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : a₀ * (1 / 2 : ℝ) ^ n < ξ := by
    have := mul_lt_mul_of_pos_left hn ha₀
    rwa [mul_div_cancel₀ _ ha₀.ne'] at this
  exact (mul_le_mul_of_nonneg_left h1 ha₀.le).trans h2.le

/-- Every `ξ ∈ (0, a₀ 2^{-K}]` lies in a dyadic slab `[a₀ 2^{-k}, 2 a₀ 2^{-k}]` with `k ≥ K`. -/
private lemma exists_slab {a₀ ξ : ℝ} (ha₀ : 0 < a₀) (hξ : 0 < ξ) {K : ℕ}
    (hK : ξ ≤ a₀ * (1 / 2 : ℝ) ^ K) :
    ∃ k : ℕ, K ≤ k ∧ a₀ * (1 / 2 : ℝ) ^ k ≤ ξ ∧ ξ ≤ 2 * (a₀ * (1 / 2 : ℝ) ^ k) := by
  classical
  have hex := exists_dyadic_le ha₀ hξ K
  set n := Nat.find hex with hn
  have hspec : a₀ * (1 / 2 : ℝ) ^ (K + n) ≤ ξ := Nat.find_spec hex
  refine ⟨K + n, by omega, hspec, ?_⟩
  rcases Nat.eq_zero_or_eq_succ_pred n with h0 | hs
  · rw [h0, add_zero] at hspec ⊢
    have : (0 : ℝ) ≤ a₀ * (1 / 2 : ℝ) ^ K := by positivity
    linarith
  · have hlt : n - 1 < n := by omega
    have hnot : ¬ a₀ * (1 / 2 : ℝ) ^ (K + (n - 1)) ≤ ξ := Nat.find_min hex hlt
    push Not at hnot
    have heq : a₀ * (1 / 2 : ℝ) ^ (K + (n - 1)) = 2 * (a₀ * (1 / 2 : ℝ) ^ (K + n)) := by
      have : K + n = (K + (n - 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    linarith

/-- **Borel–Cantelli on dyadic slabs, one exponent.** If the slab events at every scale `a ∈ (0, a₀]` have outer
probability at most `C a^m` (`m > 0`), then almost surely `Y ξ ≤ max C 0 · ξ^{1+β}` for all small `ξ > 0`.
No measurability is assumed. -/
theorem ae_eventually_le_of_slab {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ≥0∞} {β m a₀ C : ℝ} (hβ : 0 ≤ 1 + β) (hm : 0 < m) (ha₀ : 0 < a₀)
    (hslab : ∀ a ∈ Ioc (0 : ℝ) a₀,
      P {ω | ∃ ξ ∈ Icc a (2 * a), ENNReal.ofReal (C * a ^ (1 + β)) < Y ξ ω} ≤ ENNReal.ofReal (C * a ^ m)) :
    ∀ᵐ ω ∂P, ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      Y ξ ω ≤ ENNReal.ofReal (max C 0 * ξ ^ (1 + β)) := by
  set a : ℕ → ℝ := fun k => a₀ * (1 / 2 : ℝ) ^ k with ha
  have ha_pos : ∀ k, 0 < a k := fun k => by positivity
  have ha_le : ∀ k, a k ≤ a₀ := fun k => by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := mul_le_mul_of_nonneg_left this ha₀.le
    rwa [mul_one] at h
  set s : ℕ → Set Ω :=
    fun k => {ω | ∃ ξ ∈ Icc (a k) (2 * a k), ENNReal.ofReal (C * a k ^ (1 + β)) < Y ξ ω} with hs
  -- the summable majorant
  set r : ℝ := (1 / 2 : ℝ) ^ m with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hm
  set f : ℕ → ℝ := fun k => max C 0 * a₀ ^ m * r ^ k with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hfs : Summable f := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hak : ∀ k, a k ^ m = a₀ ^ m * r ^ k := fun k => by
    rw [ha, Real.mul_rpow ha₀.le (by positivity), hr, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) m]
  have hle : ∀ k, P (s k) ≤ ENNReal.ofReal (f k) := fun k => by
    refine (hslab (a k) ⟨ha_pos k, ha_le k⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hf, hak k]
    have : (0 : ℝ) ≤ a₀ ^ m * r ^ k := by positivity
    calc C * (a₀ ^ m * r ^ k) ≤ max C 0 * (a₀ ^ m * r ^ k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = max C 0 * a₀ ^ m * r ^ k := by ring
  have hsum : (∑' k, P (s k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 hω
  refine ⟨a K, ha_pos K, fun ξ hξ => ?_⟩
  obtain ⟨k, hkK, hk1, hk2⟩ := exists_slab ha₀ hξ.1 hξ.2
  have hnot := hK k hkK
  simp only [hs, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  refine (hnot ξ ⟨hk1, hk2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : a k ^ (1 + β) ≤ ξ ^ (1 + β) := Real.rpow_le_rpow (ha_pos k).le hk1 hβ
  have h0 : 0 ≤ a k ^ (1 + β) := Real.rpow_nonneg (ha_pos k).le _
  calc C * a k ^ (1 + β) ≤ max C 0 * a k ^ (1 + β) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * ξ ^ (1 + β) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

/-- **Borel–Cantelli along slabs, every exponent below `θ` on one null set** (slab rate `a^m`, any `m > 0`). -/
theorem ae_isBigO_of_slab_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ≥0∞} {θ m : ℝ} (hθ : 0 < θ) (hm : 0 < m)
    (hslab : ∀ β : ℝ, 0 < β → β < θ → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioc (0 : ℝ) a₀,
      P {ω | ∃ ξ ∈ Icc a (2 * a), ENNReal.ofReal (C * a ^ (1 + β)) < Y ξ ω} ≤ ENNReal.ofReal (C * a ^ m)) :
    ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β → β < θ → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      Y ξ ω ≤ ENNReal.ofReal (C * ξ ^ (1 + β)) := by
  -- the exponents `β_j = θ (j+1)/(j+2) ↑ θ`
  set b : ℕ → ℝ := fun j => θ * ((j + 1 : ℝ) / (j + 2)) with hb
  have hb_pos : ∀ j, 0 < b j := fun j => by positivity
  have hb_lt : ∀ j, b j < θ := fun j => by
    have : (j + 1 : ℝ) / (j + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    simpa [hb] using mul_lt_mul_of_pos_left this hθ
  have hj : ∀ j, ∀ᵐ ω ∂P, ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      Y ξ ω ≤ ENNReal.ofReal (C * ξ ^ (1 + b j)) := fun j => by
    obtain ⟨a₀, C, ha₀, h⟩ := hslab (b j) (hb_pos j) (hb_lt j)
    filter_upwards [ae_eventually_le_of_slab (by linarith [hb_pos j]) hm ha₀ h] with ω ⟨ξ₁, hξ₁, hω⟩
    exact ⟨max C 0, ξ₁, hξ₁, hω⟩
  filter_upwards [ae_all_iff.2 hj] with ω hω β hβ hβθ
  -- choose `j` with `β ≤ β_j`
  obtain ⟨j, hjn⟩ := exists_nat_gt (θ / (θ - β))
  have hθβ : 0 < θ - β := by linarith
  have hbj : β ≤ b j := by
    have h2 : (0 : ℝ) < j + 2 := by positivity
    have hlt : θ < (θ - β) * (j + 2) := by
      have := (div_lt_iff₀ hθβ).1 hjn
      nlinarith
    have : b j = θ - θ / (j + 2) := by
      rw [hb]; field_simp; ring
    rw [this]
    have : θ / (j + 2) ≤ θ - β := by
      rw [div_le_iff₀ h2]; linarith
    linarith
  obtain ⟨C, ξ₁, hξ₁, hle⟩ := hω j
  refine ⟨max C 0, min ξ₁ 1, lt_min hξ₁ one_pos, fun ξ hξ => ?_⟩
  have hξ1 : ξ ≤ ξ₁ := hξ.2.trans (min_le_left _ _)
  have hξ2 : ξ ≤ 1 := hξ.2.trans (min_le_right _ _)
  refine (hle ξ ⟨hξ.1, hξ1⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : ξ ^ (1 + b j) ≤ ξ ^ (1 + β) :=
    Real.rpow_le_rpow_of_exponent_ge hξ.1 hξ2 (by linarith)
  have h0 : 0 ≤ ξ ^ (1 + b j) := Real.rpow_nonneg hξ.1.le _
  calc C * ξ ^ (1 + b j) ≤ max C 0 * ξ ^ (1 + b j) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * ξ ^ (1 + β) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

/-- **PF-BC (plan statement).** Slab bounds `P(∃ ξ ∈ [a, 2a], Y_ξ > C a^{1+β}) ≤ C a²` for every `β < θ` give,
almost surely, `Y_ξ = O(ξ^{1+β})` for every `β < θ` through all real `ξ ↓ 0`. The probability-measure hypothesis is
not needed (kept for the plan's signature). -/
theorem ae_isBigO_of_slab {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ≥0∞} {θ : ℝ} (hθ : 0 < θ)
    (hslab : ∀ β : ℝ, 0 < β → β < θ → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioc (0 : ℝ) a₀,
      P {ω | ∃ ξ ∈ Icc a (2 * a), ENNReal.ofReal (C * a ^ (1 + β)) < Y ξ ω} ≤ ENNReal.ofReal (C * a ^ (2 : ℝ))) :
    ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β → β < θ → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      Y ξ ω ≤ ENNReal.ofReal (C * ξ ^ (1 + β)) :=
  ae_isBigO_of_slab_pow hθ two_pos hslab

end SmallParameterAllDim.F
