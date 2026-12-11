import PositiveQMetric.S14.B_Inputs
import Mathlib.Tactic

/-!
# SV-14.19: profile density dichotomy and canonical bi-Lipschitz comparison

Corollary 13.9 and the compressed argument before it, paper text lines
3226–3240 (PDF p. 60). The two density comparisons are SV-14.18 applied in
both directions (`ProfileDenseComparisonInput`, the exact form of the
SV-14.18 conclusion, with its constant chosen before the profile bound).
The only further inputs are one deterministic pair at which both metrics are
almost surely finite (Corollary 12.12) and separation (built into
`ExtMetric`, Proposition 12.3).

The constant `Cδ` of SV-14.18 is fixed *before* the sequence of thresholds
`1/(j+1)`; this is exactly what makes the contradiction work (blueprint
"Details for later use": a sequence of comparisons with constants growing
with `j` would not contradict separation). No scale covariance or scalar
uniqueness is used, so this precedes Propositions 13.10, 13.31 and 13.33.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S14

/-- The dyadic profile ratio `R_(2^-m) = cE(2^-m)/cD(2^-m)`. -/
def dyadicProfileRatio (cD cE : ℝ → ℝ) (m : ℕ) : ℝ :=
  cE ((2 : ℝ) ^ (-(m : ℝ))) / cD ((2 : ℝ) ^ (-(m : ℝ)))

/-- An extended distance bounded by a constant times a finite distance, for a
sequence of constants tending to zero, vanishes. -/
theorem ennreal_eq_zero_of_le_mul_tendsto {a b : ℝ≥0∞} (hb : b < ∞)
    (c : ℕ → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ j, a ≤ ENNReal.ofReal (c j) * b) : a = 0 := by
  have hbr : ∀ j, a ≤ ENNReal.ofReal (c j * b.toReal) := by
    intro j
    rw [ENNReal.ofReal_mul (hc0 j), ENNReal.ofReal_toReal hb.ne]
    exact h j
  have hfin : a < ∞ := (hbr 0).trans_lt ENNReal.ofReal_lt_top
  have hreal : ∀ j, a.toReal ≤ c j * b.toReal := fun j =>
    (ENNReal.toReal_le_toReal hfin.ne ENNReal.ofReal_ne_top).mpr (hbr j) |>.trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (hc0 j) ENNReal.toReal_nonneg))
  have hlim : Tendsto (fun j => c j * b.toReal) atTop (𝓝 0) := by
    simpa only [zero_mul] using hc.mul_const b.toReal
  have hle : a.toReal ≤ 0 := ge_of_tendsto' hlim hreal
  have hz : a.toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
  rcases (ENNReal.toReal_eq_zero_iff a).mp hz with h0 | htop
  · exact h0
  · exact absurd htop hfin.ne

/-- The core of SV-14.19: with `δ` fixed first and the SV-14.18 constant
independent of the threshold, small dyadic ratios cannot have density `δ` in
arbitrarily large blocks. The contradiction is obtained at one deterministic
pair where `D` is finite almost surely, using separation of `E`. -/
theorem eventually_few_small_ratios {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [NeZero μ] (D E : Ω → ExtMetric X) (cD cE : ℝ → ℝ)
    (h18 : ProfileDenseComparisonInput μ D E cD cE)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {x₀ y₀ : X} (hxy : x₀ ≠ y₀) (hfin : ∀ᵐ ω ∂μ, D ω (x₀, y₀) < ∞) :
    ∃ j : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
        dyadicProfileRatio cD cE m ≤ 1 / ((j : ℝ) + 1))).card : ℝ) < δ * n := by
  by_contra H
  push Not at H
  obtain ⟨Cδ, hCδ, hcomp⟩ := h18 δ hδ hδ1
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂μ, ∀ x y : X,
      E ω (x, y) ≤ ENNReal.ofReal (Cδ * (1 / ((j : ℝ) + 1))) * D ω (x, y) := by
    intro j
    apply hcomp _ (by positivity)
    intro N
    obtain ⟨n, hn, hcard⟩ := H j N
    exact ⟨n, hn, hcard⟩
  have hall := ae_all_iff.mpr hj
  obtain ⟨ω, hω, hωfin⟩ := (hall.and hfin).exists
  have hzero : E ω (x₀, y₀) = 0 := by
    apply ennreal_eq_zero_of_le_mul_tendsto hωfin (fun j : ℕ => Cδ * (1 / ((j : ℝ) + 1)))
      (fun j => by positivity)
    · simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Cδ
    · exact fun j => hω j x₀ y₀
  exact hxy (((E ω).eq_zero_iff x₀ y₀).mp hzero)

/-- Counting a smaller filter. -/
theorem card_filter_mono_real {s : Finset ℕ} {p q : ℕ → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ m, p m → q m) :
    ((s.filter p).card : ℝ) ≤ (s.filter q).card := by
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right s fun m _ hm => h m hm)

/-- SV-14.19, first conclusion: for every `0<δ≤1` there are deterministic
`0<a≤b` and `n₀` such that, in every block `[n,2n]` with `n ≥ n₀`, fewer than
`δn` levels have `R_(2^-m) < a` and fewer than `δn` have `R_(2^-m) > b`. -/
theorem canonical_profile_dense_window {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [NeZero μ] (D E : Ω → ExtMetric X) (cD cE : ℝ → ℝ)
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hDE : ProfileDenseComparisonInput μ D E cD cE)
    (hED : ProfileDenseComparisonInput μ E D cE cD)
    {x₀ y₀ : X} (hxy : x₀ ≠ y₀) (hfinD : ∀ᵐ ω ∂μ, D ω (x₀, y₀) < ∞)
    (hfinE : ∀ᵐ ω ∂μ, E ω (x₀, y₀) < ∞)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ a b : ℝ, ∃ n₀ : ℕ, 0 < a ∧ a ≤ b ∧ ∀ n, n₀ ≤ n →
      (((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
          dyadicProfileRatio cD cE m < a)).card : ℝ) < δ * n ∧
      (((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
          b < dyadicProfileRatio cD cE m)).card : ℝ) < δ * n := by
  classical
  obtain ⟨j, n₁, hlow⟩ := eventually_few_small_ratios μ D E cD cE hDE hδ hδ1 hxy hfinD
  obtain ⟨k, n₂, hhigh⟩ := eventually_few_small_ratios μ E D cE cD hED hδ hδ1 hxy hfinE
  set a : ℝ := 1 / ((j : ℝ) + 1) with ha
  have hapos : 0 < a := by positivity
  set b : ℝ := max a ((k : ℝ) + 1) with hb
  refine ⟨a, b, max n₁ n₂, hapos, le_max_left _ _, fun n hn => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt (card_filter_mono_real fun m hm => le_of_lt hm) ?_
    exact hlow n ((le_max_left _ _).trans hn)
  · refine lt_of_le_of_lt (card_filter_mono_real fun m (hm : b < _) => ?_)
      (hhigh n ((le_max_right _ _).trans hn))
    -- `R > b ≥ k+1` gives the reversed ratio `< 1/(k+1)`.
    have hm' : (k : ℝ) + 1 < dyadicProfileRatio cD cE m := (le_max_right _ _).trans_lt hm
    have hpos : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
    have hD := hcD _ hpos
    have hE := hcE _ hpos
    unfold dyadicProfileRatio at hm' ⊢
    rw [div_le_div_iff₀ hE (by positivity), one_mul]
    rw [lt_div_iff₀ hD] at hm'
    linarith

/-- Positive density of the two-sided window, used for both final applications
of SV-14.18. -/
theorem window_density_of_tails {cD cE : ℝ → ℝ} {a b : ℝ} {n₀ : ℕ}
    (htail : ∀ n, n₀ ≤ n →
      (((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
          dyadicProfileRatio cD cE m < a)).card : ℝ) < (1 / 8) * n ∧
      (((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
          b < dyadicProfileRatio cD cE m)).card : ℝ) < (1 / 8) * n) :
    ∀ n, n₀ ≤ n →
      (1 / 8 : ℝ) * n ≤ ((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
        a ≤ dyadicProfileRatio cD cE m ∧ dyadicProfileRatio cD cE m ≤ b)).card := by
  classical
  intro n hn
  obtain ⟨h1, h2⟩ := htail n hn
  set s := Finset.Icc n (2 * n)
  have hs : (s.card : ℝ) = n + 1 := by
    have h : s.card = n + 1 := by simp only [s, Nat.card_Icc]; omega
    rw [h]
    push_cast
    ring
  have hsplit : s.card ≤ (s.filter (fun m => dyadicProfileRatio cD cE m < a)).card +
      (s.filter (fun m => b < dyadicProfileRatio cD cE m)).card +
      (s.filter (fun m => a ≤ dyadicProfileRatio cD cE m ∧
        dyadicProfileRatio cD cE m ≤ b)).card := by
    calc s.card ≤ ((s.filter (fun m => dyadicProfileRatio cD cE m < a)) ∪
          (s.filter (fun m => b < dyadicProfileRatio cD cE m)) ∪
          (s.filter (fun m => a ≤ dyadicProfileRatio cD cE m ∧
            dyadicProfileRatio cD cE m ≤ b))).card := by
          apply Finset.card_le_card
          intro m hm
          simp only [Finset.mem_union, Finset.mem_filter]
          by_cases ha : dyadicProfileRatio cD cE m < a
          · exact Or.inl (Or.inl ⟨hm, ha⟩)
          by_cases hb : b < dyadicProfileRatio cD cE m
          · exact Or.inl (Or.inr ⟨hm, hb⟩)
          · exact Or.inr ⟨hm, le_of_not_gt ha, le_of_not_gt hb⟩
      _ ≤ _ := (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hsplitR : (s.card : ℝ) ≤
      ((s.filter (fun m => dyadicProfileRatio cD cE m < a)).card : ℝ) +
      (s.filter (fun m => b < dyadicProfileRatio cD cE m)).card +
      (s.filter (fun m => a ≤ dyadicProfileRatio cD cE m ∧
        dyadicProfileRatio cD cE m ≤ b)).card := by exact_mod_cast hsplit
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- SV-14.19, second conclusion: a deterministic `C ≥ 1` with
`C⁻¹ D ≤ E ≤ C D` simultaneously on all pairs, on one probability-one event.
SV-14.18 is applied with `R_* = b` on the window, and to the reversed ratio
with `R_* = 1/a`. -/
theorem canonical_metric_bilipschitz {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [NeZero μ] (D E : Ω → ExtMetric X) (cD cE : ℝ → ℝ)
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hDE : ProfileDenseComparisonInput μ D E cD cE)
    (hED : ProfileDenseComparisonInput μ E D cE cD)
    {x₀ y₀ : X} (hxy : x₀ ≠ y₀) (hfinD : ∀ᵐ ω ∂μ, D ω (x₀, y₀) < ∞)
    (hfinE : ∀ᵐ ω ∂μ, E ω (x₀, y₀) < ∞) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᵐ ω ∂μ, ∀ x y : X,
      ENNReal.ofReal C⁻¹ * D ω (x, y) ≤ E ω (x, y) ∧
        E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y) := by
  classical
  obtain ⟨a, b, n₀, ha, hab, htail⟩ := canonical_profile_dense_window μ D E cD cE hcD hcE
    hDE hED hxy hfinD hfinE (1 / 8) (by norm_num) (by norm_num)
  have hwin := window_density_of_tails htail
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨C₁, hC₁, hcomp₁⟩ := hDE (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hcomp₂⟩ := hED (1 / 8) (by norm_num) (by norm_num)
  have hEle := hcomp₁ b hb fun N => ⟨max N n₀, le_max_left _ _,
    (hwin _ (le_max_right _ _)).trans (card_filter_mono_real fun m hm => hm.2)⟩
  have hDle := hcomp₂ (1 / a) (by positivity) fun N => ⟨max N n₀, le_max_left _ _,
    (hwin _ (le_max_right _ _)).trans (card_filter_mono_real fun m hm => by
      have hpos : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
      have hD := hcD _ hpos
      have hE := hcE _ hpos
      have h1 := hm.1
      unfold dyadicProfileRatio at h1
      rw [le_div_iff₀ hD] at h1
      rw [div_le_div_iff₀ hE ha, one_mul]
      linarith)⟩
  set C : ℝ := max 1 (max (C₁ * b) (C₂ * (1 / a))) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := one_pos.trans_le hC1
  refine ⟨C, hC1, ?_⟩
  filter_upwards [hEle, hDle] with ω hE hD x y
  constructor
  · have h := hD x y
    have hmono : ENNReal.ofReal (C₂ * (1 / a)) ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
    have h' : D ω (x, y) ≤ ENNReal.ofReal C * E ω (x, y) := h.trans (mul_le_mul' hmono le_rfl)
    calc ENNReal.ofReal C⁻¹ * D ω (x, y)
        ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * E ω (x, y)) := mul_le_mul' le_rfl h'
      _ = E ω (x, y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le),
          inv_mul_cancel₀ hCpos.ne', ENNReal.ofReal_one, one_mul]
  · exact (hE x y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans (le_max_right _ _))) le_rfl)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.eventually_few_small_ratios
#print axioms PositiveQMetric.S14.canonical_profile_dense_window
#print axioms PositiveQMetric.S14.canonical_metric_bilipschitz
