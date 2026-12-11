import ConformalDimension.Radial.Interfaces
import ConformalDimension.Radial.DecayShort

/-!
# PB11 tools: union bounds over index subsets, exponent bookkeeping, metric comparisons

Generic lemmas for the proof of blueprint B Proposition B10.1 (`ThinBandStatement`, packet PB11):

* `measure_le_card_filter_le` — the union bound over the `m`-subsets of an index set:
  `μ{#{i ∈ s : p ω i} ≥ m} ≤ Σ_{S ⊆ s, |S| = m} μ{∀ i ∈ S, p ω i}` (outer measure, no measurability);
* `measure_real_le_card_filter_le` — its form with a real threshold and a per-subset bound `Q^m`;
* `measure_union6_le` — the six-fold union bound;
* `two_pow_mul_pow_le_exp` — `2^n Q^m ≤ e^{−E n}` when `m ≥ δ' n` and `Q ≤ e^{−(E + log 2)/δ'}`;
* `card_Icc_int_le` — `#(ℤ ∩ [a, b]) ≤ max 0 (b − a + 1)`;
* `lowMark_le_mul` — lower marks are monotone under pointwise metric comparison.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB11

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-! ### Union bound over subsets -/

/-- **Union bound over subsets.** If at least `m` indices of `s` satisfy `p ω`, some `m`-subset of `s` consists of such
indices; hence `μ{m ≤ #{i ∈ s : p ω i}} ≤ Σ_{S ∈ powersetCard m s} μ{∀ i ∈ S, p ω i}` (outer measure). -/
theorem measure_le_card_filter_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ℕ)
    (p : Ω → ℕ → Prop) [∀ ω, DecidablePred (p ω)] (m : ℕ) :
    μ {ω | m ≤ (s.filter (p ω)).card} ≤ ∑ S ∈ s.powersetCard m, μ {ω | ∀ i ∈ S, p ω i} := by
  refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
  intro ω hω
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hω
  simp only [Set.mem_iUnion]
  exact ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans (Finset.filter_subset _ _), hcard⟩,
    fun i hi => (Finset.mem_filter.1 (hS hi)).2⟩

/-- **Union bound over subsets, real threshold.** If every `⌈x⌉₊`-subset `S` of `s` has
`μ{∀ i ∈ S, p ω i} ≤ Q^{⌈x⌉₊}`, then `μ{x ≤ #{i ∈ s : p ω i}} ≤ 2^{|s|} Q^{⌈x⌉₊}`. -/
theorem measure_real_le_card_filter_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ℕ)
    (p : Ω → ℕ → Prop) [∀ ω, DecidablePred (p ω)] (x : ℝ) {Q : ℝ}
    (h : ∀ S ∈ s.powersetCard ⌈x⌉₊, μ {ω | ∀ i ∈ S, p ω i} ≤ ENNReal.ofReal (Q ^ ⌈x⌉₊)) :
    μ {ω | x ≤ ((s.filter (p ω)).card : ℝ)} ≤ ENNReal.ofReal (2 ^ s.card * Q ^ ⌈x⌉₊) := by
  have e : {ω | x ≤ ((s.filter (p ω)).card : ℝ)} = {ω | ⌈x⌉₊ ≤ (s.filter (p ω)).card} := by
    ext ω
    simp only [mem_ofPred_eq, Nat.ceil_le]
  rw [e]
  refine (measure_le_card_filter_le μ s p _).trans ?_
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left ?_ _
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact_mod_cast Nat.choose_le_two_pow _ _

/-- Six-fold union bound (outer measure). -/
theorem measure_union6_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B C D E F : Set Ω) :
    μ (A ∪ B ∪ C ∪ D ∪ E ∪ F) ≤ μ A + μ B + μ C + μ D + μ E + μ F := by
  calc μ (A ∪ B ∪ C ∪ D ∪ E ∪ F) ≤ μ (A ∪ B ∪ C ∪ D ∪ E) + μ F := measure_union_le _ _
    _ ≤ μ (A ∪ B ∪ C ∪ D) + μ E + μ F := by gcongr; exact measure_union_le _ _
    _ ≤ μ (A ∪ B ∪ C) + μ D + μ E + μ F := by gcongr; exact measure_union_le _ _
    _ ≤ μ (A ∪ B) + μ C + μ D + μ E + μ F := by gcongr; exact measure_union_le _ _
    _ ≤ μ A + μ B + μ C + μ D + μ E + μ F := by gcongr; exact measure_union_le _ _

/-! ### Exponent bookkeeping -/

/-- `2^n Q^m ≤ e^{−E n}` when `m ≥ δ' n`, `0 ≤ Q ≤ e^{−(E + log 2)/δ'}` and `E ≥ 0`. -/
theorem two_pow_mul_pow_le_exp {n m : ℕ} {Q δ' E : ℝ} (hQ : 0 ≤ Q) (hδ' : 0 < δ') (hE : 0 ≤ E)
    (hQE : Q ≤ Real.exp (-(E + Real.log 2) / δ')) (hm : δ' * n ≤ m) :
    2 ^ n * Q ^ m ≤ Real.exp (-(E * n)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Q ^ m ≤ Real.exp (m * (-(E + Real.log 2) / δ')) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hQ hQE m
  have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2]
  calc Real.exp (n * Real.log 2) * Q ^ m ≤ Real.exp (n * Real.log 2) * Real.exp (m * (-(E + Real.log 2) / δ')) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (n * Real.log 2 + m * (-(E + Real.log 2) / δ')) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(E * n)) := by
        refine Real.exp_le_exp.2 ?_
        have hEl : 0 ≤ E + Real.log 2 := by linarith
        have h3 : (n : ℝ) * (E + Real.log 2) ≤ m * (E + Real.log 2) / δ' := by
          rw [le_div_iff₀ hδ']
          nlinarith
        have h4 : (m : ℝ) * (-(E + Real.log 2) / δ') = -(m * (E + Real.log 2) / δ') := by ring
        rw [h4]
        nlinarith

/-! ### Counting integers in an interval -/

/-- The number of integers in `[⌈a⌉, ⌊b⌋]` is at most `max 0 (b − a + 1)`. -/
theorem card_Icc_int_le (a b : ℝ) : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ max 0 (b - a + 1) := by
  rw [Int.card_Icc]
  rcases le_or_gt (⌊b⌋ + 1 - ⌈a⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h]
    simp
  · have h' : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg h.le
    have hc : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      rw [← h']; norm_cast
    rw [hc]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Int.floor_le b, Int.le_ceil a]

/-! ### Lower marks under metric comparison -/

variable {d : ℕ}

/-- **Lower marks under comparison.** If `D₁ ≤ C · D₂` pointwise (`C ≥ 0`), then `Low_{D₁} ≤ C · Low_{D₂}` for every
shell (PA-1's `lowMark`, an infimum of distances over the same index set). -/
theorem lowMark_le_mul {D₁ D₂ : ContMetric d} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x y, D₁.1 (x, y) ≤ C * D₂.1 (x, y))
    (c : Rd d) (a b : ℝ) : Hull.lowMark D₁ c a b ≤ C * Hull.lowMark D₂ c a b := by
  set S₂ : Set ℝ := {r | ∃ z w : Rd d, a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b ∧ ‖z - c‖ ≤ ‖w - z‖ ∧ r = D₂.1 (z, w)} with hS₂
  have hL₂ : Hull.lowMark D₂ c a b = sInf S₂ := rfl
  rcases S₂.eq_empty_or_nonempty with hS | hS
  · -- no admissible pair: both lower marks are `sInf ∅ = 0`
    have hS₁ : {r | ∃ z w : Rd d, a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b ∧ ‖z - c‖ ≤ ‖w - z‖ ∧ r = D₁.1 (z, w)} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z w h1 h2 h3 _
      have : D₂.1 (z, w) ∈ S₂ := ⟨z, w, h1, h2, h3, rfl⟩
      rw [hS] at this
      exact this
    have e1 : Hull.lowMark D₁ c a b = 0 := by
      show sInf _ = 0
      rw [hS₁, Real.sInf_empty]
    rw [e1, hL₂, hS, Real.sInf_empty, mul_zero]
  · rcases hC.eq_or_lt with hC0 | hCpos
    · -- `C = 0`: `D₁ ≡ 0` on admissible pairs
      obtain ⟨r, z, w, h1, h2, h3, rfl⟩ := hS
      have := (Hull.lowMark_le (D := D₁) h1 h2 h3).trans (h z w)
      rw [← hC0, zero_mul] at this ⊢
      exact this
    · rw [mul_comm, ← div_le_iff₀ hCpos, hL₂]
      refine le_csInf hS ?_
      rintro r ⟨z, w, h1, h2, h3, rfl⟩
      rw [div_le_iff₀ hCpos, mul_comm]
      exact (Hull.lowMark_le (D := D₁) h1 h2 h3).trans (h z w)

end ConformalDimension.Radial.PB11
