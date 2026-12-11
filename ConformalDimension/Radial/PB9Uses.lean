import ConformalDimension.Radial.Interfaces

/-!
# Remark B8.2: the range hypothesis in the two uses of Lemma B8.1 (packet PB9)

Lemma B8.1 (`MarksBufferedStatement`) carries the range hypothesis `U ≤ C₂ Σ_i A_i`. Its two uses verify it as follows
(blueprint B, Remark B8.2):

* **B9 (envelopes)**: the selected cells lie in a `u`-range whose length is bounded by an affine combination of
  `Σ_k A_k` and of the number of cells (`nL ≤ c⁻¹ Σ T_k`, `L ≤ (2/ε) T_k`, `T_k < 2A_k`). The generic form is
  `MarksBufferedStatement.affineRange`: the range hypothesis may be replaced by `U ≤ κ₁ Σ_i A_i + κ₂ |S|` (weights
  `A_i ≥ A₀ ≥ 1`), with `C₂ = κ₁ + κ₂ + 1`.
* **B10 (thin bands)**: the intervals `I_{R_j}` (`j ∈ S`, `|S| ≥ δn`) all have weight `A_j = K₀` and lie in a `u`-range
  of length `≤ nK₀/ξ + 1`; `MarksBufferedStatement.countRange` takes the range hypothesis `U ≤ κ n K₀ + 1` with
  `δn ≤ |S|`, `n ≥ 1` (then `U ≤ (κ/δ + 1) |S| K₀`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d}

/-- **Remark B8.2, generic (affine) range hypothesis.** Under Lemma B8.1, for every `κ₁, κ₂ ≥ 0` the range hypothesis
may be replaced by `U ≤ κ₁ Σ_i A_i + κ₂ |S|`, at the price of weights `A_i ≥ A₀ ≥ 1`. -/
theorem MarksBufferedStatement.affineRange (hMB : MarksBufferedStatement d ξ a γ L) {c₀ c₁ v κ₁ κ₂ B : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hv : 0 < v) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hB : 0 < B) :
    ∃ A₀ C : ℝ, 1 ≤ A₀ ∧ 0 ≤ C ∧
      ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
        (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
        U ≤ κ₁ * ∑ i ∈ S, A i + κ₂ * S.card →
        palmLaw d a ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))) := by
  obtain ⟨A₀, C, -, hC, h⟩ := hMB c₀ c₁ v (κ₁ + κ₂ + 1) B hc₀ hc₁ hv (by linarith) hB
  refine ⟨max A₀ 1, C, le_max_right _ _, hC, fun S b c A u₀ U hbc hlen hA hdisj hrange hU => ?_⟩
  refine h S b c A u₀ U hbc hlen (fun i hi => (le_max_left _ _).trans (hA i hi)) hdisj hrange ?_
  have hA1 : ∀ i ∈ S, 1 ≤ A i := fun i hi => (le_max_right _ _).trans (hA i hi)
  have hcard : (S.card : ℝ) ≤ ∑ i ∈ S, A i := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_le_sum hA1
  have hsum : 0 ≤ ∑ i ∈ S, A i := Finset.sum_nonneg fun i hi => zero_le_one.trans (hA1 i hi)
  nlinarith

/-- **Remark B8.2, use in B10 (equal weights, counted range).** Cores `I_i`, `i ∈ S`, all of weight `K₀ ≥ A₀`, at least
`δn` of them (`n ≥ 1`), in a `u`-range of length `U ≤ κ n K₀ + 1`:
`P_*[sup_{I_i} M(t(·)) > e^{vK₀} ∀ i ∈ S] ≤ C^{|S|} e^{−B|S|K₀}`. -/
theorem MarksBufferedStatement.countRange (hMB : MarksBufferedStatement d ξ a γ L) {c₀ c₁ v κ δ B : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hv : 0 < v) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ A₀ C : ℝ, 1 ≤ A₀ ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (S : Finset ℕ) (b c : ℕ → ℝ) (K₀ u₀ U : ℝ), 1 ≤ n → δ * n ≤ S.card → A₀ ≤ K₀ →
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * K₀) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * K₀ ≤ b j - c₁ * K₀ ∨ c j + c₁ * K₀ ≤ b i - c₁ * K₀) →
        (∀ i ∈ S, u₀ ≤ b i - c₁ * K₀ ∧ c i + c₁ * K₀ ≤ u₀ + U) →
        U ≤ κ * n * K₀ + 1 →
        palmLaw d a ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (v * K₀)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B * (S.card * K₀)))) := by
  obtain ⟨A₀, C, hA₀, hC, h⟩ := hMB.affineRange (κ₁ := κ / δ) (κ₂ := 1) hc₀ hc₁ hv (by positivity) zero_le_one hB
  refine ⟨A₀, C, hA₀, hC, fun n S b c K₀ u₀ U hn hcount hK₀ hbc hlen hdisj hrange hU => ?_⟩
  have hsum : ∑ _i ∈ S, K₀ = S.card * K₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h' := h S b c (fun _ => K₀) u₀ U hbc hlen (fun _ _ => hK₀) hdisj hrange ?_
  · rwa [hsum] at h'
  · rw [hsum]
    have hK1 : 1 ≤ K₀ := hA₀.trans hK₀
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcard1 : (1 : ℝ) ≤ S.card := by
      have : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hcount
      have : 0 < S.card := by exact_mod_cast this
      exact_mod_cast this
    have hnS : (n : ℝ) ≤ S.card / δ := by rw [le_div_iff₀ hδ]; linarith
    have h1 : κ * n * K₀ ≤ κ / δ * (S.card * K₀) := by
      have : κ * n ≤ κ * (S.card / δ) := mul_le_mul_of_nonneg_left hnS hκ
      calc κ * n * K₀ ≤ κ * (S.card / δ) * K₀ := mul_le_mul_of_nonneg_right this (by linarith)
        _ = κ / δ * (S.card * K₀) := by ring
    linarith

end ConformalDimension.Radial
