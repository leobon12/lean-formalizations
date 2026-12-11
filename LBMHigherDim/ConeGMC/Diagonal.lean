import Mathlib

/-!
# A diagonal sequence for countably many limits in measure (blueprint L5, proof of Lemma L5.19 (a))

`exists_seq_ae_tendsto_of_tendstoInMeasure`: countably many families `f_i(ε)` converging in measure as `ε → 0⁺` converge
almost surely along ONE deterministic sequence `ε_k ↓ 0` (Lemma L5.19 (a): "a fixed sequence `ε_k ↓ 0` that converges a.s.
for a countable convergence-determining family"). Proof: `ε_k` makes the `k`-th error of the first `k + 1` families at most
`2^{−k}` outside a set of measure at most `2^{−k}`; Borel–Cantelli. No measurability is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

/-- **Diagonal sequence** (blueprint L5, proof of Lemma L5.19 (a)): countably many families converging in measure as
`ε → 0⁺` converge almost surely along one deterministic sequence `ε_k → 0`, `ε_k > 0`. -/
theorem exists_seq_ae_tendsto_of_tendstoInMeasure {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Countable ι]
    [PseudoEMetricSpace E] {f : ι → ℝ → Ω → E} {F : ι → Ω → E}
    (h : ∀ i, TendstoInMeasure P (f i) (𝓝[>] 0) (F i)) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => f i (ε k) ω) atTop (𝓝 (F i ω)) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun k => 1 / ((k : ℝ) + 1), fun k => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      ae_of_all _ fun ω i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hk : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((k : ℝ) + 1) ∧ ∀ i ∈ Finset.range (k + 1),
      P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ edist (f (e i) ε ω) (F (e i) ω)} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.pow_pos (by norm_num) k
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (1 / ((k : ℝ) + 1)) := Ioo_mem_nhdsGT (by positivity)
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (k + 1),
        P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ edist (f (e i) ε ω) (F (e i) ω)} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      refine (Finset.eventually_all _).2 fun i _ => ?_
      exact (ENNReal.tendsto_nhds_zero.1 (h (e i) _ hpos)) _ hpos
    obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
    exact ⟨ε, hε1.1, hε1.2, hε2⟩
  choose ε hε0 hε1 hε2 using hk
  refine ⟨ε, hε0, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k => (hε0 k).le) fun k => (hε1 k).le
  rw [ae_all_iff]
  intro i
  obtain ⟨i₀, rfl⟩ := he i
  set S : ℕ → Set Ω := fun k => {ω | (2⁻¹ : ℝ≥0∞) ^ (k + i₀) ≤ edist (f (e i₀) (ε (k + i₀)) ω) (F (e i₀) ω)}
    with hS
  have hSle : ∀ k, P (S k) ≤ (2⁻¹ : ℝ≥0∞) ^ i₀ * (2⁻¹ : ℝ≥0∞) ^ k := fun k => by
    rw [← pow_add, add_comm i₀ k]
    exact hε2 (k + i₀) i₀ (Finset.mem_range.2 (by omega))
  have hsum : ∑' k, P (S k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hSle)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ?_
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).ne'
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [← tendsto_add_atTop_iff_nat i₀, tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k + i₀)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp (tendsto_add_atTop_nat i₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hω] with k hk
  simp only [hS, mem_ofPred_eq, not_le] at hk
  exact hk.le

end LBMHigherDim
