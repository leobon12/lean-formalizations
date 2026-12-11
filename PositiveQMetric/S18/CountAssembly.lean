import PositiveQMetric.S18.OutputCount
import PositiveQMetric.S18.AllowedInputs

/-!
# SV-18.16 + SV-18.19: from allowed inputs to the weighted many-output count

Proposition 13.31, (13.27)–(13.30), paper text lines 4426–4461 (PDF pp. 83–84).
The combinatorial glue between the separated-input count (SV-18.16), the
survivor map `I ↦ Z ⊆ I` with `|Z| ≥ m₀ = ⌈κ₁k⌉` and `h ∈ A_Z`
(SV-18.17/.18), and the fibre count of SV-18.19:

`weighted_output_count_of_allowed`: for a label universe of size `N ≥ 2k`
with `2Xk(k-1)+1 ≤ N` (each label forbids at most `X` labels), if every
allowed `k`-subset `I` has an output `out I ⊆ I` of size `≥ m₀` satisfying the
output predicate `Good`, then with `0 < v ≤ 1 ≤ ...`, `v ≤ Nq`:
`(2^{k+1}k!)⁻¹ v^k ≤ Σ_{m=m₀}^k q^m #{Z ⊆ universe : |Z| = m, Good Z}`.

The per-input survivor existence (13.19 insertion/restoration contracts with
SV-18.17's pruning and SV-18.18's fractions) is the hypothesis `hout`; it is
pointwise in `h`, and `Good` is the literal output event read at `h`.
-/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric

/-- SV-18.16/SV-18.19: the weighted output count from the allowed inputs. -/
theorem weighted_output_count_of_allowed {α : Type*} [DecidableEq α]
    (s : Finset α) (k m₀ : ℕ) (F : α → Finset α) (X : ℕ)
    (hF : ∀ i ∈ s, (F i).card ≤ X) (hNk : 2 * k ≤ s.card)
    (hN : 2 * X * (k * (k - 1)) + 1 ≤ s.card)
    (Good : Finset α → Prop) [DecidablePred Good] (out : Finset α → Finset α)
    (hout : ∀ I ∈ allowedInputs s k F, out I ⊆ I ∧ m₀ ≤ (out I).card ∧ Good (out I))
    {q v : ℝ} (hq : 0 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1) (hunit : v ≤ (s.card : ℝ) * q) :
    ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * v ^ k ≤
      ∑ m ∈ Finset.Icc m₀ k, q ^ m *
        ((s.powerset.filter (fun Z => Z.card = m ∧ Good Z)).card : ℝ) := by
  set I := allowedInputs s k F with hIdef
  have hIsub : I ⊆ s.powersetCard k := Finset.filter_subset _ _
  have hhalf : (s.card.choose k : ℝ) ≤ 2 * (I.card : ℝ) := by
    exact_mod_cast card_allowed_inputs_ge_half s k F X hF hN
  have hlarge := half_subsets_card_lower_bound (M := I.card) hNk hhalf
  have hNpos : 0 < s.card := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hunit; linarith
    · exact h
  have hcount := weighted_output_count_by_size s I k m₀ hIsub out
    (fun t ht => (hout t ht).1) (fun t ht => (hout t ht).2.1) hq hv hv1 hunit hNpos hlarge
  refine hcount.trans (Finset.sum_le_sum fun m _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq m)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro Z hZ
  obtain ⟨hZimg, hZm⟩ := Finset.mem_filter.mp hZ
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hZimg
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hZm, (hout t ht).2.2⟩
  exact (hout t ht).1.trans (Finset.mem_powersetCard.mp (hIsub ht)).1

open Classical in
/-- SV-18.19 in the deterministic-universe form used by PR-SV-18-B's
`S18WeightedOutputCountInput`: the visited label set `s` lies in the
deterministic bin universe (`hU`: every `m`-subset of `s` is in `U m`), and the
survivor of every allowed input satisfies the literal output event read at the
field (`Ev m Z`). -/
theorem weighted_count_in_universe {α Fld : Type*} [DecidableEq α]
    (s : Finset α) (k m₀ : ℕ) (F : α → Finset α) (X : ℕ)
    (hF : ∀ i ∈ s, (F i).card ≤ X) (hNk : 2 * k ≤ s.card)
    (hN : 2 * X * (k * (k - 1)) + 1 ≤ s.card)
    (U : ℕ → Finset (Finset α)) (hU : ∀ m Z, Z ⊆ s → Z.card = m → Z ∈ U m)
    (Ev : ℕ → Finset α → Set Fld) (g : Fld) (out : Finset α → Finset α)
    (hout : ∀ I ∈ allowedInputs s k F, out I ⊆ I ∧ m₀ ≤ (out I).card ∧
      g ∈ Ev (out I).card (out I))
    {q v : ℝ} (hq : 0 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1) (hunit : v ≤ (s.card : ℝ) * q) :
    ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * v ^ k ≤
      ∑ m ∈ Finset.Icc m₀ k, q ^ m * (((U m).filter (fun Z => g ∈ Ev m Z)).card : ℝ) := by
  have h := weighted_output_count_of_allowed s k m₀ F X hF hNk hN
    (fun Z => g ∈ Ev Z.card Z) out hout hq hv hv1 hunit
  refine h.trans (Finset.sum_le_sum fun m _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq m)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro Z hZ
  obtain ⟨hZs, hZm, hZg⟩ := Finset.mem_filter.mp hZ
  refine Finset.mem_filter.mpr ⟨hU m Z (Finset.mem_powerset.mp hZs) hZm, ?_⟩
  rw [← hZm]; exact hZg

end PositiveQMetric

#print axioms PositiveQMetric.weighted_output_count_of_allowed
#print axioms PositiveQMetric.weighted_count_in_universe
