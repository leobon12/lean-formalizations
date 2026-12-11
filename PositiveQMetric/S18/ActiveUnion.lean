import PositiveQMetric.S18.ShiftedCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SV-18.21: the union of shifted active labels has size `O(k)`

Proposition 13.31, display (13.31) and the paragraph before it, paper text
lines 4466–4482 (PDF p. 84).

* `active_union_ledger`: the cost ledger. Inserting one disjoint `E_h`
  shortcut (ratio `< c₁`, base `D`-length `≥ b q S`) for each of the `n-k`
  active labels outside the target, and restoring the target at cost
  `≤ 2 A_rest k q S`, gives an `E[K]` connection of cost at most
  `C(L - Σ) + c₁ Σ + 2 A_rest k q S`; near-maximality gives
  `E[K] ≥ C L - δ S`. Hence `(C-c₁) b (n-k) q S ≤ 2 A_rest k q S + δ S`.
* `active_union_le`: with `δ/q ≤ 2ε`, `ε ≤ 1`, `k ≥ 1`, this gives
  `n ≤ H₁ k`, `H₁ = 1 + (2 A_rest + 2)/((C-c₁) b)`, deterministic.
* `shifted_output_count`: combined with the active-subset/remainder encoding
  `shifted_family_card_le`, `B_m ≤ 2^{⌈H₁k⌉} max(1,H₀)^k q^{-(m-r_m)}`.
-/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric

/-- The SV-18.21 cost ledger, in real numbers after all distances in it are
known to be finite. `Σ` is the total base `D`-length of the inserted
shortcut intervals; it is at least `(n-k) b q S`. -/
theorem active_union_ledger {C c₁ b Arest q S δ L Ssum Ecost : ℝ} {n k : ℕ}
    (hCc : c₁ < C) (hSsum : ((n : ℝ) - k) * (b * q * S) ≤ Ssum)
    (hupper : Ecost ≤ C * (L - Ssum) + c₁ * Ssum + 2 * Arest * k * q * S)
    (hlower : C * L - δ * S ≤ Ecost) :
    (C - c₁) * b * ((n : ℝ) - k) * q * S ≤ 2 * Arest * k * q * S + δ * S := by
  have h1 : (C - c₁) * (((n : ℝ) - k) * (b * q * S)) ≤ (C - c₁) * Ssum :=
    mul_le_mul_of_nonneg_left hSsum (sub_nonneg.mpr hCc.le)
  nlinarith

/-- SV-18.21: the whole active universe has size at most `H₁ k`. -/
theorem active_union_le {C c₁ b Arest q S δ ε : ℝ} {n k : ℕ}
    (hCc : c₁ < C) (hb : 0 < b) (hq : 0 < q) (hS : 0 < S)
    (hδ : δ / q ≤ 2 * ε) (hε : ε ≤ 1) (hk : 1 ≤ k)
    (hledger : (C - c₁) * b * ((n : ℝ) - k) * q * S ≤ 2 * Arest * k * q * S + δ * S) :
    (n : ℝ) ≤ (1 + (2 * Arest + 2) / ((C - c₁) * b)) * k := by
  have hCb : 0 < (C - c₁) * b := mul_pos (sub_pos.mpr hCc) hb
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiv : (C - c₁) * b * ((n : ℝ) - k) ≤ 2 * Arest * k + δ / q := by
    have hqS : 0 < q * S := mul_pos hq hS
    have h1 : ((C - c₁) * b * ((n : ℝ) - k)) * (q * S) ≤ (2 * Arest * k + δ / q) * (q * S) := by
      have : (2 * Arest * k + δ / q) * (q * S) = 2 * Arest * k * q * S + δ * S := by
        field_simp
      rw [this]
      nlinarith
    exact le_of_mul_le_mul_right h1 hqS
  have h2 : (C - c₁) * b * ((n : ℝ) - k) ≤ (2 * Arest + 2) * k := by nlinarith
  have h3 : (n : ℝ) - k ≤ (2 * Arest + 2) * k / ((C - c₁) * b) := by
    rw [le_div_iff₀ hCb]; linarith
  have h4 : (2 * Arest + 2) * k / ((C - c₁) * b) = (2 * Arest + 2) / ((C - c₁) * b) * k := by
    ring
  nlinarith

/-- SV-18.21, (13.31): the shifted output count at size `m`. -/
theorem shifted_output_count {α : Type*} [DecidableEq α]
    (active visited : Finset α) (family : Finset (Finset α)) (m r k : ℕ)
    {H₁ H₀ q : ℝ}
    (hvisited : ∀ Z ∈ family, Z ⊆ visited)
    (hsize : ∀ Z ∈ family, Z.card = m)
    (hactive : ∀ Z ∈ family, r ≤ (Z ∩ active).card)
    (hact : (active.card : ℝ) ≤ H₁ * k) (hvis : (visited.card : ℝ) ≤ H₀ / q)
    (hq : 0 < q) (hrm : r ≤ m) (hmk : m ≤ k) :
    (family.card : ℝ) ≤
      2 ^ (⌈H₁ * k⌉₊) * (max 1 H₀) ^ k * q ^ (-((m : ℝ) - r)) := by
  have hbase := shifted_family_card_le active visited family m r hvisited hsize hactive
  have hbaseR : (family.card : ℝ) ≤ 2 ^ active.card * (visited.card : ℝ) ^ (m - r) := by
    exact_mod_cast hbase
  have hpow2 : (2 : ℝ) ^ active.card ≤ 2 ^ (⌈H₁ * k⌉₊) := by
    apply pow_le_pow_right₀ (by norm_num)
    have : (active.card : ℝ) ≤ ⌈H₁ * k⌉₊ := hact.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hM : 1 ≤ max 1 H₀ := le_max_left _ _
  have hvis' : (visited.card : ℝ) ≤ max 1 H₀ * q⁻¹ := by
    calc (visited.card : ℝ) ≤ H₀ / q := hvis
      _ ≤ max 1 H₀ / q := div_le_div_of_nonneg_right (le_max_right _ _) hq.le
      _ = max 1 H₀ * q⁻¹ := div_eq_mul_inv _ _
  have hpowv : (visited.card : ℝ) ^ (m - r) ≤ (max 1 H₀) ^ k * q ^ (-((m : ℝ) - r)) := by
    calc (visited.card : ℝ) ^ (m - r) ≤ (max 1 H₀ * q⁻¹) ^ (m - r) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hvis' _
      _ = (max 1 H₀) ^ (m - r) * q ^ (-((m : ℝ) - r)) := by
          rw [mul_pow, ← Real.rpow_natCast (q⁻¹), Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
          congr 2
          rw [Nat.cast_sub hrm]
      _ ≤ (max 1 H₀) ^ k * q ^ (-((m : ℝ) - r)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq.le _)
          exact pow_le_pow_right₀ hM (by omega)
  calc (family.card : ℝ) ≤ 2 ^ active.card * (visited.card : ℝ) ^ (m - r) := hbaseR
    _ ≤ 2 ^ (⌈H₁ * k⌉₊) * ((max 1 H₀) ^ k * q ^ (-((m : ℝ) - r))) :=
        mul_le_mul hpow2 hpowv (by positivity) (by positivity)
    _ = 2 ^ (⌈H₁ * k⌉₊) * (max 1 H₀) ^ k * q ^ (-((m : ℝ) - r)) := by ring

end PositiveQMetric

#print axioms PositiveQMetric.active_union_ledger
#print axioms PositiveQMetric.active_union_le
#print axioms PositiveQMetric.shifted_output_count
