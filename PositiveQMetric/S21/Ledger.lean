import PositiveQMetric.S21.CountNumerics
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SV-21.12: the hybrid ledger and the surviving/active fractions

Theorem 13.46, paper p. 96–97, text lines 5088–5106 (display (13.28) in its
one-sided form). The restoration is chronological: labels of the output `Z`
are restored one at a time; each restoration raises the real ledger by at most
that label's cost, `A* s_i` for an active label (the hybrid consequence of
Lemma 13.37) and `ε₀ s_i` for an inactive one (SV-21.11), and the final hybrid
is an actual canonical connection between the endpoint sets, so its cost
bounds `E_h[K](K₁,K₂)` from above. The initial ledger is `C L_Z`.

* `s21_chronological_ledger`: the finite chronological sum.
* `s21_output_ledger`: `E[K](K₁,K₂) ≤ C L_Z + 2A* a_Z qS + 2ε₀ (m - a_Z) qS`
  using `s_i ≤ 2qS`.
* `s21_survival_from_ledger`: with (13.38) `CL - δS ≤ E[K](K₁,K₂)`, the
  insertion gain `L_Z ≤ L - g k q S` (SV-21.10) and `δ/q ≤ Cg/4`, the fixed
  fractions `κ = Cg/(4A*)` satisfy `m ≥ κk`, `a_Z ≥ κm` (via the checked
  algebra `s21_survival_fractions`).

The per-label restoration bounds are hypotheses here: the active one is the
hybrid restoration of Lemma 13.37 (S19 `hybrid_restoration_ledger`, an input
from another section); the inactive one is SV-21.11, which is not proved in
this packet (XR-F14).
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace PositiveQMetric

/-- A chronological restoration: `ledger j` is the real ledger after the
first `j` restorations, label `lab j` is restored at step `j`, each step costs
at most `cost (lab j)`. The final ledger dominates the actual cost. -/
theorem s21_chronological_ledger {ι : Type*} (m : ℕ) (lab : ℕ → ι) (cost : ι → ℝ)
    (ledger : ℕ → ℝ) (hstep : ∀ j < m, ledger (j + 1) ≤ ledger j + cost (lab j)) :
    ledger m ≤ ledger 0 + ∑ j ∈ range m, cost (lab j) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have h := hstep n (Nat.lt_succ_self n)
    have ih' := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    rw [sum_range_succ]
    linarith

/-- **SV-21.12, the ledger.** The labels of `Z` are restored in a chronological
order `lab : ℕ → ι` that enumerates `Z` bijectively on `range m`; active labels
`act ⊆ Z` cost at most `A* s_i`, inactive ones at most `ε₀ s_i`, and
`0 ≤ s_i ≤ 2qS`. The final canonical cost satisfies (13.28)'s upper bound. -/
theorem s21_output_ledger {ι : Type*} [DecidableEq ι] (Z act : Finset ι) (hact : act ⊆ Z)
    (lab : ℕ → ι) (hlab : ∀ j ∈ range Z.card, lab j ∈ Z)
    (hinj : Set.InjOn lab (range Z.card))
    (cost s : ι → ℝ) {A ε₀ q S C LZ Ecost : ℝ} (hA : 0 ≤ A) (hε₀ : 0 ≤ ε₀)
    (hs0 : ∀ i ∈ Z, 0 ≤ s i) (hs : ∀ i ∈ Z, s i ≤ 2 * q * S)
    (hcostA : ∀ i ∈ act, cost i ≤ A * s i) (hcostI : ∀ i ∈ Z \ act, cost i ≤ ε₀ * s i)
    (ledger : ℕ → ℝ) (h0 : ledger 0 = C * LZ)
    (hstep : ∀ j < Z.card, ledger (j + 1) ≤ ledger j + cost (lab j))
    (hfinal : Ecost ≤ ledger Z.card) :
    Ecost ≤ C * LZ + 2 * A * act.card * q * S + 2 * ε₀ * ((Z.card : ℝ) - act.card) * q * S := by
  have hchain := s21_chronological_ledger Z.card lab cost ledger hstep
  have himage : (range Z.card).image lab = Z := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact hlab j hj
    · rw [Finset.card_image_of_injOn hinj, card_range]
  have hsum : ∑ j ∈ range Z.card, cost (lab j) = ∑ i ∈ Z, cost i := by
    have h : ∑ i ∈ Z, cost i = ∑ i ∈ (range Z.card).image lab, cost i := by rw [himage]
    rw [h, Finset.sum_image hinj]
  have hsplit : ∑ i ∈ Z, cost i = ∑ i ∈ act, cost i + ∑ i ∈ Z \ act, cost i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hact]
  have hA' : ∑ i ∈ act, cost i ≤ act.card * (A * (2 * q * S)) := by
    calc ∑ i ∈ act, cost i ≤ ∑ _i ∈ act, A * (2 * q * S) :=
          Finset.sum_le_sum fun i hi =>
            (hcostA i hi).trans (mul_le_mul_of_nonneg_left (hs i (hact hi)) hA)
      _ = act.card * (A * (2 * q * S)) := by rw [sum_const, nsmul_eq_mul]
  have hI' : ∑ i ∈ Z \ act, cost i ≤ (Z \ act).card * (ε₀ * (2 * q * S)) := by
    calc ∑ i ∈ Z \ act, cost i ≤ ∑ _i ∈ Z \ act, ε₀ * (2 * q * S) :=
          Finset.sum_le_sum fun i hi =>
            (hcostI i hi).trans (mul_le_mul_of_nonneg_left
              (hs i (Finset.mem_sdiff.mp hi).1) hε₀)
      _ = (Z \ act).card * (ε₀ * (2 * q * S)) := by rw [sum_const, nsmul_eq_mul]
  have hcard : ((Z \ act).card : ℝ) = (Z.card : ℝ) - act.card := by
    rw [Finset.card_sdiff_of_subset hact, Nat.cast_sub (Finset.card_le_card hact)]
  rw [hcard] at hI'
  have : Ecost ≤ C * LZ + (act.card * (A * (2 * q * S)) +
      ((Z.card : ℝ) - act.card) * (ε₀ * (2 * q * S))) := by
    have := hfinal.trans hchain
    rw [h0, hsum, hsplit] at this
    linarith
  linarith

/-- **SV-21.12, the fractions.** Combine the ledger with (13.38)
(`C L - δS ≤ E[K](K₁,K₂)`), the insertion gain `L_Z ≤ L - g k q S`
(SV-21.10) and `δ/q ≤ Cg/4`: with `κ = Cg/(4A*)`, `m ≥ κk` and `a_Z ≥ κm`. -/
theorem s21_survival_from_ledger {C g A ε₀ δ q S L LZ Ecost : ℝ} {k m active : ℕ}
    (hC : 0 < C) (hg : 0 < g) (hA : C * g ≤ A) (hε₀ : ε₀ < C * g / 16)
    (hq : 0 < q) (hS : 0 < S) (hk : 1 ≤ k) (hm : m ≤ k) (ha : active ≤ m)
    (herror : δ / q ≤ C * g / 4)
    (hlower : C * L - δ * S ≤ Ecost) (hgain : LZ ≤ L - g * k * q * S)
    (hledger : Ecost ≤ C * LZ + 2 * A * active * q * S + 2 * ε₀ * ((m : ℝ) - active) * q * S) :
    let κ : ℝ := C * g / (4 * A)
    0 < κ ∧ κ ≤ 1 / 4 ∧ κ * k ≤ m ∧ κ * m ≤ active := by
  have hqS : 0 < q * S := mul_pos hq hS
  have hdiv : C * g * (k : ℝ) - δ / q ≤ 2 * A * active + 2 * ε₀ * ((m : ℝ) - active) := by
    have h1 : C * L - δ * S ≤ C * (L - g * k * q * S) + 2 * A * active * q * S +
        2 * ε₀ * ((m : ℝ) - active) * q * S :=
      hlower.trans (hledger.trans (by nlinarith [mul_le_mul_of_nonneg_left hgain hC.le]))
    have h2 : (C * g * (k : ℝ)) * (q * S) - δ * S ≤
        (2 * A * active + 2 * ε₀ * ((m : ℝ) - active)) * (q * S) := by nlinarith
    have h3 : δ * S = (δ / q) * (q * S) := by field_simp
    rw [h3, ← sub_mul] at h2
    exact le_of_mul_le_mul_right h2 hqS
  exact s21_survival_fractions hC hg hA hε₀ hk hm ha herror hdiv

end PositiveQMetric

#print axioms PositiveQMetric.s21_chronological_ledger
#print axioms PositiveQMetric.s21_output_ledger
#print axioms PositiveQMetric.s21_survival_from_ledger
