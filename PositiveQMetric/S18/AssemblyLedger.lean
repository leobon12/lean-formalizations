import PositiveQMetric.S18.ShortcutLedger
import PositiveQMetric.S18.ActiveUnion
import PositiveQMetric.S18.VisitedUniverse
import PositiveQMetric.S18.MicroscopicCover

/-!
# SV-18.20–.21 on the common path: the ledgers of the shifted outputs

Lemma 13.30's shifted count (paper text lines 4476–4505; blueprint SV-18.20,
SV-18.21), for one realization. At the shifted field `h + F_{Z₀}` the selected
weighted geodesic of `D_{(h+F_{Z₀}) - F_{Z₀}} = D_h` is the **common** unit-speed
`D_h[K]`-geodesic `P` (`discounted_shift_eq`, `shifted_selector_eq`), so all
outputs of the shifted family are read along one path.

* `shifted_ledger_on_common_path`: along `P`, the labels of the active union
  outside `Z₀` carry Proposition 13.19's **active shortcuts** (E-cost
  `≤ c₁·length`, length `≥ b q S`) and the labels of `Z₀` its **hybrid
  restorations** (E-cost `≤ C·length + 2 A_rest q S`), on disjoint intervals; off
  them the target weight is `≤ 1` and `E ≤ C D`. `shortcut_chain_on_metrics`
  (SV-18.21) bounds the target cost, and near-maximality at the shifted field
  gives PR-SV-18-B2's ledger
  `(C - c₁) b |U \ Z₀| q S ≤ 2 A_rest k q S + δ S`.
* `visited_card_on_common_path`: the labels visited by `P` on disjoint windows of
  length `≥ charge·q S` number at most `(M/charge)/q` when `L ≤ M S`
  (`visited_universe_card_le`, SV-18.20).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-18.21 ledger on the common path** (one shifted output `Z₀`). -/
theorem shifted_ledger_on_common_path {X α : Type*} [DecidableEq α] (D E : ExtMetric X)
    (K : Set X) (w : X → ℝ) (P : ℝ → X) {L C c₁ bl Arest q S δ : ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hC : 0 < C) (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hArest : 0 ≤ Arest)
    (hq : 0 < q) (hS : 0 < S)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (Ushort Z₀ : Finset α) (hUZ : Disjoint Ushort Z₀) (hZ₀k : Z₀.card ≤ k)
    (a b : α → ℝ) (hab : ∀ i ∈ Ushort ∪ Z₀, a i ≤ b i)
    (hsub : ∀ i ∈ Ushort ∪ Z₀, 0 ≤ a i ∧ b i ≤ L)
    (hdisj : ∀ i ∈ Ushort ∪ Z₀, ∀ j ∈ Ushort ∪ Z₀, i ≠ j →
      Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hweight : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L →
      (∀ i ∈ Ushort ∪ Z₀, Disjoint (Ioo x y) (Ioo (a i) (b i))) → ∀ τ ∈ Icc x y, w (P τ) ≤ 1)
    (hshortlen : ∀ i ∈ Ushort, bl * q * S ≤ b i - a i)
    (hshort : ∀ i ∈ Ushort,
      E.weightedDistOn w K (P (a i), P (b i)) ≤ ENNReal.ofReal (c₁ * (b i - a i)))
    (hrestc : ∀ i ∈ Z₀, E.weightedDistOn w K (P (a i), P (b i)) ≤
      ENNReal.ofReal (C * (b i - a i) + 2 * Arest * q * S))
    (hlower : ENNReal.ofReal (C * L - δ * S) ≤ E.weightedDistOn w K (P 0, P L)) :
    (C - c₁) * bl * (Ushort.card : ℝ) * q * S ≤ 2 * Arest * k * q * S + δ * S := by
  classical
  set T := Ushort ∪ Z₀ with hT
  let cost : α → ℝ := fun i =>
    if i ∈ Z₀ then C * (b i - a i) + 2 * Arest * q * S else c₁ * (b i - a i)
  have hlen0 : ∀ i ∈ T, 0 ≤ b i - a i := fun i hi => sub_nonneg.mpr (hab i hi)
  have hcost0 : ∀ i ∈ T, 0 ≤ cost i := by
    intro i hi
    simp only [cost]
    split_ifs
    · have := hlen0 i hi; positivity
    · exact mul_nonneg hc₁ (hlen0 i hi)
  have hcost : ∀ i ∈ T, E.weightedDistOn w K (P (a i), P (b i)) ≤ ENNReal.ofReal (cost i) := by
    intro i hi
    simp only [cost]
    split_ifs with hiZ
    · exact hrestc i hiZ
    · rcases Finset.mem_union.mp hi with hU | hZ
      · exact hshort i hU
      · exact absurd hZ hiZ
  have hchain := shortcut_chain_on_metrics D E K w P hL hC hcomp hP hPK hunit T a b cost hab
    hsub hdisj hweight hcost0 hcost
  -- sums over the disjoint union
  have hsumlen : ∑ i ∈ T, (b i - a i) = ∑ i ∈ Ushort, (b i - a i) + ∑ i ∈ Z₀, (b i - a i) :=
    Finset.sum_union hUZ
  have hsumcost : ∑ i ∈ T, cost i =
      c₁ * ∑ i ∈ Ushort, (b i - a i) + (C * ∑ i ∈ Z₀, (b i - a i) + Z₀.card * (2 * Arest * q * S)) := by
    rw [Finset.sum_union hUZ]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [cost, Finset.disjoint_left.mp hUZ hi, ite_false]
    · rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [cost, hi, ite_true]
  have hTL : ∑ i ∈ T, (b i - a i) ≤ L := by
    have := sum_length_disjoint_Icc_le T a b hab hsub hdisj hL
    linarith
  set sU := ∑ i ∈ Ushort, (b i - a i) with hsU
  set sZ := ∑ i ∈ Z₀, (b i - a i) with hsZ
  have hsU0 : 0 ≤ sU := Finset.sum_nonneg fun i hi => hlen0 i (Finset.mem_union_left _ hi)
  have hsZ0 : 0 ≤ sZ := Finset.sum_nonneg fun i hi => hlen0 i (Finset.mem_union_right _ hi)
  set Ub := C * (L - ∑ i ∈ T, (b i - a i)) + ∑ i ∈ T, cost i with hUbdef
  have hUb : Ub = C * L - (C - c₁) * sU + Z₀.card * (2 * Arest * q * S) := by
    rw [hUbdef, hsumlen, hsumcost]; ring
  have hUb0 : 0 ≤ Ub := by
    have h1 : 0 ≤ C * (L - ∑ i ∈ T, (b i - a i)) := mul_nonneg hC.le (by linarith)
    have h2 : 0 ≤ ∑ i ∈ T, cost i := Finset.sum_nonneg hcost0
    rw [hUbdef]; exact add_nonneg h1 h2
  have hreal : C * L - δ * S ≤ Ub := by
    have := (hlower.trans hchain)
    rcases (ENNReal.ofReal_le_ofReal_iff' (p := C * L - δ * S) (q := Ub)).mp this with h | h
    · exact h
    · linarith
  -- savings of the shortcuts
  have hsUlow : (Ushort.card : ℝ) * (bl * q * S) ≤ sU := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hshortlen
  have hZk : (Z₀.card : ℝ) ≤ k := by exact_mod_cast hZ₀k
  have hCc' : 0 ≤ C - c₁ := sub_nonneg.mpr hCc.le
  have hkey : (C - c₁) * sU ≤ Z₀.card * (2 * Arest * q * S) + δ * S := by
    rw [hUb] at hreal; linarith
  have hAqS : 0 ≤ 2 * Arest * q * S := by positivity
  calc (C - c₁) * bl * (Ushort.card : ℝ) * q * S
      = (C - c₁) * ((Ushort.card : ℝ) * (bl * q * S)) := by ring
    _ ≤ (C - c₁) * sU := mul_le_mul_of_nonneg_left hsUlow hCc'
    _ ≤ Z₀.card * (2 * Arest * q * S) + δ * S := hkey
    _ ≤ k * (2 * Arest * q * S) + δ * S := by gcongr
    _ = 2 * Arest * k * q * S + δ * S := by ring

/-- **SV-18.20**: the labels visited by the common path on disjoint windows of
length `≥ charge·q S` number at most `(M/charge)/q` when `L ≤ M S`. -/
theorem visited_card_on_common_path {α : Type*} (visited : Finset α) (a b : α → ℝ)
    {L M S q charge : ℝ} (hq : 0 < q) (hS : 0 < S) (hcharge : 0 < charge)
    (hsub : ∀ i ∈ visited, 0 ≤ a i ∧ b i ≤ L)
    (hlen : ∀ i ∈ visited, charge * q * S ≤ b i - a i)
    (hdisj : (visited : Set α).PairwiseDisjoint fun i => Ioo (a i) (b i))
    (hL : 0 ≤ L) (hcap : L ≤ M * S) :
    (visited.card : ℝ) ≤ (M / charge) / q :=
  visited_universe_card_le visited a b hq hS hcharge hsub hlen hdisj hL hcap

end PositiveQMetric

#print axioms PositiveQMetric.shifted_ledger_on_common_path
#print axioms PositiveQMetric.visited_card_on_common_path
