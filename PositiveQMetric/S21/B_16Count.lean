import PositiveQMetric.S21.B_16Active

/-!
# SV-21.16: the shifted output count from the proved surgery

Theorem 13.46, paper p. 97, text lines 5116–5124 (SV-21.16 of the blueprint, last paragraph):
"Every size-`m` shifted output contains at least `r_m` active labels in this `O(k)` universe and
all its remaining labels lie in `V(h)` of size `O(q^{-1})`. […] This gives
`B_m ≤ choose(A_act k, r_m) choose(A_V/q, m−r_m) ≤ C_k q^{-(m−r_m)}`."

`s21B_shifted_output_count_of_surgery` combines the active-universe bound
`s21B_active_universe_card_le_of_surgery` (whose surgery ledger is proved in
`B_16Ledger.lean`) with the forward prover's finite count `s21_shifted_output_count_le`.
The constant `2^{⌊A_act k⌋} A_V^{m-r}` is independent of `ε`, the menu pair and the bin.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open S19

variable {X : Type*} [TopologicalSpace X] {D : ExtMetric X}

/-- **SV-21.16, both displays.** Under the hypotheses of
`s21B_active_universe_card_le_of_surgery` for the active universe `act` and a target shifted
output `Z₀`, every family of size-`m` shifted outputs contained in the visited universe
`V(h)` (`|V(h)| ≤ A_V/q`, SV-21.14), each with at least `r` labels in `act`, has at most
`2^{⌊A_act k⌋} A_V^{m-r} q^{-(m-r)}` members, `A_act = 1 + 5(2A∗+1)/((C - c₁) b₀)`. -/
theorem s21B_shifted_output_count_of_surgery (O : OriginalPath D) (E : ExtMetric X)
    (K K₁ K₂ : Set X) {C c₁ c qR Hr b₀ q S δ AV : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hS : 0 < S) (herror : δ / q ≤ 1)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} [DecidableEq ι] (act Z₀ : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hZ₀ : Z₀.card ≤ k)
    (a b : ι → ℝ) (Hc : ι → Set ℝ) (γ : ι → ℝ → X) (R supp : ι → Set X) (s : ι → ℝ)
    (hinside : ∀ i ∈ act \ Z₀, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ O.duration)
    (hHm : ∀ i ∈ act \ Z₀, MeasurableSet (Hc i))
    (hHJ : ∀ i ∈ act \ Z₀, Hc i ⊆ Icc (a i) (b i))
    (hdisjH : (↑(act \ Z₀) : Set ι).PairwiseDisjoint Hc)
    (hcharge : ∀ i ∈ act \ Z₀, ENNReal.ofReal (b₀ * q * S) ≤ volume (Hc i))
    (hcurve : ∀ i ∈ act \ Z₀, E.IsCurve (γ i) (a i) (b i) ∧
      ContinuousOn (γ i) (Icc (a i) (b i)))
    (hmatch : ∀ i ∈ act \ Z₀, γ i (a i) = O.curve (a i) ∧ γ i (b i) = O.curve (b i))
    (hshort : ∀ i ∈ act \ Z₀, MapsTo (γ i) (Icc (a i) (b i)) (R i))
    (hcost : ∀ i ∈ act \ Z₀, E.len (γ i) (a i) (b i) ≤ ENNReal.ofReal (c₁ * (b i - a i)))
    (hRdisj : (↑(act ∪ Z₀) : Set ι).PairwiseDisjoint R)
    (hRK : ∀ i ∈ act ∪ Z₀, R i ⊆ K)
    (hs : ∀ j ∈ Z₀, 0 < s j) (hs2 : ∀ j ∈ Z₀, s j ≤ 2 * q * S)
    (hsupp : ∀ j ∈ Z₀, supp j ⊆ R j)
    (hinput : ∀ j ∈ Z₀, S21BRestorationAvail O E c qR Hr (s j) (R j) (supp j))
    (w : X → ℝ) (hw : ∀ x, (∀ j ∈ Z₀, x ∉ supp j) → w x = 1)
    (hlower : ENNReal.ofReal (C * O.duration - δ * S) ≤
      ⨅ x ∈ K₁, ⨅ y ∈ K₂, E.weightedDistOn w K (x, y))
    (visited : Finset ι) (hV : (visited.card : ℝ) ≤ AV / q)
    (family : Finset (Finset ι)) (m r : ℕ) (hrm : r ≤ m)
    (hvisited : ∀ Z ∈ family, Z ⊆ visited) (hsize : ∀ Z ∈ family, Z.card = m)
    (hactive : ∀ Z ∈ family, r ≤ (Z ∩ act).card) :
    (family.card : ℝ) ≤
      ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        AV ^ (m - r)) * q ^ (-((m : ℝ) - r)) := by
  have hact := s21B_active_universe_card_le_of_surgery O E K K₁ K₂ hc₁ hc₁C hc hcC hqR hHr hb₀
    hq hS herror hCE hOK hO₁ hO₂ act Z₀ k hk hZ₀ a b Hc γ R supp s hinside hHm hHJ hdisjH
    hcharge hcurve hmatch hshort hcost hRdisj hRK hs hs2 hsupp hinput w hw hlower
  have hactN : act.card ≤
      ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ :=
    Nat.le_floor hact
  exact s21_shifted_output_count_le act visited family m r _ hq hrm hvisited hsize hactive
    hactN hV

/-- If there are no shifted outputs the count is zero, with no target chosen. -/
theorem s21B_shifted_output_count_empty {ι : Type*} (family : Finset (Finset ι))
    (hfam : family = ∅) {B : ℝ} (hB : 0 ≤ B) : (family.card : ℝ) ≤ B := by
  rw [hfam, Finset.card_empty, Nat.cast_zero]
  exact hB

end PositiveQMetric

#print axioms PositiveQMetric.s21B_shifted_output_count_of_surgery
#print axioms PositiveQMetric.s21B_shifted_output_count_empty
