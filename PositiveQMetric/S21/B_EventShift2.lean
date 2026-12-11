import PositiveQMetric.S21.B_EventShift
import PositiveQMetric.S21.B_EventShell

/-!
# R5 (QAUDIT-9 §G2.4; ruling Q39): the shifted count over the charged visited labels

Task R5-F3Bundle. PR-SV-21-B's shifted count `s21B_shifted_count_of_preds`
(`S21/B_EventShift.lean:213`) bounds the size-`m` members of the family of shifted outputs by
`2^{⌊A_act k⌋} A_V^{m-r} q^{-(m-r)}` from the visited count `hV`: the number of labels of the
universe `U` whose supports the common path `O` visits is at most `A_V/q`. QAUDIT-9 §G0 row 19
found this count OVER-DEMANDING (cold sites of the deterministic universe are visited cheaply), and
§G2.4 restricts it to the **charged** visited labels: visited, and paying the confined own-region
crossing charge `S21BOwnCharge` in the path's metric. The outputs' charge clause (R5's clause of
`S21BOutputPred'`) puts every output label in the charged visited set, so the counting argument is
unchanged.

* `s21B_shifted_count_of_preds'`: verbatim copy of `s21B_shifted_count_of_preds` for
  `X = Space d` with the `Vh` filter changed (visited **and** charged), the hypothesis `hV` on the
  new filter, and one new hypothesis `hcharge` (the charge clause of the outputs); the only changed
  proof line is the inclusion `Z ⊆ Vh`.
* `s21B_shifted_count_of_preds'_of_shell`: the same from the retyped predicates `S21BOutputPred'`
  (each output's own pred gives both the old pred, by `s21B_outputPred_of_shell`, and the charge).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open S19

variable {d : ℕ}

open Classical in
/-- **SV-21.16 with R5's charged visited count** (copy of `s21B_shifted_count_of_preds`, `X = Space d`;
changed: the filter `Vh` keeps the visited labels that pay their own-region charge
`S21BOwnCharge Dh (zc i) (rad i) ρ₁ ρ₂ (aD q S) (R i)`, the hypothesis `hV` bounds that filter, and
`hcharge` supplies the outputs' charge clause). -/
theorem s21B_shifted_count_of_preds' (Dh Eh : ExtMetric (Space d)) (hvalE : Continuous Eh.val)
    {C : ℝ} (hCE : ∀ x y, Eh (x, y) ≤ ENNReal.ofReal C * Dh (x, y))
    {ι : Type*} [DecidableEq ι] {ξ : ℝ} (f : ι → Space d → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (R : ι → Set (Space d)) (hsuppR : ∀ i, s21BSupp f i ⊆ R i) (U : Finset ι)
    (hRdisj : (↑U : Set ι).PairwiseDisjoint R)
    (hwZ : ∀ Z, Continuous (s21BShiftWeight ξ f Z ∘ Eh.val))
    (hdisc : ∀ i, Continuous (S20.discount ξ (f i) ∘ Eh.val))
    (EZ DZ : Finset ι → ExtMetric (Space d))
    (hEZ : ∀ Z, EZ Z = Eh.weighted (s21BShiftWeight ξ f Z) (hwZ Z) (fun _ => Real.exp_pos _))
    (K K₁ K₂ : Set (Space d)) (hRK : ∀ i ∈ U, R i ⊆ K)
    (O : OriginalPath Dh) (hdur : O.duration = (s21SetDist Dh K K₁ K₂).toReal)
    (hTpos : 0 < O.duration)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) (hO₁ : O.curve 0 ∈ K₁)
    (hO₂ : O.curve O.duration ∈ K₂)
    {c₁ c qR Hr b₀ q S δ g κ AV : ℝ} (s : ι → ℝ)
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hS : 0 < S) (herror : δ / q ≤ 1) (hg : 0 ≤ g)
    (hs : ∀ j ∈ U, 0 < s j) (hs2 : ∀ j ∈ U, s j ≤ 2 * q * S)
    (F : Finset (Finset ι)) (hFU : ∀ Z ∈ F, Z ⊆ U) (k : ℕ) (hk : 1 ≤ k)
    (hFk : ∀ Z ∈ F, Z.card ≤ k) (hFne : F.Nonempty)
    (hpred : ∀ Z ∈ F, S21BOutputPred Dh (EZ Z) (DZ Z) K K₁ K₂ ξ C c₁ (b₀ * q * S) g q S δ κ c
      qR Hr f R s Z)
    (zc : ι → Space d) (rad : ι → ℝ) {ρ₁ ρ₂ aD : ℝ}
    (hcharge : ∀ Z ∈ F, ∀ j ∈ Z, S21BOwnCharge Dh (zc j) (rad j) ρ₁ ρ₂ (aD * q * S) (R j))
    (hV : ((U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
        S21BOwnCharge Dh (zc i) (rad i) ρ₁ ρ₂ (aD * q * S) (R i)).card : ℝ) ≤ AV / q)
    (m : ℕ) (hκm : ⌈κ * m⌉₊ ≤ m) :
    (((F.filter fun Z => Z.card = m).card : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        AV ^ (m - ⌈κ * m⌉₊)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
  obtain ⟨Z₀, hZ₀F⟩ := hFne
  set act := F.biUnion fun Z => s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration
    with hact
  have hactcard := s21B_active_universe_card_le_of_preds Dh Eh hvalE hCE f hf R hsuppR U hRdisj
    hwZ hdisc EZ DZ hEZ K K₁ K₂ hRK O hdur hTpos hOK hO₁ hO₂ s hc₁ hc₁C hc hcC hqR hHr hb₀ hq
    hS herror hg hs hs2 F hFU k hk Z₀ hZ₀F (hFk Z₀ hZ₀F) hpred
  have hactN : act.card ≤
      ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ := Nat.le_floor hactcard
  set Vh := U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
    S21BOwnCharge Dh (zc i) (rad i) ρ₁ ρ₂ (aD * q * S) (R i)
  apply s21_shifted_output_count_le act Vh (F.filter fun Z => Z.card = m) m ⌈κ * m⌉₊ _ hq hκm
    _ (fun Z hZ => (Finset.mem_filter.mp hZ).2) _ hactN hV
  · intro Z hZ i hi
    obtain ⟨hZF, -⟩ := Finset.mem_filter.mp hZ
    obtain ⟨-, -, hpath⟩ := hpred Z hZF
    obtain ⟨hvis, -, -⟩ := hpath O hdur hOK hO₁ hO₂
    exact Finset.mem_filter.mpr ⟨hFU Z hZF hi, hvis i hi, hcharge Z hZF i hi⟩
  · intro Z hZ
    obtain ⟨hZF, hZm⟩ := Finset.mem_filter.mp hZ
    obtain ⟨-, -, hpath⟩ := hpred Z hZF
    obtain ⟨-, hκ, -⟩ := hpath O hdur hOK hO₁ hO₂
    have hsub : s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration ⊆ Z ∩ act :=
      Finset.subset_inter (s21BActiveSet_subset _ _ _ _ _ _ _ _ _)
        (Finset.subset_biUnion_of_mem
          (fun Z => s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration) hZF)
    have hcard := Finset.card_le_card hsub
    rw [hZm] at hκ
    exact Nat.ceil_le.mpr (hκ.trans (by exact_mod_cast hcard))

open Classical in
/-- **The charged shifted count from the retyped predicates.** Each output's
`S21BOutputPred'` gives the old predicate (`s21B_outputPred_of_shell`, with its side conditions at
every output) and its charge clause; then `s21B_shifted_count_of_preds'`. -/
theorem s21B_shifted_count_of_preds'_of_shell (Dh Eh : ExtMetric (Space d))
    (hvalE : Continuous Eh.val)
    {C : ℝ} (hCE : ∀ x y, Eh (x, y) ≤ ENNReal.ofReal C * Dh (x, y))
    {ι : Type*} [DecidableEq ι] {ξ : ℝ} (f : ι → Space d → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (R : ι → Set (Space d)) (hsuppR : ∀ i, s21BSupp f i ⊆ R i) (U : Finset ι)
    (hRdisj : (↑U : Set ι).PairwiseDisjoint R)
    (hwZ : ∀ Z, Continuous (s21BShiftWeight ξ f Z ∘ Eh.val))
    (hdisc : ∀ i, Continuous (S20.discount ξ (f i) ∘ Eh.val))
    (EZ DZ : Finset ι → ExtMetric (Space d))
    (hEZ : ∀ Z, EZ Z = Eh.weighted (s21BShiftWeight ξ f Z) (hwZ Z) (fun _ => Real.exp_pos _))
    (K K₁ K₂ : Set (Space d)) (hRK : ∀ i ∈ U, R i ⊆ K)
    (O : OriginalPath Dh) (hdur : O.duration = (s21SetDist Dh K K₁ K₂).toReal)
    (hTpos : 0 < O.duration)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) (hO₁ : O.curve 0 ∈ K₁)
    (hO₂ : O.curve O.duration ∈ K₂)
    {c₁ c εA qR Hr b₀ q S δ g κ AV : ℝ} (s : ι → ℝ)
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR1 : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hS : 0 < S) (herror : δ / q ≤ 1) (hg : 0 ≤ g)
    (hs : ∀ j ∈ U, 0 < s j) (hs2 : ∀ j ∈ U, s j ≤ 2 * q * S)
    (F : Finset (Finset ι)) (hFU : ∀ Z ∈ F, Z ⊆ U) (k : ℕ) (hk : 1 ≤ k)
    (hFk : ∀ Z ∈ F, Z.card ≤ k) (hFne : F.Nonempty)
    (zc : ι → Space d) (Rsh : ι → ℕ → ℝ) (rad Rinf : ι → ℝ) {ρ₁ ρ₂ aD : ℝ}
    (hpred' : ∀ Z ∈ F, S21BOutputPred' Dh (EZ Z) (DZ Z) K K₁ K₂ ξ C c₁ (b₀ * q * S) g q S δ κ c
      εA qR Hr f R s zc Rsh rad ρ₁ ρ₂ aD Z)
    (hElsc : ∀ Z ∈ F, LowerSemicontinuous (fun p : Space d × Space d => EZ Z p))
    (hεA : 0 < εA) (hqR : qR = εA / (c + εA))
    (hRsh : ∀ j ∈ U, StrictMono (Rsh j)) (hRinf : ∀ j ∈ U, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ U, ∀ x, Rsh j 0 ≤ linfDist (zc j) x → linfDist (zc j) x < Rinf j → x ∈ R j)
    (hsupp : ∀ j ∈ U, ∀ x ∈ s21BSupp f j, linfDist (zc j) x < Rsh j 0)
    (hend : ∀ j ∈ U, ∀ x ∈ K₁ ∪ K₂, Rinf j < linfDist (zc j) x)
    (hV : ((U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
        S21BOwnCharge Dh (zc i) (rad i) ρ₁ ρ₂ (aD * q * S) (R i)).card : ℝ) ≤ AV / q)
    (m : ℕ) (hκm : ⌈κ * m⌉₊ ≤ m) :
    (((F.filter fun Z => Z.card = m).card : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        AV ^ (m - ⌈κ * m⌉₊)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) :=
  s21B_shifted_count_of_preds' Dh Eh hvalE hCE f hf R hsuppR U hRdisj hwZ hdisc EZ DZ hEZ K K₁ K₂
    hRK O hdur hTpos hOK hO₁ hO₂ s hc₁ hc₁C hc hcC hqR1 hHr hb₀ hq hS herror hg hs hs2 F hFU k hk
    hFk hFne
    (fun Z hZ => s21B_outputPred_of_shell (Rinf := Rinf) (hElsc Z hZ)
      (fun j hj => hs j (hFU Z hZ hj)) hεA hc hqR hHr (fun j hj => hRsh j (hFU Z hZ hj))
      (fun j hj => hRinf j (hFU Z hZ hj)) (fun j hj => hwork j (hFU Z hZ hj))
      (fun j hj => hsupp j (hFU Z hZ hj)) (fun j hj => hend j (hFU Z hZ hj)) (hpred' Z hZ))
    zc rad (fun Z hZ => (hpred' Z hZ).2.2.2.1) hV m hκm

end PositiveQMetric

#print axioms PositiveQMetric.s21B_shifted_count_of_preds'
#print axioms PositiveQMetric.s21B_shifted_count_of_preds'_of_shell
