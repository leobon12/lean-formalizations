import PositiveQMetric.S21.B_16Ledger
import PositiveQMetric.S21.Counting
import PositiveQMetric.S18.VisitedUniverse

/-!
# SV-21.16: the active-universe bound from the actual surgery

Theorem 13.46, paper p. 97, text lines 5110–5124 (SV-21.16 of the blueprint).

* `s21B_shifted_shortcut_len_le` (first paragraph of SV-21.16, the blueprint's
  `shifted_active_shortcut_to_base`): a shortcut whose length in the shifted canonical metric
  `E_{h+f_Z}` (Definition 1.1(iii): the Weyl-weighted metric with weight `exp(ξ f_Z) ≥ 1`) is
  below `c₁` times the common-path interval is an `E_h` shortcut with the same bound
  (canonical Weyl monotonicity; no equality inside the label's own support is used).
* `s21B_target_lower_of_shift`: the target-field endpoint lower bound (13.38) at `H₀ = h + f_{Z₀}`
  and `L_{H₀} ≥ L_h` (SV-21.14) give `C L_h - δS ≤ E_{H₀}[K](K₁,K₂)`.
* `s21B_active_universe_card_le_of_surgery`: the forward prover's finite bound
  `s21_active_universe_card_le` with its surgery hypothesis `hledger` **discharged** by the actual
  shortcut insertion and Lemma-13.37 restoration of `s21B_active_surgery_cost`, for every
  disjoint-interior subfamily. The remaining hypotheses are the literal geometric data of the
  common path (charges, shortcuts, disjoint working regions), the SV-19.19 restoration conclusion
  (other section), and the target lower bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

variable {X : Type*}

/-- **Shifted active shortcut to base** (SV-21.16). A Weyl weight `w ≥ 1` along the curve can
only increase canonical length: `E.len γ ≤ E.weightedLen w γ`. -/
theorem s21B_len_le_weightedLen (E : ExtMetric X) (w : X → ℝ) (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hw : ∀ t ∈ Icc a b, 1 ≤ w (γ t)) :
    E.len γ a b ≤ E.weightedLen w γ a b := by
  have h1 : E.weightedLen (fun _ => (1 : ℝ)) γ a b = E.len γ a b :=
    HigherDimLQGMetric.sec8_weightedLength_one (E.pt ∘ γ) hab
  rw [← h1]
  exact HigherDimLQGMetric.weightedLength_mono_weight (fun t ht => hw t ht)

/-- The same in the shifted metric itself: if `E_{h+f}` is the Weyl-weighted metric with weight
`w ≥ 1` (Definition 1.1(iii) with `f ≥ 0`), an `E_h`-curve whose shifted length is at most `ℓ`
has base length at most `ℓ`. -/
theorem s21B_shifted_shortcut_len_le (E : ExtMetric X) (w : X → ℝ)
    (hw : Continuous (w ∘ E.val)) (hpos : ∀ x, 0 < w x) (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn (E.pt ∘ γ) (Icc a b))
    (hw1 : ∀ t ∈ Icc a b, 1 ≤ w (γ t)) {ℓ : ℝ≥0∞}
    (hshift : (E.weighted w hw hpos).len γ a b ≤ ℓ) :
    E.len γ a b ≤ ℓ := by
  rw [E.len_weighted w hw hpos hγ] at hshift
  exact (s21B_len_le_weightedLen E w γ hab hw1).trans hshift

/-- Target lower bound: (13.38) at the target field `H₀` with `L_{H₀} ≥ L_h` (SV-21.14). -/
theorem s21B_target_lower_of_shift {C LH0 Lh δS : ℝ} {Etgt : ℝ≥0∞} (hC : 0 ≤ C)
    (h1338 : ENNReal.ofReal (C * LH0 - δS) ≤ Etgt) (hL : Lh ≤ LH0) :
    ENNReal.ofReal (C * Lh - δS) ≤ Etgt :=
  (ENNReal.ofReal_le_ofReal (by nlinarith)).trans h1338

variable [TopologicalSpace X] {D : ExtMetric X}

/-- **SV-21.16, active-universe bound, with the surgery proved.** `O` is the common selected
`D_h` path (unit `D_h`-speed, duration `T = L_h`) in `K` from `K₁` to `K₂`, with `E_h ≤ C D_h`.
Every label `i ∈ act \ Z₀` has an active parameter interval `[a i, b i]` containing its
own-region time charge `H i` (`volume (H i) ≥ b₀ q S`, charges pairwise disjoint) and a
canonical `E_h` shortcut `γ i` on that interval, with original endpoints, image in its working
region `R i ⊆ K`, of cost `≤ c₁ (b i - a i)` (by `s21B_shifted_shortcut_len_le` from the
shifted active contract). The target labels `j ∈ Z₀` have supports `supp j ⊆ R j`, units
`0 < s j ≤ 2 q S`, and the SV-19.19 restoration conclusion (`S21BRestorationAvail`: for every
hybrid of `O` fresh at `R j` with the original endpoints that still visits the support; Lemma
13.37's input, from another section). Working regions of distinct labels are
disjoint. `Etgt` is the target-field canonical constrained endpoint-set cost (weight `w = 1`
off the target supports) with the lower bound `C L_h - δS ≤ Etgt` ((13.38) at `H₀` plus
`L_{H₀} ≥ L_h`). Then `|act| ≤ (1 + 5(2A∗+1)/((C - c₁) b₀)) k`, `A∗ = 1 + (1 - q_R) H`. -/
theorem s21B_active_universe_card_le_of_surgery (O : OriginalPath D) (E : ExtMetric X)
    (K K₁ K₂ : Set X) {C c₁ c qR Hr b₀ q S δ : ℝ}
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
      ⨅ x ∈ K₁, ⨅ y ∈ K₂, E.weightedDistOn w K (x, y)) :
    (act.card : ℝ) ≤ (1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k := by
  classical
  set A : ℝ := 1 + (1 - qR) * Hr with hA_def
  have hA : 0 ≤ A := by
    have : 0 ≤ (1 - qR) * Hr := mul_nonneg (by linarith) hHr
    linarith
  set Etgt : ℝ≥0∞ := ⨅ x ∈ K₁, ⨅ y ∈ K₂, E.weightedDistOn w K (x, y) with hEtgt
  have hC : 0 ≤ C := hc₁.trans hc₁C.le
  have hT : 0 ≤ O.duration := O.duration_nonneg
  -- positive length of every active interval, from its positive charge
  have hlt : ∀ i ∈ act \ Z₀, a i < b i := by
    intro i hi
    by_contra hle
    push Not at hle
    have hvol : volume (Hc i) = 0 := by
      apply measure_mono_null (hHJ i hi)
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    have := hcharge i hi
    rw [hvol, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    have : 0 < b₀ * q * S := by positivity
    linarith
  have hledger : ∀ G ⊆ act \ Z₀,
      (∀ i ∈ G, ∀ j ∈ G, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        Etgt.toReal ≤ C * O.duration - (C - c₁) * ∑ i ∈ G, (b i - a i) +
          2 * A * k * q * S := by
    intro G hG hGdisj
    have hmemG : ∀ i ∈ G.toList, i ∈ act \ Z₀ := fun i hi => hG (Finset.mem_toList.mp hi)
    have hmemZ : ∀ j ∈ Z₀.toList, j ∈ Z₀ := fun j hj => Finset.mem_toList.mp hj
    have hRdisj' : ∀ i ∈ act ∪ Z₀, ∀ j ∈ act ∪ Z₀, i ≠ j → Disjoint (R i) (R j) :=
      fun i hi j hj hij => hRdisj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
    have hactU : ∀ i ∈ act \ Z₀, i ∈ act ∪ Z₀ :=
      fun i hi => Finset.mem_union_left _ (Finset.mem_sdiff.mp hi).1
    have hZU : ∀ j ∈ Z₀, j ∈ act ∪ Z₀ := fun j hj => Finset.mem_union_right _ hj
    have hcostE := s21B_active_surgery_cost O E K K₁ K₂ hC hc₁ hc hcC hqR hHr hCE hOK hO₁ hO₂
      a b γ R G.toList
      (fun i hi => ⟨(hinside i (hmemG i hi)).1, hlt i (hmemG i hi), (hinside i (hmemG i hi)).2.2⟩)
      (fun i hi => hcurve i (hmemG i hi)) (fun i hi => hmatch i (hmemG i hi))
      (fun i hi => hshort i (hmemG i hi)) (fun i hi => hcost i (hmemG i hi))
      ((Finset.nodup_toList G).pairwise_of_forall_ne fun i hi j hj hij =>
        hGdisj i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij)
      ((Finset.nodup_toList G).pairwise_of_forall_ne fun i hi j hj hij =>
        hRdisj' i (hactU i (hmemG i hi)) j (hactU j (hmemG j hj)) hij)
      (fun i hi => hRK i (hactU i (hmemG i hi)))
      R supp s Z₀.toList (fun j hj => hs j (hmemZ j hj)) (fun j hj => hsupp j (hmemZ j hj))
      ((Finset.nodup_toList Z₀).pairwise_of_forall_ne fun i hi j hj hij =>
        hRdisj' i (hZU i (hmemZ i hi)) j (hZU j (hmemZ j hj)) hij)
      (fun i hi j hj => hRdisj' i (hactU i (hmemG i hi)) j (hZU j (hmemZ j hj)) (by
        rintro rfl
        exact (Finset.mem_sdiff.mp (hmemG i hi)).2 (hmemZ i hj)))
      (fun j hj => hRK j (hZU j (hmemZ j hj)))
      (fun j hj => hinput j (hmemZ j hj))
      w (fun x hx => hw x (fun j hj => hx j (Finset.mem_toList.mpr hj)))
    rw [Finset.sum_map_toList, Finset.sum_map_toList] at hcostE
    -- the target restoration budget
    have hZsum : ∑ j ∈ Z₀, A * s j ≤ 2 * A * k * q * S := by
      calc ∑ j ∈ Z₀, A * s j ≤ ∑ _j ∈ Z₀, A * (2 * q * S) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hs2 j hj) hA
        _ = Z₀.card * (A * (2 * q * S)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ k * (A * (2 * q * S)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hZ₀)
            positivity
        _ = 2 * A * k * q * S := by ring
    -- the right side is nonnegative: disjoint intervals have total length at most `T`
    have hsumT : ∑ i ∈ G, (b i - a i) ≤ O.duration := by
      apply sum_length_disjoint_Ioo_le G a b (fun i hi => (hinside i (hG hi)).2.1)
        (fun i hi => ⟨(hinside i (hG hi)).1, (hinside i (hG hi)).2.2⟩) _ hT
      intro i hi j hj hij
      rcases hGdisj i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij with h | h
      · exact Set.disjoint_left.mpr fun x hx hx' => absurd (hx.2.trans (h.trans_lt hx'.1))
          (lt_irrefl x)
      · exact Set.disjoint_left.mpr fun x hx hx' => absurd (hx'.2.trans (h.trans_lt hx.1))
          (lt_irrefl x)
    have hsum0 : 0 ≤ ∑ i ∈ G, (b i - a i) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hinside i (hG hi)).2.1
    have hnonneg : 0 ≤ C * O.duration - (C - c₁) * ∑ i ∈ G, (b i - a i) +
        2 * A * k * q * S := by
      have h1 : (C - c₁) * ∑ i ∈ G, (b i - a i) ≤ (C - c₁) * O.duration :=
        mul_le_mul_of_nonneg_left hsumT (by linarith)
      have h2 : 0 ≤ 2 * A * k * q * S := by positivity
      nlinarith
    apply ENNReal.toReal_le_of_le_ofReal hnonneg
    refine hcostE.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  have hfin : Etgt ≠ ⊤ := by
    have h := s21B_active_surgery_cost O E K K₁ K₂ hC hc₁ hc hcC hqR hHr hCE hOK hO₁ hO₂
      a b γ R ([] : List ι) (by simp) (by simp) (by simp) (by simp) (by simp) List.Pairwise.nil
      List.Pairwise.nil (by simp) R supp s Z₀.toList
      (fun j hj => hs j (Finset.mem_toList.mp hj))
      (fun j hj => hsupp j (Finset.mem_toList.mp hj))
      ((Finset.nodup_toList Z₀).pairwise_of_forall_ne fun i hi j hj hij =>
        hRdisj (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_toList.mp hi)))
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_toList.mp hj))) hij)
      (by simp) (fun j hj => hRK j (Finset.mem_union_right _ (Finset.mem_toList.mp hj)))
      (fun j hj => hinput j (Finset.mem_toList.mp hj))
      w (fun x hx => hw x (fun j hj => hx j (Finset.mem_toList.mpr hj)))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hlowR : C * O.duration - δ * S ≤ Etgt.toReal := by
    have := ENNReal.toReal_mono hfin hlower
    exact (le_max_left _ _).trans (by rwa [ENNReal.toReal_ofReal'] at this)
  exact s21_active_universe_card_le act Z₀ k hk hZ₀ a b Hc hc₁C hb₀ hA hq hS herror
    hinside hHm hHJ hdisjH hcharge hledger hlowR

end PositiveQMetric

#print axioms PositiveQMetric.s21B_len_le_weightedLen
#print axioms PositiveQMetric.s21B_shifted_shortcut_len_le
#print axioms PositiveQMetric.s21B_target_lower_of_shift
#print axioms PositiveQMetric.s21B_active_universe_card_le_of_surgery
