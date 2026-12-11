import PositiveQMetric.S21.B_10to12

/-!
# SV-21.13: the output of one `k`-subset (SV-21.10 and SV-21.12 combined)

Theorem 13.46, paper p. 96, text lines 5082–5106 (SV-21.10, SV-21.12, SV-21.13 of the blueprint):
"Every `k`-subset of the `N` visited labels maps to an output `Z ⊆ I` in the stated size range by
SV-21.10/12."

`s21B_output_of_subset` proves this for one outcome and one input set `I`: SV-21.7's attainment
for every discounted competitor (constant-speed selector, `B_10to12.lean`), SV-21.10's exact
deletion (forward prover's `s21_exists_stable_discount_output_of_selector`), the unit-speed
original path of the output (`s21BOriginalPath`), and SV-21.12's restoration ledger and survival
algebra (`s21B_survival_of_restoration`). The output `Z ⊆ I`

* has discounted minimum `L_Z = L_I ≤ L - g k q S` (the insertion gain is the hypothesis
  `hgainI`, produced by the forward prover's `s21_insertion_gain` from Proposition 13.42),
* has a selected unit-speed minimizer visiting every retained support,
* satisfies `|Z| ≥ κ k` and `#act(Z) ≥ κ |Z|`, `κ = Cg/(4A∗)`.

The local inputs at the output's path (Lemma 13.37 for active labels, SV-21.11 for inactive ones,
and the active classification itself) are required for every minimizing original path of every
`Z ⊆ I` (`hrest`): the local contracts of Proposition 13.42 are universal over admissible paths.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

variable {X : Type*}

/-- The positive support `{f_i > 0}` of a profile. -/
def s21BSupp {ι : Type*} (f : ι → X → ℝ) (i : ι) : Set X := {x | 0 < f i x}

/-- Off the positive supports of `J` the pure-discount weight is one. -/
theorem s21B_discountWeight_eq_one_off {ι : Type*} {ξ : ℝ} {f : ι → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (J : Finset ι) {x : X} (hx : x ∉ ⋃ j ∈ J, s21BSupp f j) :
    s21DiscountWeight ξ f J x = 1 := by
  have hzero : ∀ j ∈ J, f j x = 0 := fun j hj =>
    le_antisymm (not_lt.mp fun hlt => hx (mem_iUnion₂.mpr ⟨j, hj, hlt⟩)) (hf j x)
  simp [s21DiscountWeight, Finset.sum_eq_zero hzero]

variable [MetricSpace X]

/-- **SV-21.10 + SV-21.12 for one `k`-subset `I`** (the output map of SV-21.13). -/
theorem s21B_output_of_subset (D E : ExtMetric X) (hval : Continuous D.val) {C : ℝ}
    (hC : 0 < C) (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {ι : Type*} [DecidableEq ι] {ξ : ℝ} (hξ : 0 ≤ ξ) (f : ι → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hw : ∀ J, Continuous (s21DiscountWeight ξ f J ∘ D.val))
    (DJ : Finset ι → LSCMetric X)
    (hDJ : ∀ J, (DJ J).toExtMetric =
      D.weighted (s21DiscountWeight ξ f J) (hw J) (fun _ => Real.exp_pos _))
    {K K₁ K₂ : Set X} (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K) (hfin : s21DiscountedDist D ξ f K K₁ K₂ ∅ < ⊤)
    (I : Finset ι) {k : ℕ} (hIk : I.card ≤ k) (hk : 1 ≤ k)
    {L g q S δ c qR Hr ε₀ : ℝ}
    (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hε₀0 : 0 ≤ ε₀) (hg : 0 < g)
    (hA : C * g ≤ 1 + (1 - qR) * Hr) (hε₀ : ε₀ < C * g / 16) (hq : 0 < q) (hS : 0 < S)
    (herror : δ / q ≤ C * g / 4)
    (hgainI : (s21DiscountedDist D ξ f K K₁ K₂ I).toReal ≤ L - g * k * q * S)
    (hposZ : ∀ Z ⊆ I, 0 < (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal)
    (R : ι → Set X) (s : ι → ℝ) (hs : ∀ j ∈ I, 0 < s j) (hs2 : ∀ j ∈ I, s j ≤ 2 * q * S)
    (hRdisj : (↑I : Set ι).PairwiseDisjoint R) (hRK : ∀ j ∈ I, R j ⊆ K)
    (act : Finset ι → (ℝ → X) → Finset ι)
    (hrest : ∀ Z ⊆ I, ∀ O : OriginalPath
        (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
      O.curve O.duration ∈ K₂ →
      act Z O.curve ⊆ Z ∧
      (∀ j ∈ act Z O.curve, S21BRestorationAvail O E c qR Hr (s j) (R j) (s21BSupp f j)) ∧
      (∀ j ∈ Z \ act Z O.curve, ∀ hy : HybridCurve O E, hy.Fresh (R j) →
        S21_11FreshContactsInput E hy.curve O.duration ε₀ (s j) (R j) (s21BSupp f j)))
    (h1338 : ENNReal.ofReal (C * L - δ * S) ≤ s21SetDist E K K₁ K₂) :
    ∃ Z ⊆ I, ∃ O : OriginalPath
        (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      O.duration = (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal ∧
      O.duration ≤ L - g * k * q * S ∧
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) ∧ O.curve 0 ∈ K₁ ∧
      O.curve O.duration ∈ K₂ ∧
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
      C * g / (4 * (1 + (1 - qR) * Hr)) * k ≤ Z.card ∧
      C * g / (4 * (1 + (1 - qR) * Hr)) * Z.card ≤ (act Z O.curve).card := by
  have hfinJ : ∀ J, s21DiscountedDist D ξ f K K₁ K₂ J < ⊤ := fun J =>
    (s21_discountedDist_anti D hξ hf K K₁ K₂ (Finset.empty_subset J)).trans_lt hfin
  obtain ⟨sel, hsel⟩ := s21B_exists_constSpeed_selector D hval (fun J => s21DiscountWeight ξ f J)
    hw (fun _ _ => Real.exp_pos _) DJ hDJ hK hK₁ hK₂ hK₁K hK₂K hfinJ
  -- the selector hypothesis of the forward deletion theorem
  have hselD : ∀ J ⊆ I, D.IsCurve (sel J) 0 1 ∧ MapsTo (sel J) (Icc 0 1) K ∧
      sel J 0 ∈ K₁ ∧ sel J 1 ∈ K₂ ∧
      D.weightedLen (s21DiscountWeight ξ f J) (sel J) 0 1 =
        s21DiscountedDist D ξ f K K₁ K₂ J := by
    intro J _
    obtain ⟨-, hcW, -, htot, hK', h0, h1⟩ := hsel J
    have hcD : D.IsCurve (sel J) 0 1 := ⟨zero_le_one,
      (D.continuous_from_weighted _ (hw J) (fun _ => Real.exp_pos _)).comp_continuousOn hcW.2⟩
    refine ⟨hcD, hK', h0, h1, ?_⟩
    rw [← D.len_weighted _ (hw J) (fun _ => Real.exp_pos _) hcD.2, htot]
    exact ENNReal.ofReal_toReal (hfinJ J).ne
  obtain ⟨Z, hZI, hZeq, hvis⟩ :=
    s21_exists_stable_discount_output_of_selector D hξ hf K K₁ K₂ I sel hselD
  obtain ⟨hcont, hcW, hlip, htot, hKsel, h0, h1⟩ := hsel Z
  have hLZ := hposZ Z hZI
  set O := s21BOriginalPath _ (sel Z) hLZ hcont hcW hlip htot with hO
  have hOdur : O.duration = (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal := rfl
  have hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K :=
    s21BOriginalPath_mapsTo _ (sel Z) hLZ hcont hcW hlip htot hKsel
  have hO0 : O.curve 0 ∈ K₁ := by
    change sel Z (0 / (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal) ∈ K₁
    rw [zero_div]; exact h0
  have hOT : O.curve O.duration ∈ K₂ := by
    change sel Z ((s21DiscountedDist D ξ f K K₁ K₂ Z).toReal /
      (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal) ∈ K₂
    rw [div_self hLZ.ne']; exact h1
  have hgainZ : O.duration ≤ L - g * k * q * S := by rw [hOdur, hZeq]; exact hgainI
  have hvisO : ∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t) := by
    intro i hi
    obtain ⟨t, ht, hft⟩ := hvis i hi
    refine ⟨t * O.duration, ⟨mul_nonneg ht.1 hLZ.le, ?_⟩, ?_⟩
    · calc t * O.duration ≤ 1 * O.duration := mul_le_mul_of_nonneg_right ht.2 hLZ.le
        _ = O.duration := one_mul _
    · have hd : O.duration ≠ 0 := hLZ.ne'
      change 0 < f i (sel Z (t * O.duration / O.duration))
      rw [mul_div_assoc, div_self hd, mul_one]
      exact hft
  obtain ⟨hactZ, hactive, hinactive⟩ := hrest Z hZI O hOK hO0 hOT
  have hpiece : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      (∀ t ∈ Icc u v, ∀ j ∈ Z, O.curve t ∉ s21BSupp f j) →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)) := by
    intro u v hu huv hv hout
    exact s21B_discounted_piece_bound D (s21DiscountWeight ξ f Z) (hw Z)
      (fun _ => Real.exp_pos _) (V := ⋃ j ∈ Z, s21BSupp f j)
      (fun x hx => s21B_discountWeight_eq_one_off hf Z hx) O hC.le hCE u v hu huv hv
      (fun t ht hV => by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hV
        exact hout t ht j hj hxj)
  have hsurv := s21B_survival_of_restoration O E K K₁ K₂ hC hc hcC hqR hHr hε₀0 hg hA hε₀ hq hS
    hk herror hOK hO0 hOT Z (act Z O.curve) hactZ ((Finset.card_le_card hZI).trans hIk) R
    (s21BSupp f) s (fun j hj => hs j (hZI hj)) (fun j hj => hs2 j (hZI hj))
    (hRdisj.subset (by exact_mod_cast hZI)) (fun j hj => hRK j (hZI hj)) hpiece hactive
    hinactive h1338 hgainZ
  exact ⟨Z, hZI, O, hOdur, hgainZ, hOK, hO0, hOT, hvisO, hsurv.2.2.1, hsurv.2.2.2⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21B_discountWeight_eq_one_off
#print axioms PositiveQMetric.s21B_output_of_subset
