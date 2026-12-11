import PositiveQMetric.S21.B_13Output

/-!
# SV-21.10/13 without a selector: every minimizer of the output visits every support

Theorem 13.46, paper p. 96, text lines 5082–5086 and 5108–5112 (SV-21.10, SV-21.13, SV-21.14 of
the blueprint). The paper deletes a label "whenever the consistently selected discounted minimizer
avoids its positive support", and SV-21.14 needs one selected curve shared by all shifted outputs.

**SIMPLER.** No selector is needed for the deletion and the common-path logic. Delete a label
whenever **some** minimizer of the current discounted problem avoids its support (the minimum is
unchanged by `s21_discountedDist_erase_eq`); the procedure stops at an output `Z` all of whose
minimizers — on any parameter interval — visit every support of `Z`
(`s21B_exists_stable_output_allMinimizers`). Every condition of the output event can then be
stated for **every** minimizing path, and at the shifted field `h + f_Z` (whose discounted
competitor is `D_h`) it applies to any one fixed minimizer of the common `D_h` problem. Only the
measurability of the resulting event still needs Appendix A.8's analytic-set facts.

* `S21BMinimizer`: a minimizer of `D_{h-f_J}[K](K₁,K₂)` on a parameter interval;
* `s21B_exists_stable_output_allMinimizers`: the selector-free deletion (no existence of
  minimizers is needed);
* `s21B_output_of_subset_all`: the SV-21.13 output of one `k`-subset, with `|Z| ≥ κk` and, for
  **every** minimizing unit-speed original path `O`, visits of all supports and `#act(Z,O) ≥ κ|Z|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

variable {X : Type*}

/-- A minimizer of the discounted endpoint problem `D_{h-f_J}[K](K₁,K₂)` on `[a,b]`. -/
def S21BMinimizer {ι : Type*} (D : ExtMetric X) (ξ : ℝ) (f : ι → X → ℝ) (K K₁ K₂ : Set X)
    (J : Finset ι) (P : ℝ → X) (a b : ℝ) : Prop :=
  D.IsCurve P a b ∧ MapsTo P (Icc a b) K ∧ P a ∈ K₁ ∧ P b ∈ K₂ ∧
    D.weightedLen (s21DiscountWeight ξ f J) P a b = s21DiscountedDist D ξ f K K₁ K₂ J

/-- **SV-21.10, selector-free deletion.** There is an output `Z ⊆ I` with the same discounted
minimum as `I` such that every minimizer of the `Z`-problem, on any parameter interval, visits the
positive support of every label of `Z`. -/
theorem s21B_exists_stable_output_allMinimizers (D : ExtMetric X) {ι : Type*} [DecidableEq ι]
    {ξ : ℝ} (hξ : 0 ≤ ξ) {f : ι → X → ℝ} (hf : ∀ i x, 0 ≤ f i x) (K K₁ K₂ : Set X)
    (I : Finset ι) :
    ∃ Z ⊆ I, s21DiscountedDist D ξ f K K₁ K₂ Z = s21DiscountedDist D ξ f K K₁ K₂ I ∧
      ∀ (P : ℝ → X) (a b : ℝ), S21BMinimizer D ξ f K K₁ K₂ Z P a b →
        ∀ i ∈ Z, ∃ t ∈ Icc a b, 0 < f i (P t) := by
  have key : ∀ J : Finset ι, J ⊆ I → ∃ Z ⊆ J,
      s21DiscountedDist D ξ f K K₁ K₂ Z = s21DiscountedDist D ξ f K K₁ K₂ J ∧
      ∀ (P : ℝ → X) (a b : ℝ), S21BMinimizer D ξ f K K₁ K₂ Z P a b →
        ∀ i ∈ Z, ∃ t ∈ Icc a b, 0 < f i (P t) := by
    intro J
    induction J using Finset.strongInduction with
    | H J ih =>
      intro hJI
      by_cases hstable : ∀ (P : ℝ → X) (a b : ℝ), S21BMinimizer D ξ f K K₁ K₂ J P a b →
          ∀ i ∈ J, ∃ t ∈ Icc a b, 0 < f i (P t)
      · exact ⟨J, Finset.Subset.refl J, rfl, hstable⟩
      · push Not at hstable
        obtain ⟨P, a, b, ⟨hP, hK, ha, hb, hmin⟩, i, hi, hnot⟩ := hstable
        have havoid : ∀ t ∈ Icc a b, f i (P t) = 0 :=
          fun t ht => le_antisymm (hnot t ht) (hf i _)
        have heq := s21_discountedDist_erase_eq D hξ hf K K₁ K₂ hP hK ha hb hmin havoid
        obtain ⟨Z, hZ, hZval, hZvis⟩ := ih (J.erase i) (Finset.erase_ssubset hi)
          ((Finset.erase_subset i J).trans hJI)
        exact ⟨Z, hZ.trans (Finset.erase_subset i J), hZval.trans heq, hZvis⟩
  exact key I (Finset.Subset.refl I)

/-- A minimizing unit-speed original path of the discounted competitor is a minimizer of the
discounted endpoint problem on `[0, L_J]`. -/
theorem s21B_minimizer_of_originalPath [TopologicalSpace X] (D : ExtMetric X) {ι : Type*}
    {ξ : ℝ} (f : ι → X → ℝ) (J : Finset ι) (hw : Continuous (s21DiscountWeight ξ f J ∘ D.val))
    {K K₁ K₂ : Set X}
    (O : OriginalPath (D.weighted (s21DiscountWeight ξ f J) hw (fun _ => Real.exp_pos _)))
    (hdur : O.duration = (s21DiscountedDist D ξ f K K₁ K₂ J).toReal)
    (hfin : s21DiscountedDist D ξ f K K₁ K₂ J < ⊤)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) (hO₁ : O.curve 0 ∈ K₁)
    (hO₂ : O.curve O.duration ∈ K₂) :
    S21BMinimizer D ξ f K K₁ K₂ J O.curve 0 O.duration := by
  have hcD : D.IsCurve O.curve 0 O.duration := ⟨O.duration_nonneg,
    (D.continuous_from_weighted _ hw (fun _ => Real.exp_pos _)).comp_continuousOn
      O.metric_curve.2⟩
  refine ⟨hcD, hOK, hO₁, hO₂, ?_⟩
  rw [← D.len_weighted _ hw (fun _ => Real.exp_pos _) hcD.2,
    O.arclength 0 O.duration le_rfl O.duration_nonneg le_rfl, sub_zero, hdur]
  exact ENNReal.ofReal_toReal hfin.ne

variable [MetricSpace X]

/-- **SV-21.13 output of one `k`-subset, selector-free.** As `s21B_output_of_subset`, but the
output `Z` is the selector-free one: a minimizing unit-speed original path exists, `|Z| ≥ κk`,
and **every** minimizing unit-speed original path `O` of the `Z`-problem visits every support of
`Z` and carries at least `κ|Z|` active labels. -/
theorem s21B_output_of_subset_all (D E : ExtMetric X) (hval : Continuous D.val) {C : ℝ}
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
    (act : Finset ι → (ℝ → X) → ℝ → Finset ι)
    (hrest : ∀ Z ⊆ I, ∀ O : OriginalPath
        (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
      O.curve O.duration ∈ K₂ →
      act Z O.curve O.duration ⊆ Z ∧
      (∀ j ∈ act Z O.curve O.duration,
        S21BRestorationAvail O E c qR Hr (s j) (R j) (s21BSupp f j)) ∧
      (∀ j ∈ Z \ act Z O.curve O.duration, ∀ hy : HybridCurve O E, hy.Fresh (R j) →
        S21_11FreshContactsInput E hy.curve O.duration ε₀ (s j) (R j) (s21BSupp f j)))
    (h1338 : ENNReal.ofReal (C * L - δ * S) ≤ s21SetDist E K K₁ K₂) :
    ∃ Z ⊆ I,
      (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal ≤ L - g * k * q * S ∧
      C * g / (4 * (1 + (1 - qR) * Hr)) * k ≤ Z.card ∧
      (∃ O : OriginalPath
          (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
        O.duration = (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal ∧
        (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) ∧ O.curve 0 ∈ K₁ ∧
        O.curve O.duration ∈ K₂) ∧
      ∀ O : OriginalPath
          (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
        O.duration = (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal →
        (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
        O.curve O.duration ∈ K₂ →
        (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
        C * g / (4 * (1 + (1 - qR) * Hr)) * Z.card ≤ (act Z O.curve O.duration).card := by
  have hfinJ : ∀ J, s21DiscountedDist D ξ f K K₁ K₂ J < ⊤ := fun J =>
    (s21_discountedDist_anti D hξ hf K K₁ K₂ (Finset.empty_subset J)).trans_lt hfin
  obtain ⟨Z, hZI, hZeq, hvisAll⟩ := s21B_exists_stable_output_allMinimizers D hξ hf K K₁ K₂ I
  have hgainZ : (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal ≤ L - g * k * q * S := by
    rw [hZeq]; exact hgainI
  -- survival along any minimizing original path of the output
  have hsurvO : ∀ O : OriginalPath
      (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      O.duration = (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal →
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
      O.curve O.duration ∈ K₂ →
      C * g / (4 * (1 + (1 - qR) * Hr)) * k ≤ Z.card ∧
      C * g / (4 * (1 + (1 - qR) * Hr)) * Z.card ≤ (act Z O.curve O.duration).card := by
    intro O hdur hOK hO0 hOT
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
    have hgainO : O.duration ≤ L - g * k * q * S := by rw [hdur]; exact hgainZ
    have hsurv := s21B_survival_of_restoration O E K K₁ K₂ hC hc hcC hqR hHr hε₀0 hg hA hε₀ hq
      hS hk herror hOK hO0 hOT Z (act Z O.curve O.duration) hactZ ((Finset.card_le_card hZI).trans hIk) R
      (s21BSupp f) s (fun j hj => hs j (hZI hj)) (fun j hj => hs2 j (hZI hj))
      (hRdisj.subset (by exact_mod_cast hZI)) (fun j hj => hRK j (hZI hj)) hpiece hactive
      hinactive h1338 hgainO
    exact ⟨hsurv.2.2.1, hsurv.2.2.2⟩
  -- existence of a minimizing unit-speed original path (SV-21.7 attainment)
  obtain ⟨sel, hsel⟩ := s21B_exists_constSpeed_selector D hval (fun J => s21DiscountWeight ξ f J)
    hw (fun _ _ => Real.exp_pos _) DJ hDJ hK hK₁ hK₂ hK₁K hK₂K hfinJ
  obtain ⟨hcont, hcW, hlip, htot, hKsel, h0, h1⟩ := hsel Z
  have hLZ := hposZ Z hZI
  set O₀ := s21BOriginalPath _ (sel Z) hLZ hcont hcW hlip htot with hO₀
  have hO₀dur : O₀.duration = (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal := rfl
  have hO₀K : ∀ t ∈ Icc (0 : ℝ) O₀.duration, O₀.curve t ∈ K :=
    s21BOriginalPath_mapsTo _ (sel Z) hLZ hcont hcW hlip htot hKsel
  have hO₀0 : O₀.curve 0 ∈ K₁ := by
    change sel Z (0 / (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal) ∈ K₁
    rw [zero_div]; exact h0
  have hO₀T : O₀.curve O₀.duration ∈ K₂ := by
    change sel Z ((s21DiscountedDist D ξ f K K₁ K₂ Z).toReal /
      (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal) ∈ K₂
    rw [div_self hLZ.ne']; exact h1
  refine ⟨Z, hZI, hgainZ, (hsurvO O₀ hO₀dur hO₀K hO₀0 hO₀T).1,
    ⟨O₀, hO₀dur, hO₀K, hO₀0, hO₀T⟩, fun O hdur hOK hO0 hOT => ⟨?_, (hsurvO O hdur hOK hO0 hOT).2⟩⟩
  exact hvisAll O.curve 0 O.duration
    (s21B_minimizer_of_originalPath D f Z (hw Z) O hdur (hfinJ Z) hOK hO0 hOT)

end PositiveQMetric

#print axioms PositiveQMetric.s21B_exists_stable_output_allMinimizers
#print axioms PositiveQMetric.s21B_minimizer_of_originalPath
#print axioms PositiveQMetric.s21B_output_of_subset_all
