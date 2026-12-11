import PositiveQMetric.Metric.Weighted
import PositiveQMetric.S21.FiniteDeletion
import SupercriticalLQGUniqueness.Uniqueness.EndSaving.Choices.ChainV2
import LQGMetric.Metric.Geodesic

/-!
# SV-21.10: pure-discount insertion and exact deletion

Theorem 13.46, paper p. 96, text lines 5082–5086. A finite label set `J`
carries the pure discount `f_J = Σ_{i∈J} f_i ≥ 0`; by Weyl scaling
(Definition 1.1(iii)) the discounted competitor is the base metric weighted by
`w_J = exp(-ξ f_J)`, and its constrained endpoint-set distance is
`L_J = D_{h-f_J}[K](K₁,K₂) = inf_{x∈K₁,y∈K₂} D.weightedDistOn w_J K (x,y)`
(`s21DiscountedDist`). Everything below is deterministic.

* `s21_discountedDist_anti`: removing a nonnegative discount increases every
  path cost (pure-discount monotonicity).
* `s21_discountedDist_erase_eq`: if the selected minimizer for `J` avoids
  `{f_i > 0}`, erasing `i` keeps the minimum *exactly* (both inequalities).
* `s21_insertion_gain`: along the original unit-speed constrained geodesic,
  disjoint designated crossings each saving `gain i` (Proposition 13.42's
  insertion gain `g s_i`, the only external input) give
  `L_I ≤ L - Σ_{i∈I} gain i`.
* `s21_exists_stable_discount_output_of_selector`: with minimizing selected
  curves for every subset (SV-21.7), finite descent produces an output
  `Z ⊆ I` with `L_Z = L_I` whose selected curve visits every retained support.
  No equality of selected curves is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {X ι : Type*}

/-- The pure-discount Weyl weight `exp(-ξ Σ_{i∈J} f_i)` of a finite label set. -/
def s21DiscountWeight (ξ : ℝ) (f : ι → X → ℝ) (J : Finset ι) (x : X) : ℝ :=
  Real.exp (-(ξ * ∑ i ∈ J, f i x))

/-- The discounted constrained endpoint-set distance `D_{h-f_J}[K](K₁,K₂)`. -/
def s21DiscountedDist (D : ExtMetric X) (ξ : ℝ) (f : ι → X → ℝ) (K K₁ K₂ : Set X)
    (J : Finset ι) : ℝ≥0∞ :=
  ⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (s21DiscountWeight ξ f J) K (x, y)

theorem s21DiscountWeight_anti {ξ : ℝ} (hξ : 0 ≤ ξ) {f : ι → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) {J J' : Finset ι} (hJ : J ⊆ J') (x : X) :
    s21DiscountWeight ξ f J' x ≤ s21DiscountWeight ξ f J x := by
  unfold s21DiscountWeight
  apply Real.exp_le_exp.mpr
  have : ∑ i ∈ J, f i x ≤ ∑ i ∈ J', f i x :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ (fun i _ _ => hf i x)
  nlinarith

theorem s21DiscountWeight_le_one {ξ : ℝ} (hξ : 0 ≤ ξ) {f : ι → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (J : Finset ι) (x : X) :
    s21DiscountWeight ξ f J x ≤ 1 := by
  have h := s21DiscountWeight_anti hξ hf (Finset.empty_subset J) x
  simpa [s21DiscountWeight] using h

/-- Pure-discount monotonicity: more discounts, smaller distance. -/
theorem s21_discountedDist_anti (D : ExtMetric X) {ξ : ℝ} (hξ : 0 ≤ ξ) {f : ι → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (K K₁ K₂ : Set X) {J J' : Finset ι} (hJ : J ⊆ J') :
    s21DiscountedDist D ξ f K K₁ K₂ J' ≤ s21DiscountedDist D ξ f K K₁ K₂ J := by
  unfold s21DiscountedDist
  gcongr with x hx y hy
  exact D.weightedDistOn_mono_weight K
    (fun z _ => s21DiscountWeight_anti hξ hf hJ z) (x, y)

/-- An admissible curve from `K₁` to `K₂` inside `K` bounds the discounted
endpoint-set distance by its weighted length. -/
theorem s21_discountedDist_le_weightedLen (D : ExtMetric X) (ξ : ℝ) (f : ι → X → ℝ)
    (K K₁ K₂ : Set X) (J : Finset ι) {P : ℝ → X} {a b : ℝ} (hP : D.IsCurve P a b)
    (hK : MapsTo P (Icc a b) K) (ha : P a ∈ K₁) (hb : P b ∈ K₂) :
    s21DiscountedDist D ξ f K K₁ K₂ J ≤ D.weightedLen (s21DiscountWeight ξ f J) P a b := by
  unfold s21DiscountedDist
  exact (iInf₂_le (P a) ha).trans ((iInf₂_le (P b) hb).trans
    (D.weightedDistOn_le_weightedLen _ K hP hK))

/-- **SV-21.10, erasure.** If a minimizing curve for `J` avoids `{f_i > 0}`,
then erasing `i` changes neither minimum: the removal of a nonnegative discount
can only increase costs, while the avoiding minimizer keeps its cost. -/
theorem s21_discountedDist_erase_eq (D : ExtMetric X) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {f : ι → X → ℝ} (hf : ∀ i x, 0 ≤ f i x) [DecidableEq ι] (K K₁ K₂ : Set X)
    {J : Finset ι} {i : ι} {P : ℝ → X} {a b : ℝ} (hP : D.IsCurve P a b)
    (hK : MapsTo P (Icc a b) K) (ha : P a ∈ K₁) (hb : P b ∈ K₂)
    (hmin : D.weightedLen (s21DiscountWeight ξ f J) P a b = s21DiscountedDist D ξ f K K₁ K₂ J)
    (havoid : ∀ t ∈ Icc a b, f i (P t) = 0) :
    s21DiscountedDist D ξ f K K₁ K₂ (J.erase i) = s21DiscountedDist D ξ f K K₁ K₂ J := by
  refine le_antisymm ?_ (s21_discountedDist_anti D hξ hf K K₁ K₂ (Finset.erase_subset i J))
  calc s21DiscountedDist D ξ f K K₁ K₂ (J.erase i)
      ≤ D.weightedLen (s21DiscountWeight ξ f (J.erase i)) P a b :=
        s21_discountedDist_le_weightedLen D ξ f K K₁ K₂ _ hP hK ha hb
    _ = D.weightedLen (s21DiscountWeight ξ f J) P a b := by
        apply D.weightedLen_congr_weight
        intro t ht
        unfold s21DiscountWeight
        congr 2
        by_cases hi : i ∈ J
        · rw [← Finset.add_sum_erase J _ hi, havoid t ht, zero_add]
        · rw [Finset.erase_eq_of_notMem hi]
    _ = _ := hmin

/-- **SV-21.10, deletion output.** Given, for every subset `J ⊆ I`, a selected
curve `sel J` on `[0,1]` inside `K` from `K₁` to `K₂` attaining `L_J`
(the compact-endpoint attainment and selector of SV-21.7), finite descent —
erase an avoided label and recompute — yields `Z ⊆ I` with `L_Z = L_I` whose
own selected curve visits `{f_i > 0}` for every `i ∈ Z`. -/
theorem s21_exists_stable_discount_output_of_selector (D : ExtMetric X) {ξ : ℝ}
    (hξ : 0 ≤ ξ) {f : ι → X → ℝ} (hf : ∀ i x, 0 ≤ f i x) [DecidableEq ι]
    (K K₁ K₂ : Set X) (I : Finset ι) (sel : Finset ι → ℝ → X)
    (hsel : ∀ J ⊆ I, D.IsCurve (sel J) 0 1 ∧ MapsTo (sel J) (Icc 0 1) K ∧
      sel J 0 ∈ K₁ ∧ sel J 1 ∈ K₂ ∧
      D.weightedLen (s21DiscountWeight ξ f J) (sel J) 0 1 =
        s21DiscountedDist D ξ f K K₁ K₂ J) :
    ∃ Z ⊆ I, s21DiscountedDist D ξ f K K₁ K₂ Z = s21DiscountedDist D ξ f K K₁ K₂ I ∧
      ∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (sel Z t) := by
  have key : ∀ J : Finset ι, J ⊆ I → ∃ Z ⊆ J,
      s21DiscountedDist D ξ f K K₁ K₂ Z = s21DiscountedDist D ξ f K K₁ K₂ J ∧
      ∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (sel Z t) := by
    intro J
    induction J using Finset.strongInduction with
    | H J ih =>
      intro hJI
      by_cases hstable : ∀ i ∈ J, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (sel J t)
      · exact ⟨J, Finset.Subset.refl J, rfl, hstable⟩
      · push Not at hstable
        obtain ⟨i, hi, hnot⟩ := hstable
        obtain ⟨hP, hK, ha, hb, hmin⟩ := hsel J hJI
        have havoid : ∀ t ∈ Icc (0 : ℝ) 1, f i (sel J t) = 0 :=
          fun t ht => le_antisymm (hnot t ht) (hf i _)
        have heq := s21_discountedDist_erase_eq D hξ hf K K₁ K₂ hP hK ha hb hmin havoid
        obtain ⟨Z, hZ, hZval, hZvis⟩ := ih (J.erase i) (Finset.erase_ssubset hi)
          ((Finset.erase_subset i J).trans hJI)
        exact ⟨Z, hZ.trans (Finset.erase_subset i J), hZval.trans heq, hZvis⟩
  exact key I (Finset.Subset.refl I)

/-- **SV-21.10, insertion gain.** Let `P` be the original unit-speed curve on
`[0,L]` inside `K` from `K₁` to `K₂` (the selected constrained competitor
geodesic, `L = L_∅`). Suppose the labels of `I` have pairwise disjoint
designated crossing intervals `[a i, b i] ⊆ [0,L]`, on which every other
profile vanishes (disjoint working regions), and along which the single
discount `f_i` saves at least `gain i` (Proposition 13.42's insertion gain,
`gain i = g s_i ≥ g q S`). Other portions can only decrease since all profiles
are nonnegative. Then `L_I ≤ L - Σ_{i∈I} gain i`. -/
theorem s21_insertion_gain (D : ExtMetric X) {ξ : ℝ} (hξ : 0 ≤ ξ) {f : ι → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) [DecidableEq ι] (K K₁ K₂ : Set X)
    (P : ℝ → X) {L : ℝ} (hP : D.IsCurve P 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) (hK : MapsTo P (Icc 0 L) K)
    (h0 : P 0 ∈ K₁) (hL : P L ∈ K₂)
    (I : Finset ι) (a b gain : ι → ℝ)
    (hinside : ∀ i ∈ I, 0 ≤ a i ∧ a i < b i ∧ b i ≤ L)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hother : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∀ t ∈ Icc (a i) (b i), f j (P t) = 0)
    (hgain_le : ∀ i ∈ I, gain i ≤ b i - a i)
    (hgain : ∀ i ∈ I, D.weightedLen (s21DiscountWeight ξ f {i}) P (a i) (b i) ≤
      ENNReal.ofReal (b i - a i - gain i)) :
    s21DiscountedDist D ξ f K K₁ K₂ I ≤ ENNReal.ofReal (L - ∑ i ∈ I, gain i) := by
  set w := s21DiscountWeight ξ f I with hw
  have hlen (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
      D.weightedLen w P s t ≤ ENNReal.ofReal (t - s) := by
    have h1 : D.weightedLen w P s t ≤ ENNReal.ofReal 1 * D.len P s t :=
      HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        (fun τ _ => s21DiscountWeight_le_one hξ hf I _)
    rw [ENNReal.ofReal_one, one_mul] at h1
    have h2 : D.len P s t = ENNReal.ofReal (t - s) :=
      curveLength_of_hasUnitSpeedOn hunit ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩
    exact h1.trans h2.le
  have hloc (i : ι) (hi : i ∈ I) :
      D.weightedLen w P (a i) (b i) = D.weightedLen (s21DiscountWeight ξ f {i}) P (a i) (b i) := by
    apply D.weightedLen_congr_weight
    intro t ht
    simp only [hw, s21DiscountWeight, Finset.sum_singleton]
    rw [← Finset.add_sum_erase I _ hi, Finset.sum_eq_zero
      (fun j hj => hother i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) t ht),
      add_zero]
  have hchain := SupercriticalLQGUniqueness.Uniqueness.EndSaving.Choices.chain_bound
    I a b (fun s t => D.weightedLen w P s t) (fun s t => ENNReal.ofReal (t - s))
    (fun x y z hxy hyz => (D.weightedLen_add w P hxy hyz).ge)
    (by
      intro x y z hxy hyz
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)]
      congr 1
      ring)
    0 L hP.1 (fun i hi => (hinside i hi).2.1)
    (fun i hi => ⟨(hinside i hi).1, (hinside i hi).2.2⟩) hdisj
    (fun x y hx hxy hy _ => hlen x y hx hxy hy)
  have hpieces : ∑ i ∈ I, D.weightedLen w P (a i) (b i) ≤
      ∑ i ∈ I, ENNReal.ofReal (b i - a i - gain i) :=
    Finset.sum_le_sum fun i hi => (hloc i hi).trans_le (hgain i hi)
  have hfin_pieces : (∑ i ∈ I, ENNReal.ofReal (b i - a i - gain i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  have htotal : D.weightedLen w P 0 L + ∑ i ∈ I, ENNReal.ofReal (b i - a i) ≤
      ENNReal.ofReal (L - 0) + ∑ i ∈ I, ENNReal.ofReal (b i - a i - gain i) :=
    hchain.trans (add_le_add le_rfl hpieces)
  have hW : D.weightedLen w P 0 L ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlen 0 L le_rfl hP.1 le_rfl)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    hfin_pieces⟩) htotal
  rw [ENNReal.toReal_add hW (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_pieces,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (by linarith [hP.1])] at hreal
  have hs1 : ∑ i ∈ I, (ENNReal.ofReal (b i - a i)).toReal = ∑ i ∈ I, (b i - a i) :=
    Finset.sum_congr rfl fun i hi =>
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hinside i hi).2.1.le)
  have hs2 : ∑ i ∈ I, (ENNReal.ofReal (b i - a i - gain i)).toReal =
      ∑ i ∈ I, (b i - a i - gain i) :=
    Finset.sum_congr rfl fun i hi =>
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hgain_le i hi))
  rw [hs1, hs2] at hreal
  have hsplit : ∑ i ∈ I, (b i - a i - gain i) = ∑ i ∈ I, (b i - a i) - ∑ i ∈ I, gain i :=
    Finset.sum_sub_distrib _ _
  have hWle : (D.weightedLen w P 0 L).toReal ≤ L - ∑ i ∈ I, gain i := by linarith
  calc s21DiscountedDist D ξ f K K₁ K₂ I ≤ D.weightedLen w P 0 L :=
        s21_discountedDist_le_weightedLen D ξ f K K₁ K₂ I hP hK h0 hL
    _ = ENNReal.ofReal (D.weightedLen w P 0 L).toReal := (ENNReal.ofReal_toReal hW).symm
    _ ≤ ENNReal.ofReal (L - ∑ i ∈ I, gain i) := ENNReal.ofReal_le_ofReal hWle

end PositiveQMetric

#print axioms PositiveQMetric.s21DiscountWeight_anti
#print axioms PositiveQMetric.s21_discountedDist_anti
#print axioms PositiveQMetric.s21_discountedDist_le_weightedLen
#print axioms PositiveQMetric.s21_discountedDist_erase_eq
#print axioms PositiveQMetric.s21_exists_stable_discount_output_of_selector
#print axioms PositiveQMetric.s21_insertion_gain
