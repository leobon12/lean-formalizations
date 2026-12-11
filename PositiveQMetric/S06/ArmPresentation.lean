import PositiveQMetric.S06.RectifiableCompetitor
import PositiveQMetric.S06.LFPPPathBridge

/-!
# A cheap crossing with two marked arms is a rectifiable marked competitor

Deterministic part of SV-06.12 (`blueprint/SV-06.md`); proof of Proposition 6.2, paper p. 27,
text lines 1443–1450: "The chosen path and its arms are legitimate competitors by Lemma 6.1."

* `exists_measurable_coordinate_section`: every continuous arm covering a coordinate interval has
  a Borel measurable section (the first-hit section; its sublevel sets are images of compact
  initial parameter intervals). This is the section to which Lemma 5.4 is applied.
* `sectionPenalty_le_section_average`: the averaged section minimum (6.1) is at most the average
  of the barrier along any measurable section.
* `exists_presentation_of_arms`: a rectifiable path in `U` with two arms (parameter intervals
  mapped into the two closed targets and covering the marked intervals) is a
  `RectifiableMarkedPresentation`: subdivide the path at the four arm endpoints; the marks are
  the pieces inside the arms. Its additive cost is exactly the weighted length of the path.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- **First-hit section.** A continuous arm whose coordinate image covers `[a,b]` has a Borel
section over `[a,b]` with values on the arm. -/
theorem exists_measurable_coordinate_section {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {γ : ℝ → E} {u u' : ℝ} (huu : u ≤ u')
    (hγ : ContinuousOn γ (Icc u u')) {coord : E → ℝ} (hcoord : Continuous coord) {a b : ℝ}
    (hcov : Icc a b ⊆ coord '' (γ '' Icc u u')) :
    ∃ σ : ℝ → E, Measurable σ ∧ ∀ t ∈ Icc a b, σ t ∈ γ '' Icc u u' ∧ coord (σ t) = t := by
  classical
  let π : ℝ → ℝ := fun s => (projIcc u u' huu s : ℝ)
  have hπ : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπIcc : ∀ s ∈ Icc u u', π s = s := fun s hs => by
    simp only [π, projIcc_of_mem huu hs]
  let γ' : ℝ → E := fun s => γ (π s)
  have hγ' : Continuous γ' :=
    hγ.comp_continuous hπ (fun s => (projIcc u u' huu s).2)
  let c : ℝ → ℝ := fun s => coord (γ' s)
  have hc : Continuous c := hcoord.comp hγ'
  let S : ℝ → Set ℝ := fun t => Icc u u' ∩ c ⁻¹' {t}
  have hScpt (t : ℝ) : IsCompact (S t) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  let h : ℝ → ℝ := fun t => sInf (S t)
  have hSne (t : ℝ) : (S t).Nonempty ↔ t ∈ c '' Icc u u' := by
    constructor
    · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hst⟩
    · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hst⟩
  have hmem (t : ℝ) (hne : (S t).Nonempty) : h t ∈ S t := (hScpt t).sInf_mem hne
  have hle_iff (t c' : ℝ) (hne : (S t).Nonempty) : h t ≤ c' ↔ ∃ s ∈ S t, s ≤ c' := by
    constructor
    · intro hle; exact ⟨h t, hmem t hne, hle⟩
    · rintro ⟨s, hs, hsc⟩
      exact (csInf_le ⟨u, fun x hx => hx.1.1⟩ hs).trans hsc
  have hhmeas : Measurable h := by
    refine measurable_of_Iic fun c' => ?_
    have hset : h ⁻¹' Iic c' = c '' (Icc u u' ∩ Iic c') ∪
        ((c '' Icc u u')ᶜ ∩ {_t | (0 : ℝ) ≤ c'}) := by
      ext t
      simp only [mem_preimage, mem_Iic, mem_union, mem_image, mem_inter_iff, mem_compl_iff,
        mem_setOf_eq]
      by_cases hne : (S t).Nonempty
      · rw [hle_iff t c' hne]
        have hin : t ∈ c '' Icc u u' := (hSne t).mp hne
        constructor
        · rintro ⟨s, ⟨hs, hst⟩, hsc⟩
          exact Or.inl ⟨s, ⟨hs, hsc⟩, hst⟩
        · rintro (⟨s, ⟨hs, hsc⟩, hst⟩ | ⟨hnot, _⟩)
          · exact ⟨s, ⟨hs, hst⟩, hsc⟩
          · exact absurd hin hnot
      · have hempty : S t = ∅ := not_nonempty_iff_eq_empty.mp hne
        have hnotin : t ∉ c '' Icc u u' := fun hin => hne ((hSne t).mpr hin)
        have h0 : h t = 0 := by simp only [h, hempty, Real.sInf_empty]
        rw [h0]
        constructor
        · intro hc0; exact Or.inr ⟨hnotin, hc0⟩
        · rintro (⟨s, ⟨hs, _⟩, hst⟩ | ⟨_, hc0⟩)
          · exact absurd ⟨s, hs, hst⟩ hnotin
          · exact hc0
    rw [hset]
    refine MeasurableSet.union ?_ (MeasurableSet.inter ?_ ?_)
    · exact ((isCompact_Icc.inter_right isClosed_Iic).image hc).isClosed.measurableSet
    · exact (isCompact_Icc.image hc).isClosed.measurableSet.compl
    · by_cases h0 : (0 : ℝ) ≤ c'
      · simp only [h0, setOf_true, MeasurableSet.univ]
      · simp only [h0, setOf_false, MeasurableSet.empty]
  refine ⟨fun t => γ' (h t), hγ'.measurable.comp hhmeas, ?_⟩
  intro t ht
  obtain ⟨y, ⟨s, hs, rfl⟩, hst⟩ := hcov ht
  have hne : (S t).Nonempty := ⟨s, hs, by simp only [c, γ', mem_preimage, mem_singleton_iff,
    hπIcc s hs, hst]⟩
  obtain ⟨hhIcc, hht⟩ := hmem t hne
  refine ⟨⟨h t, hhIcc, by simp only [γ', hπIcc _ hhIcc]⟩, ?_⟩
  exact hht

section PenaltySection

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
variable [MeasurableSpace E] [BorelSpace E]

/-- The averaged section minimum (6.1) is at most the average of the barrier along any
measurable section of the marked trace. -/
theorem sectionPenalty_le_section_average {A : Set E} {coord Z : E → ℝ} {a b : ℝ}
    (hab : a < b) (hA : IsCompact A) (hcoord : Continuous coord) (hZ : Continuous Z)
    (hcover : Icc a b ⊆ coord '' A) {σ : ℝ → E} (hσ : Measurable σ)
    (hσA : ∀ t ∈ Icc a b, σ t ∈ A ∧ coord (σ t) = t) :
    sectionPenalty A coord Z a b hcover ≤ (b - a)⁻¹ * ∫ t in Icc a b, Z (σ t) := by
  have hmin := integrable_sectionMinimum_interval hA hcoord hZ hcover
  obtain ⟨M, hM⟩ := hA.bddAbove_image hZ.norm.continuousOn
  have hint : Integrable (fun t : Icc a b => Z (σ t)) (sectionLevelMeasure a b) := by
    apply Integrable.of_bound
      ((hZ.measurable.comp hσ).comp measurable_subtype_coe).aestronglyMeasurable M
    exact Eventually.of_forall fun t => hM (mem_image_of_mem _ (hσA t t.property).1)
  have hle : (∫ t : Icc a b,
      sectionMinimum A coord Z ⟨t.val, hcover t.property⟩ ∂sectionLevelMeasure a b) ≤
        ∫ t : Icc a b, Z (σ t) ∂sectionLevelMeasure a b :=
    integral_mono hmin hint fun t => sectionMinimum_le hA hcoord hZ.continuousOn _
      (hσA t t.property).1 (hσA t t.property).2
  have heq : (∫ t : Icc a b, Z (σ t) ∂sectionLevelMeasure a b) =
      ∫ t in Icc a b, Z (σ t) := by
    unfold sectionLevelMeasure
    exact integral_subtype_comap measurableSet_Icc (fun t => Z (σ t))
  unfold sectionPenalty
  rw [← heq]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sub_pos.mpr hab).le)

end PenaltySection

/-- Consecutive indices of an order-convex set of `Fin n` are chain connected. -/
theorem reflTransGen_of_ordConnected {n : ℕ} (R : Fin n → Fin n → Prop)
    (hR : ∀ k l : Fin n, l.val = k.val + 1 → R k l) (hsymm : ∀ k l, R k l → R l k)
    (s : Set (Fin n)) (hs : ∀ k l m : Fin n, k ∈ s → m ∈ s → k ≤ l → l ≤ m → l ∈ s) :
    ∀ e f : s, Relation.ReflTransGen (fun x y : s => R x y) e f := by
  have hsymm' : ∀ e f : s, Relation.ReflTransGen (fun x y : s => R x y) e f →
      Relation.ReflTransGen (fun x y : s => R x y) f e := by
    intro e f h
    induction h with
    | refl => rfl
    | tail _ hjk ih =>
      exact (Relation.ReflTransGen.single (r := fun x y : s => R x y) (hsymm _ _ hjk)).trans ih
  have hmono : ∀ (k : ℕ) (e f : s), f.val.val = e.val.val + k →
      Relation.ReflTransGen (fun x y : s => R x y) e f := by
    intro k
    induction k with
    | zero =>
      intro e f hef
      have : e = f := Subtype.ext (Fin.ext (by omega))
      rw [this]
    | succ k ih =>
      intro e f hef
      have hlt : f.val.val - 1 < n := by have := f.val.isLt; omega
      let f' : Fin n := ⟨f.val.val - 1, hlt⟩
      have hf' : f' ∈ s := hs e.val f' f.val e.property f.property
        (by change e.val.val ≤ f.val.val - 1; omega) (by change f.val.val - 1 ≤ f.val.val; omega)
      exact (ih e ⟨f', hf'⟩ (by change f.val.val - 1 = _; omega)).tail
        (hR f' f.val (by change f.val.val = f.val.val - 1 + 1; omega))
  intro e f
  rcases le_total e.val.val f.val.val with h | h
  · exact hmono (f.val.val - e.val.val) e f (by omega)
  · exact hsymm' f e (hmono (e.val.val - f.val.val) f e (by omega))

/-- The images of consecutive partition cells `a ≤ k < b` fill exactly `P '' [tₐ, t_b]`. -/
theorem iUnion_cells_image {X : Type*} (P : ℝ → X) (p : IccPartition 0 1) {a b : ℕ}
    (hab : a < b) (hb : b ≤ p.n) :
    (⋃ k : {k : Fin p.n // a ≤ k.val ∧ k.val < b}, P '' Icc (p.t k.val) (p.t (k.val + 1))) =
      P '' Icc (p.t a) (p.t b) := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.mp hx
    refine ⟨s, ⟨(p.le_t k.property.1 (by have := k.val.isLt; omega)).trans hs.1,
      hs.2.trans (p.le_t (by have := k.property.2; omega) hb)⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.findGreatest (fun i => p.t i ≤ s) (b - 1) := ⟨_, rfl⟩
    have hja : a ≤ j := hjdef ▸ Nat.le_findGreatest (by omega) hs.1
    have hjb : j ≤ b - 1 := hjdef ▸ Nat.findGreatest_le _
    have hj : p.t j ≤ s := hjdef ▸
      Nat.findGreatest_spec (P := fun i => p.t i ≤ s) (show a ≤ b - 1 by omega) hs.1
    have hj1 : s ≤ p.t (j + 1) := by
      by_cases hjlast : j + 1 ≤ b - 1
      · have hg := Nat.findGreatest_is_greatest (P := fun i => p.t i ≤ s)
          (show Nat.findGreatest (fun i => p.t i ≤ s) (b - 1) < j + 1 by omega) hjlast
        exact (lt_of_not_ge hg).le
      · have : j + 1 = b := by omega
        rw [this]; exact hs.2
    have hjb' : j < b := by
      have h1 : 1 ≤ b := Nat.one_le_of_lt hab
      exact lt_of_le_of_lt hjb (Nat.sub_lt h1 Nat.one_pos)
    exact mem_iUnion.mpr ⟨⟨⟨j, lt_of_lt_of_le hjb' hb⟩, hja, hjb'⟩, s, ⟨hj, hj1⟩, rfl⟩

/-- **Arm packaging (SV-06.12).** A rectifiable path in the ambient region with two arms in
the closed targets covering the marked intervals is a rectifiable marked presentation, with
additive cost equal to the weighted length of the path and marks equal to the two arms. -/
theorem exists_presentation_of_arms {d : ℕ} (T : NetworkGeometry d) {γ : ℝ → Space d}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγlen : curveLength γ 0 1 ≠ ⊤)
    (hγU : MapsTo γ (Icc 0 1) T.ambient) (u u' : Fin 2 → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (huu : ∀ i, u i < u' i) (hu1 : ∀ i, u' i ≤ 1)
    (harm : ∀ i, MapsTo γ (Icc (u i) (u' i)) (T.target i))
    (hcov : ∀ i, Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc (u i) (u' i))) :
    ∃ (ι : Type) (_ : Fintype ι) (A : RectifiableMarkedPresentation T ι),
      (∀ w, A.cost w = HigherDimLQGMetric.weightedLength w γ 0 1) ∧
      ∀ i, A.markTrace i = γ '' Icc (u i) (u' i) := by
  classical
  obtain ⟨p, hp, hpt⟩ := exists_partition_through {u 0, u' 0, u 1, u' 1} (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨hu0 0, (huu 0).le.trans (hu1 0)⟩
    · exact ⟨(hu0 0).trans (huu 0).le, hu1 0⟩
    · exact ⟨hu0 1, (huu 1).le.trans (hu1 1)⟩
    · exact ⟨(hu0 1).trans (huu 1).le, hu1 1⟩)
  have hA (i : Fin 2) : ∃ a ≤ p.n, p.t a = u i := by
    fin_cases i
    · exact hpt _ (by simp)
    · exact hpt _ (by simp)
  have hB (i : Fin 2) : ∃ b ≤ p.n, p.t b = u' i := by
    fin_cases i
    · exact hpt _ (by simp)
    · exact hpt _ (by simp)
  choose a ha hat using hA
  choose b hb hbt using hB
  have hab (i : Fin 2) : a i < b i := by
    by_contra hcon
    have := p.le_t (not_lt.mp hcon) (ha i)
    rw [hat i, hbt i] at this
    exact absurd (huu i) (not_lt.mpr this)
  let edge : Fin p.n → ℝ → Space d := fun k => partitionSubcurve γ p k
  let mark : Fin 2 → Finset (Fin p.n) := fun i =>
    Finset.univ.filter fun k => a i ≤ k.val ∧ k.val < b i
  have hmark (i : Fin 2) (k : Fin p.n) : k ∈ mark i ↔ a i ≤ k.val ∧ k.val < b i := by
    simp [mark]
  -- each piece is the image of its parameter cell
  have himg (k : Fin p.n) : edge k '' Icc (0 : ℝ) 1 = γ '' Icc (p.t k) (p.t (k + 1)) :=
    partitionSubcurve_image γ p k
  -- consecutive pieces are endpoint incident
  have hinc : ∀ k l : Fin p.n, l.val = k.val + 1 → endpointIncidence edge k l := by
    intro k l hkl
    refine ⟨1, by simp, 0, by simp, ?_⟩
    simp only [edge, partitionSubcurve_one, partitionSubcurve_zero, hkl]
  -- the marked traces
  have hmarkTrace (i : Fin 2) :
      (⋃ e : {e // e ∈ mark i}, edge e '' Icc (0 : ℝ) 1) = γ '' Icc (u i) (u' i) := by
    rw [← hat i, ← hbt i, ← iUnion_cells_image γ p (hab i) (hb i)]
    ext x
    simp only [mem_iUnion, himg]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨⟨e.val, (hmark i e.val).mp e.property⟩, he⟩
    · rintro ⟨k, hk⟩
      exact ⟨⟨k.val, (hmark i k.val).mpr k.property⟩, hk⟩
  -- every piece has finite length
  have hrect (k : Fin p.n) : curveLength (edge k) 0 1 ≠ ⊤ := by
    have hsum := sum_weightedLength_partitionSubcurve (fun _ : Space d => (1 : ℝ)) γ p
    have htot : HigherDimLQGMetric.weightedLength (fun _ : Space d => (1 : ℝ)) γ 0 1 ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        (M := 1) fun _ _ => le_rfl)
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hγlen
    have hk : HigherDimLQGMetric.weightedLength (fun _ : Space d => (1 : ℝ)) (edge k) 0 1 ≠ ⊤ := by
      refine ne_top_of_le_ne_top htot ?_
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => HigherDimLQGMetric.weightedLength
        (fun _ : Space d => (1 : ℝ)) (partitionSubcurve γ p k) 0 1)
        (fun _ _ => bot_le) (Finset.mem_univ k)
    exact curveLength_ne_top_of_weightedLength_ne_top (U := univ) continuousOn_const
      (fun _ _ => one_pos) (continuousOn_partitionSubcurve hγc p k) (mapsTo_univ _ _) hk
  refine ⟨Fin p.n, inferInstance, {
    edge := edge
    continuous_edge := fun k => continuousOn_partitionSubcurve hγc p k
    rectifiable_edge := hrect
    edge_subset := fun k => mapsTo_partitionSubcurve γ hγU p k
    endpoint_connected := ?_
    mark := mark
    mark_endpoint_connected := ?_
    mark_subset_target := ?_
    covers := ?_ }, ?_, ?_⟩
  · intro e f
    have h := reflTransGen_of_ordConnected (endpointIncidence edge) hinc
      (fun _ _ h => endpointIncidence_symm h) univ (fun _ _ _ _ _ _ _ => mem_univ _)
      ⟨e, mem_univ _⟩ ⟨f, mem_univ _⟩
    exact Relation.ReflTransGen.lift (p := endpointIncidence edge) Subtype.val
      (fun _ _ hxy => hxy) _ _ h
  · intro i e f
    have h := reflTransGen_of_ordConnected (endpointIncidence edge) hinc
      (fun _ _ h => endpointIncidence_symm h) {k | k ∈ mark i} (by
        intro k l m hk hm hkl hlm
        simp only [mem_setOf_eq, hmark] at hk hm ⊢
        exact ⟨hk.1.trans hkl, lt_of_le_of_lt hlm hm.2⟩) e f
    exact h
  · intro i e he s hs
    have hsub : edge e '' Icc (0 : ℝ) 1 ⊆ γ '' Icc (u i) (u' i) := by
      rw [← hmarkTrace i]
      exact subset_iUnion_of_subset ⟨e, he⟩ subset_rfl
    obtain ⟨r, hr, hrx⟩ := hsub (mem_image_of_mem _ hs)
    rw [← hrx]
    exact harm i hr
  · intro i
    change Icc (T.left i) (T.right i) ⊆
      T.coord i '' (⋃ e : {e // e ∈ mark i}, edge e '' Icc (0 : ℝ) 1)
    rw [hmarkTrace i]
    exact hcov i
  · intro w
    exact sum_weightedLength_partitionSubcurve w γ p
  · intro i
    exact hmarkTrace i

end PositiveQMetric

#print axioms PositiveQMetric.exists_measurable_coordinate_section
#print axioms PositiveQMetric.sectionPenalty_le_section_average
#print axioms PositiveQMetric.exists_presentation_of_arms
