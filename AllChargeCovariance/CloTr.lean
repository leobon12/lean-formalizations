import Mathlib

/-!
# The transfer lemma

* `exists_compact_continuousOn` (Lusin): an a.e. measurable map from a Polish space to a second countable space is continuous on a compact set of almost full measure.
* `transfer`: `X_k`, `Y_k` are random elements of `ℝ^ι` (`ι` countable) with one law `μ`, on probability spaces which may depend on `k`. If `X_k - Y_k → 0` in probability in every coordinate and `Φ` is
  `μ`-a.e. measurable with values in a compact metrizable space, then `(Φ(X_k), Φ(Y_k))` is in any given neighbourhood of the diagonal with probability tending to `1`.
* `transfer_inMeasure`: the form with a metric, for one space and one limit.

The planar library has the lemma for one space and convergence in total variation (`Tangent.tendstoInMeasure_comp_of_tvDist`); here the space may change with `k`, so no coupling is needed at the use.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace AllChargeCovariance.Clo

/-- Lusin's theorem with a compact set. -/
theorem exists_compact_continuousOn {E L : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace L] [SecondCountableTopology L] [MeasurableSpace L] [OpensMeasurableSpace L] {μ : Measure E} [IsFiniteMeasure μ]
    {Φ : E → L} (hΦ : AEMeasurable Φ μ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : Set E, IsCompact K ∧ μ Kᶜ ≤ ε ∧ ContinuousOn Φ K := by
  classical
  obtain ⟨g, hg, hΦg⟩ := hΦ
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hΦg)
  have hb := isBasis_countableBasis L
  let A : countableBasis L → Set E := fun n => g ⁻¹' n.1
  have hA : ∀ n, MeasurableSet (A n) := fun n => hg (isOpen_of_mem_countableBasis n.2).measurableSet
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨e, he, hes⟩ := ENNReal.exists_pos_sum_of_countable' hε2 (countableBasis L)
  have he2 : ∀ n, e n / 2 ≠ 0 := fun n => (ENNReal.half_pos (he n).ne').ne'
  choose C hCA hC hCe using fun n => (hA n).exists_isCompact_sdiff_lt (measure_ne_top μ _) (he2 n)
  choose C' hCA' hC' hCe' using fun n => (hA n).compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) (he2 n)
  obtain ⟨K₀, hK₀, hKc, hKe⟩ := hNm.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε2
  refine ⟨K₀ ∩ ⋂ n, (C n ∪ C' n), hKc.inter_right (isClosed_iInter fun n => ((hC n).union (hC' n)).isClosed), ?_, ?_⟩
  · have hsub : (K₀ ∩ ⋂ n, (C n ∪ C' n))ᶜ ⊆ (N ∪ (Nᶜ \ K₀)) ∪ ⋃ n, ((A n \ C n) ∪ ((A n)ᶜ \ C' n)) := by
      intro x hx
      by_cases h0 : x ∈ K₀
      · right
        have : ¬ ∀ n, x ∈ C n ∪ C' n := fun h => hx ⟨h0, mem_iInter.2 h⟩
        push Not at this
        obtain ⟨n, hn⟩ := this
        refine mem_iUnion.2 ⟨n, ?_⟩
        by_cases hxA : x ∈ A n
        · exact Or.inl ⟨hxA, fun h => hn (Or.inl h)⟩
        · exact Or.inr ⟨hxA, fun h => hn (Or.inr h)⟩
      · left
        by_cases hxN : x ∈ N
        · exact Or.inl hxN
        · exact Or.inr ⟨hxN, h0⟩
    calc μ _ ≤ μ (N ∪ (Nᶜ \ K₀)) + μ (⋃ n, ((A n \ C n) ∪ ((A n)ᶜ \ C' n))) := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (0 + ε / 2) + ∑' n, e n := by
          refine add_le_add ((measure_union_le _ _).trans (add_le_add hN0.le hKe.le)) ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
          refine (measure_union_le _ _).trans ((add_le_add (hCe n).le (hCe' n).le).trans (ENNReal.add_halves _).le)
      _ ≤ ε / 2 + ε / 2 := by rw [zero_add]; exact add_le_add le_rfl hes.le
      _ = ε := ENNReal.add_halves _
  · have hgK : ∀ x ∈ K₀, Φ x = g x := fun x hx => by
      by_contra h
      exact hK₀ hx (hN h)
    refine ContinuousOn.congr (f := g) ?_ fun x hx => hgK x hx.1
    intro x hx
    refine (hb.nhds_hasBasis.tendsto_right_iff).2 fun O hO => ?_
    let n : countableBasis L := ⟨O, hO.1⟩
    have hxA : x ∈ A n := hO.2
    have hxC : x ∉ C' n := fun h => hCA' n h hxA
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hC' n).isClosed.isOpen_compl.mem_nhds hxC), self_mem_nhdsWithin] with y h1 h2
    exact hCA n ((mem_iInter.1 h2.2 n).resolve_right h1)

variable {ι L : Type*} [Countable ι] [TopologicalSpace L] [SecondCountableTopology L] [MeasurableSpace L] [OpensMeasurableSpace L]

/-- **The transfer lemma**. -/
theorem transfer {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {Φ : (ι → ℝ) → L} (hΦ : AEMeasurable Φ μ) {X Y : ∀ k, Ω k → ι → ℝ} (hX : ∀ k, AEMeasurable (X k) (P k)) (hY : ∀ k, AEMeasurable (Y k) (P k))
    (hXμ : ∀ k, (P k).map (X k) = μ) (hYμ : ∀ k, (P k).map (Y k) = μ)
    (hXY : ∀ i, ∀ ε : ℝ, 0 < ε → Tendsto (fun k => P k {ω | ε ≤ |X k ω i - Y k ω i|}) atTop (𝓝 0)) {U : Set (L × L)} (hU : U ∈ 𝓝ˢ (diagonal L)) :
    Tendsto (fun k => P k {ω | (Φ (X k ω), Φ (Y k ω)) ∉ U}) atTop (𝓝 0) := by
  classical
  obtain ⟨O, hO, hdO, hOU⟩ := mem_nhdsSet_iff_exists.1 hU
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h4 : 0 < ε / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨K, hK, hKμ, hKc⟩ := exists_compact_continuousOn hΦ h4
  -- the pairs in `K × K` with images off `O`
  let W : Set ((ι → ℝ) × (ι → ℝ)) := {p | p ∈ K ×ˢ K ∧ (Φ p.1, Φ p.2) ∉ O}
  have hW : IsCompact W := by
    have h1 : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) => (Φ p.1, Φ p.2)) (K ×ˢ K) :=
      (hKc.comp continuousOn_fst fun p hp => hp.1).prodMk (hKc.comp continuousOn_snd fun p hp => hp.2)
    exact (hK.prod hK).of_isClosed_subset (h1.preimage_isClosed_of_isClosed (hK.prod hK).isClosed hO.isClosed_compl) fun p hp => hp.1
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover (fun q : ι × ℕ => {p : (ι → ℝ) × (ι → ℝ) | 1 / ((q.2 : ℝ) + 1) < |p.1 q.1 - p.2 q.1|})
    (fun q => isOpen_lt continuous_const (((continuous_apply q.1).comp continuous_fst).sub ((continuous_apply q.1).comp continuous_snd)).abs)
    (fun p hp => by
      have hne : p.1 ≠ p.2 := fun h => hp.2 (hdO (by rw [h]; exact mem_diagonal _))
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hi))
      exact mem_iUnion.2 ⟨(i, n), hn⟩)
  have hsum : Tendsto (fun k => ∑ q ∈ t, P k {ω | 1 / ((q.2 : ℝ) + 1) ≤ |X k ω q.1 - Y k ω q.1|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum t fun q _ => hXY q.1 _ Nat.one_div_pos_of_nat
  have hoff : ∀ (Z : ∀ k, Ω k → ι → ℝ), (∀ k, AEMeasurable (Z k) (P k)) → (∀ k, (P k).map (Z k) = μ) → ∀ k, P k {ω | Z k ω ∉ K} ≤ ε / 2 / 2 := fun Z hZ hZμ k => by
    have := Measure.map_apply_of_aemeasurable (hZ k) hK.isClosed.measurableSet.compl
    rw [hZμ k] at this
    exact this.symm.trans_le hKμ
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsum (ε / 2) (ENNReal.half_pos hε.ne')] with k hk
  have hsub : {ω | (Φ (X k ω), Φ (Y k ω)) ∉ U} ⊆ ({ω | X k ω ∉ K} ∪ {ω | Y k ω ∉ K}) ∪ ⋃ q ∈ t, {ω | 1 / ((q.2 : ℝ) + 1) ≤ |X k ω q.1 - Y k ω q.1|} := by
    intro ω hω
    by_cases h1 : X k ω ∈ K
    · by_cases h2 : Y k ω ∈ K
      · right
        obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (ht (show (X k ω, Y k ω) ∈ W from ⟨⟨h1, h2⟩, fun h => hω (hOU h)⟩))
        have hq' : 1 / ((q.2 : ℝ) + 1) < |X k ω q.1 - Y k ω q.1| := hq'
        exact mem_iUnion₂.2 ⟨q, hq, hq'.le⟩
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  calc _ ≤ (ε / 2 / 2 + ε / 2 / 2) + ε / 2 := (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (hoff X hX hXμ k) (hoff Y hY hYμ k))) ((measure_biUnion_finset_le _ _).trans hk)))
    _ = ε := by rw [ENNReal.add_halves, ENNReal.add_halves]

/-- The transfer lemma for one space and one limit. -/
theorem transfer_inMeasure {L : Type*} [PseudoMetricSpace L] [SecondCountableTopology L] [CompactSpace L] [MeasurableSpace L] [OpensMeasurableSpace L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ι → ℝ} {Φ : (ι → ℝ) → L} (hΦ : AEMeasurable Φ (P.map Y))
    {X : ℕ → Ω → ι → ℝ} (hX : ∀ k, AEMeasurable (X k) P) (hY : AEMeasurable Y P) (hXY : ∀ k, P.map (X k) = P.map Y)
    (h : ∀ i, TendstoInMeasure P (fun k ω => X k ω i) atTop fun ω => Y ω i) :
    TendstoInMeasure P (fun k ω => Φ (X k ω)) atTop fun ω => Φ (Y ω) := by
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  have hU : {p : L × L | dist p.1 p.2 < ε} ∈ 𝓝ˢ (diagonal L) := (isOpen_lt continuous_dist continuous_const).mem_nhdsSet.2 fun p hp => by
    rw [mem_diagonal_iff] at hp
    simpa [hp] using hε
  refine (transfer hΦ hX (fun _ => hY) hXY (fun _ => rfl) (fun i ε hε => ?_) hU).congr fun k => ?_
  · simpa [Real.dist_eq] using tendstoInMeasure_iff_dist.1 (h i) ε hε
  · simp only [mem_ofPred_eq, not_lt]

end AllChargeCovariance.Clo
