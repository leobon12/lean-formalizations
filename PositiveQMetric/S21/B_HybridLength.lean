import PositiveQMetric.S19.B_20
import PositiveQMetric.S17.Comparison

/-!
# SV-21.12 / SV-21.16 support: the canonical length of a hybrid curve is at most its ledger

Theorem 13.46, paper pp. 96–97, text lines 5088–5106 (restoration ledger) and 5116–5124
(active-universe surgery), using the chronological hybrid of the paragraph after Lemma 13.37
(paper pp. 88–89, text lines 4683–4697; formalized in `S19/B_20.lean`).

The hybrid ledger `C · (retained original time) + (retained inserted canonical cost)` is a
bookkeeping quantity. For the endpoint comparisons of SV-21.12 and SV-21.16 one needs that it
dominates the **actual** canonical length of the final hybrid curve, and that this curve is a
genuine canonical curve (continuous for `E`), so that it is admissible in the constrained
infimum `E[K](K₁,K₂)`. Both follow here from one local estimate:

* `s21B_hybrid_len_le_measure`: for `0 ≤ s ≤ t ≤ T`, `E.len γ s t ≤ ν [s,t]`, where
  `ν = C · originalTime + canonicalCost` is the (finite, non-atomic) ledger measure, provided
  retained original pieces satisfy `E.len ≤ C · time` (`horig`);
* `s21B_hybrid_isCurve`: the hybrid curve is `E`-continuous on `[0,T]`;
* `s21B_hybrid_len_le_ledger`: `E.len γ 0 T ≤ ledger C`.

The proof splits `[s,t]` at the finitely many endpoints of the deleted intervals and of the
insertion domains: between consecutive breakpoints the time lies in a single retained piece
(`s21B_Icc_subset_retainedTimes`). No inserted curve needs finite competitor length.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

/-- The endpoints of a finite list of deleted time intervals. -/
def s21BListPts (L : List (ℝ × ℝ)) : List ℝ := L.flatMap (fun J => [J.1, J.2])

theorem s21B_mem_listPts {L : List (ℝ × ℝ)} {J : ℝ × ℝ} (hJ : J ∈ L) :
    J.1 ∈ s21BListPts L ∧ J.2 ∈ s21BListPts L :=
  ⟨List.mem_flatMap.mpr ⟨J, hJ, by simp⟩, List.mem_flatMap.mpr ⟨J, hJ, by simp⟩⟩

/-- Interval constancy of a retained time domain: if no endpoint of the domain lies in
`(s,t)` and one interior time `m` is retained, the whole closed interval `[s,t]` is
retained. -/
theorem s21B_Icc_subset_retainedTimes {a b s t m : ℝ} {L : List (ℝ × ℝ)}
    (hm : m ∈ retainedTimes a b L) (hsm : s < m) (hmt : m < t)
    (ha : a ∉ Ioo s t) (hb : b ∉ Ioo s t)
    (hL : ∀ x ∈ s21BListPts L, x ∉ Ioo s t) :
    Icc s t ⊆ retainedTimes a b L := by
  intro x hx
  obtain ⟨⟨ham, hmb⟩, hmL⟩ := hm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra hxa
    push Not at hxa
    exact ha ⟨lt_of_le_of_lt hx.1 hxa, lt_of_le_of_lt ham hmt⟩
  · by_contra hxb
    push Not at hxb
    exact hb ⟨lt_of_lt_of_le hsm hmb, lt_of_lt_of_le hxb hx.2⟩
  · intro hxU
    obtain ⟨J, hJ, h1, h2⟩ : ∃ J ∈ L, J.1 < x ∧ x < J.2 := by
      simpa only [mem_iUnion, mem_Ioo, exists_prop] using hxU
    obtain ⟨hJ1, hJ2⟩ := s21B_mem_listPts hJ
    by_cases hmJ : m ≤ J.1
    · exact hL _ hJ1 ⟨lt_of_lt_of_le hsm hmJ, lt_of_lt_of_le h1 hx.2⟩
    · push Not at hmJ
      have hJm : J.2 ≤ m := by
        by_contra h'
        push Not at h'
        exact hmL (mem_iUnion₂.mpr ⟨J, hJ, hmJ, h'⟩)
      exact hL _ hJ2 ⟨lt_of_le_of_lt hx.1 h2, lt_of_le_of_lt hJm hmt⟩

variable {X : Type*} [TopologicalSpace X] {D E : ExtMetric X} {O : OriginalPath D}

/-- All breakpoints of a hybrid: `0`, `T`, the deleted original intervals, and the domain
endpoints and deletions of every insertion. -/
def s21BBreaks (h : HybridCurve O E) : List ℝ :=
  [0, O.duration] ++ s21BListPts h.original_deleted ++
    h.insertions.flatMap (fun p => [p.left, p.right] ++ s21BListPts p.deleted)

/-- Between consecutive breakpoints the hybrid time lies in one retained piece. -/
theorem s21B_piece_of_no_breaks (h : HybridCurve O E) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ O.duration) (hno : ∀ x ∈ s21BBreaks h, x ∉ Ioo s t) :
    Icc s t ⊆ retainedTimes 0 O.duration h.original_deleted ∨
      ∃ p ∈ h.insertions, Icc s t ⊆ p.live := by
  set m := (s + t) / 2 with hm
  have hsm : s < m := by rw [hm]; linarith
  have hmt : m < t := by rw [hm]; linarith
  have hmem : m ∈ Icc (0 : ℝ) O.duration := ⟨by linarith, by linarith⟩
  rcases h.covers m hmem with ho | ⟨p, hp, hl⟩
  · left
    refine s21B_Icc_subset_retainedTimes ho hsm hmt (hno _ (by simp [s21BBreaks]))
      (hno _ (by simp [s21BBreaks])) fun x hx => hno x ?_
    simp only [s21BBreaks, List.mem_append]
    exact Or.inl (Or.inr hx)
  · right
    refine ⟨p, hp, s21B_Icc_subset_retainedTimes hl hsm hmt (hno _ ?_) (hno _ ?_)
      fun x hx => hno x ?_⟩
    · simp only [s21BBreaks, List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
    · simp only [s21BBreaks, List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
    · simp only [s21BBreaks, List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ hx⟩)

/-- The ledger measure `ν = C · originalTime + canonicalCost` of a hybrid. -/
def s21BLedgerMeasure (h : HybridCurve O E) (C : ℝ) : Measure ℝ :=
  ENNReal.ofReal C • h.originalTime + h.canonicalCost

theorem s21BLedgerMeasure_apply (h : HybridCurve O E) (C : ℝ) (A : Set ℝ) :
    s21BLedgerMeasure h C A = ENNReal.ofReal C * h.originalTime A + h.canonicalCost A := by
  simp [s21BLedgerMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

theorem s21BLedgerMeasure_singleton (h : HybridCurve O E) (C : ℝ) (b : ℝ) :
    s21BLedgerMeasure h C {b} = 0 := by
  rw [s21BLedgerMeasure_apply, measure_singleton, measure_singleton, mul_zero, add_zero]

/-- Additivity of the non-atomic ledger measure over adjacent closed intervals. -/
theorem s21BLedgerMeasure_Icc_add (h : HybridCurve O E) (C : ℝ) {s b t : ℝ}
    (hsb : s ≤ b) (hbt : b ≤ t) :
    s21BLedgerMeasure h C (Icc s b) + s21BLedgerMeasure h C (Icc b t) =
      s21BLedgerMeasure h C (Icc s t) := by
  have hunion : Icc s b ∪ Icc b t = Icc s t := Icc_union_Icc_eq_Icc hsb hbt
  have hinter : Icc s b ∩ Icc b t = {b} := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2, -⟩
      exact le_antisymm h1 h2
    · rintro rfl
      exact ⟨⟨hsb, le_rfl⟩, le_rfl, hbt⟩
  have h := measure_union_add_inter (μ := s21BLedgerMeasure h C) (Icc s b) measurableSet_Icc
    (t := Icc b t)
  rw [hunion, hinter, s21BLedgerMeasure_singleton, add_zero] at h
  exact h.symm

theorem s21B_cost_le_insertionCost {ps : List (Insertion E)} {p : Insertion E}
    (hp : p ∈ ps) (A : Set ℝ) : p.cost A ≤ insertionCost ps A := by
  induction ps with
  | nil => simp at hp
  | cons r rs ih =>
      rw [insertionCost, Measure.add_apply]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact le_self_add
      · exact (ih hp').trans le_add_self

/-- Piece bound on a retained original interval. -/
theorem s21B_len_le_of_retained (h : HybridCurve O E) {C : ℝ} (hC : 0 ≤ C)
    (horig : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      Icc u v ⊆ retainedTimes 0 O.duration h.original_deleted →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ O.duration)
    (hsub : Icc s t ⊆ retainedTimes 0 O.duration h.original_deleted) :
    E.len h.curve s t ≤ s21BLedgerMeasure h C (Icc s t) := by
  have hcongr : E.len h.curve s t = E.len O.curve s t :=
    curveLength_congr (fun x hx => congrArg E.pt (h.original_eq (hsub hx)))
  have htime : h.originalTime (Icc s t) = ENNReal.ofReal (t - s) := by
    rw [HybridCurve.originalTime, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hsub, Real.volume_Icc]
  rw [hcongr, s21BLedgerMeasure_apply, htime, ← ENNReal.ofReal_mul hC]
  exact (horig s t hs hst ht hsub).trans le_self_add

/-- Piece bound on an interval inside the live domain of one insertion. -/
theorem s21B_len_le_of_live (h : HybridCurve O E) (C : ℝ) {p : Insertion E}
    (hp : p ∈ h.insertions) {s t : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ p.live) :
    E.len h.curve s t ≤ s21BLedgerMeasure h C (Icc s t) := by
  have hcongr : E.len h.curve s t = E.len p.curve s t :=
    curveLength_congr (fun x hx => congrArg E.pt (h.insertion_eq p hp (hsub hx)))
  have hs : s ∈ Icc p.left p.right := (hsub (left_mem_Icc.mpr hst)).1
  have ht : t ∈ Icc p.left p.right := (hsub (right_mem_Icc.mpr hst)).1
  have hcost : p.cost (Icc s t) = E.len p.curve s t := by
    rw [Insertion.cost, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
      arcMeasure_Icc E p.curve p.metric_curve p.finite_length hs.1 hst ht.2]
  rw [hcongr, ← hcost, s21BLedgerMeasure_apply]
  exact (s21B_cost_le_insertionCost hp _).trans le_add_self

/-- **The local hybrid length bound.** If retained original pieces cost at most `C` times
their original time in `E`, then on every `[s,t] ⊆ [0,T]` the actual canonical length of the
hybrid curve is at most the ledger measure of `[s,t]`. -/
theorem s21B_hybrid_len_le_measure (h : HybridCurve O E) {C : ℝ} (hC : 0 ≤ C)
    (horig : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      Icc u v ⊆ retainedTimes 0 O.duration h.original_deleted →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ O.duration) :
    E.len h.curve s t ≤ s21BLedgerMeasure h C (Icc s t) := by
  classical
  set B : Finset ℝ := (s21BBreaks h).toFinset with hB
  suffices key : ∀ n : ℕ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ O.duration →
      (B.filter (· ∈ Ioo s t)).card ≤ n →
      E.len h.curve s t ≤ s21BLedgerMeasure h C (Icc s t) from
    key _ s t hs hst ht le_rfl
  intro n
  induction n with
  | zero =>
    intro s t hs hst ht hcard
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    have hempty : ∀ x ∈ s21BBreaks h, x ∉ Ioo s t := by
      intro x hx hxI
      have : x ∈ B.filter (· ∈ Ioo s t) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hxI⟩
      have hpos := Finset.card_pos.mpr ⟨x, this⟩
      omega
    rcases s21B_piece_of_no_breaks h hs hlt ht hempty with ho | ⟨p, hp, hl⟩
    · exact s21B_len_le_of_retained h hC horig hs hst ht ho
    · exact s21B_len_le_of_live h C hp hst hl
  | succ n ih =>
    intro s t hs hst ht hcard
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    by_cases hex : ∃ b ∈ B, b ∈ Ioo s t
    · obtain ⟨b, hbB, hb⟩ := hex
      have hbmem : b ∈ B.filter (· ∈ Ioo s t) := Finset.mem_filter.mpr ⟨hbB, hb⟩
      have hleft : (B.filter (· ∈ Ioo s b)).card ≤ n := by
        have hsub : B.filter (· ∈ Ioo s b) ⊂ B.filter (· ∈ Ioo s t) := by
          refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.mpr ⟨b, hbmem, ?_⟩
          · obtain ⟨hxB, hx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxB, hx.1, hx.2.trans hb.2⟩
          · intro hbin
            exact lt_irrefl b (Finset.mem_filter.mp hbin).2.2
        have := Finset.card_lt_card hsub
        omega
      have hright : (B.filter (· ∈ Ioo b t)).card ≤ n := by
        have hsub : B.filter (· ∈ Ioo b t) ⊂ B.filter (· ∈ Ioo s t) := by
          refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.mpr ⟨b, hbmem, ?_⟩
          · obtain ⟨hxB, hx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxB, hb.1.trans hx.1, hx.2⟩
          · intro hbin
            exact lt_irrefl b (Finset.mem_filter.mp hbin).2.1
        have := Finset.card_lt_card hsub
        omega
      have h1 := ih s b hs hb.1.le (hb.2.le.trans ht) hleft
      have h2 := ih b t (hs.trans hb.1.le) hb.2.le ht hright
      rw [← E.len_add h.curve hb.1.le hb.2.le,
        ← s21BLedgerMeasure_Icc_add h C hb.1.le hb.2.le]
      exact add_le_add h1 h2
    · push Not at hex
      have hempty : ∀ x ∈ s21BBreaks h, x ∉ Ioo s t :=
        fun x hx => hex x (List.mem_toFinset.mpr hx)
      rcases s21B_piece_of_no_breaks h hs hlt ht hempty with ho | ⟨p, hp, hl⟩
      · exact s21B_len_le_of_retained h hC horig hs hst ht ho
      · exact s21B_len_le_of_live h C hp hst hl

/-- The ledger measure of a symmetric interval tends to zero (no atoms, finite mass). -/
theorem s21B_tendsto_ledgerMeasure_Icc (h : HybridCurve O E) (C : ℝ) (b : ℝ) :
    Tendsto (fun δ : ℝ => s21BLedgerMeasure h C (Icc (b - δ) (b + δ))) (𝓝 0) (𝓝 0) := by
  have h1 := tendsto_measure_Icc h.originalTime b
  have h2 := tendsto_measure_Icc h.canonicalCost b
  have h3 := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
  rw [mul_zero] at h3
  simpa only [s21BLedgerMeasure_apply, add_zero] using h3.add h2

/-- **The hybrid curve is a genuine canonical curve** on `[0,T]` (continuity for `E`),
under the retained-piece bound. -/
theorem s21B_hybrid_isCurve (h : HybridCurve O E) {C : ℝ} (hC : 0 ≤ C)
    (horig : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      Icc u v ⊆ retainedTimes 0 O.duration h.original_deleted →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u))) :
    E.IsCurve h.curve 0 O.duration := by
  refine ⟨O.duration_nonneg, fun t ht => ?_⟩
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  have hg : Tendsto (fun u : ℝ => s21BLedgerMeasure h C (Icc (t - |u - t|) (t + |u - t|)))
      (𝓝[Icc 0 O.duration] t) (𝓝 0) := by
    have habs : Tendsto (fun u : ℝ => |u - t|) (𝓝[Icc 0 O.duration] t) (𝓝 0) := by
      have : Tendsto (fun u : ℝ => |u - t|) (𝓝 t) (𝓝 (|t - t|)) :=
        ((continuous_id.sub continuous_const).abs).tendsto t
      rw [sub_self, abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (s21B_tendsto_ledgerMeasure_Icc h C t).comp habs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change E (h.curve u, h.curve t) ≤ _
  rcases le_total u t with hut | htu
  · have hb := s21B_hybrid_len_le_measure h hC horig hu.1 hut ht.2
    refine (E.le_len h.curve hut).trans (hb.trans (measure_mono ?_))
    apply Icc_subset_Icc
    · rw [abs_of_nonpos (by linarith)]; linarith
    · have := abs_nonneg (u - t); linarith
  · have hb := s21B_hybrid_len_le_measure h hC horig ht.1 htu hu.2
    rw [E.comm]
    refine (E.le_len h.curve htu).trans (hb.trans (measure_mono ?_))
    apply Icc_subset_Icc
    · have := abs_nonneg (u - t); linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

/-- **The hybrid ledger dominates the actual canonical length** of the hybrid curve. -/
theorem s21B_hybrid_len_le_ledger (h : HybridCurve O E) {C : ℝ} (hC : 0 ≤ C)
    (horig : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      Icc u v ⊆ retainedTimes 0 O.duration h.original_deleted →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u))) :
    E.len h.curve 0 O.duration ≤ ENNReal.ofReal (h.ledger C) := by
  have hb := s21B_hybrid_len_le_measure h hC horig le_rfl O.duration_nonneg le_rfl
  refine hb.trans ?_
  rw [s21BLedgerMeasure_apply, HybridCurve.ledger,
    ENNReal.ofReal_add (mul_nonneg hC ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact add_le_add (mul_le_mul' le_rfl (measure_mono (subset_univ _)))
    (measure_mono (subset_univ _))

/-- Retained original pieces of a **globally comparable** original path: if `E ≤ C D`
pointwise and the original path has unit `D`-speed, every retained piece costs at most
`C` times its time. (SV-21.16: the common path is a `D_h`-geodesic.) -/
theorem s21B_horig_of_comparison (h : HybridCurve O E) {C : ℝ} (hC : 0 ≤ C)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) :
    ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      Icc u v ⊆ retainedTimes 0 O.duration h.original_deleted →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)) := by
  intro u v hu huv hv _
  rw [ENNReal.ofReal_mul hC, ← O.arclength u v hu huv hv]
  exact ExtMetric.len_le_mul_of_dist_le hCE O.curve u v

end PositiveQMetric

#print axioms PositiveQMetric.s21B_Icc_subset_retainedTimes
#print axioms PositiveQMetric.s21B_hybrid_len_le_measure
#print axioms PositiveQMetric.s21B_hybrid_isCurve
#print axioms PositiveQMetric.s21B_hybrid_len_le_ledger
#print axioms PositiveQMetric.s21B_horig_of_comparison
