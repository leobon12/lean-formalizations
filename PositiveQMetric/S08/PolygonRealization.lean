import PositiveQMetric.S06.PolygonalPresentation
import PositiveQMetric.S06.GraphPath
import PositiveQMetric.S08.CoreUnion
import HigherDimLFPP.Paths.Polygon

/-!
# Polygonal near-minimizers as exact §6 polygonal traces

SV-08.7 and SV-08.12, Proposition 8.2, paper text lines 1711–1719 (PDF p. 32): "Realize every used
good edge once by a polygonal fine near-minimizer with cost at most `2K_* 2^{-m} B_{N-m}`."

`exists_polygonal_realization`: if the constrained LFPP distance between two distinct points in an
open set `V` is below `c`, there is a finite polygonal trace (the exact §6 carrier) inside `V`,
connected, containing both points, whose literal Hausdorff mass for the weight `e^{ξ φ}` is at most
`c`. The polygon comes from the library's polygonal approximation; its segments are shown to lie in
the image of the polygonal path, and its union mass is bounded by its LFPP length.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Every edge segment of a polygonal path lies in the path's image of `[0,1]`. -/
theorem segPath_image_subset_polygonPath (p : ℕ → Space d) (N : ℕ) {i : ℕ} (hi : i < N) :
    segPath (p i) (p (i + 1)) '' Icc 0 1 ⊆ polygonPath p N '' Icc 0 1 := by
  induction N generalizing p i with
  | zero => omega
  | succ n ih =>
    rintro _ ⟨u, hu, rfl⟩
    rcases i with _ | k
    · refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      simp only [polygonPath]
      rw [concatPath_eqOn_left _ _ (show u / 2 ∈ Iic (1 / 2) by
        simp only [mem_Iic]; linarith [hu.2])]
      congr 1
      ring
    · have hk : k < n := by omega
      obtain ⟨v, hv, hpv⟩ := ih (fun j => p (j + 1)) hk ⟨u, hu, rfl⟩
      refine ⟨(v + 1) / 2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
      simp only [polygonPath]
      have h01 : segPath (p 0) (p 1) 1 = polygonPath (fun j => p (j + 1)) n 0 := by
        rw [segPath_one, (isPcwC1Path_polygonPath (fun j => p (j + 1)) n).source]
      rw [concatPath_eqOn_right h01 (show (v + 1) / 2 ∈ Ici (1 / 2) by
        simp only [mem_Ici]; linarith [hv.1])]
      simp only at hpv ⊢
      rw [show 2 * ((v + 1) / 2) - 1 = v by ring, hpv]

/-- The union of consecutive segments of a polygon is connected. -/
theorem isConnected_polygon_segments (p : ℕ → Space d) {N : ℕ} (hN : 0 < N) :
    IsConnected (⋃ i : Fin N, segment ℝ (p i) (p (i + 1))) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (⋃ i : Fin 1, segment ℝ (p i) (p (i + 1))) = segment ℝ (p 0) (p 1) := by
        ext x; simp [Fin.forall_fin_one]
      rw [this]
      exact (convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩
    · have heq : (⋃ i : Fin (n + 1), segment ℝ (p i) (p (i + 1))) =
          (⋃ i : Fin n, segment ℝ (p i) (p (i + 1))) ∪ segment ℝ (p n) (p (n + 1)) := by
        ext x
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          by_cases h : (i : ℕ) < n
          · exact Or.inl ⟨⟨i, h⟩, hi⟩
          · have : (i : ℕ) = n := by omega
            right; rwa [this] at hi
        · rintro (⟨i, hi⟩ | hi)
          · exact ⟨⟨i, by omega⟩, hi⟩
          · exact ⟨⟨n, by omega⟩, hi⟩
      rw [heq]
      refine IsConnected.union ⟨p n, ?_, left_mem_segment ℝ _ _⟩ (ih hn)
        ((convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩)
      exact mem_iUnion.mpr ⟨⟨n - 1, by omega⟩, by
        have : (n - 1 : ℕ) + 1 = n := by omega
        simp only [this]; exact right_mem_segment ℝ _ _⟩

/-- **Polygonal near-minimizer.** A strict upper bound `c` on the constrained LFPP distance between
distinct points of an open set is realized by a connected exact polygonal trace in the set, through
both points, with weighted Hausdorff mass at most `c`. -/
theorem exists_polygonal_realization {ξ : ℝ} {φ : C(Space d, ℝ)} {V : Set (Space d)}
    (hV : IsOpen V) {x y : Space d} (hxy : x ≠ y) (hj : PcwJoined V x y) {c : ℝ}
    (hc : lfppDistOn ξ φ V x y < c) :
    ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧ IsConnected A.trace ∧ x ∈ A.trace ∧
      y ∈ A.trace ∧
      A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤ ENNReal.ofReal c := by
  obtain ⟨γ, hγ, hγV, hlen⟩ := exists_lfppLength_lt hj hc
  obtain ⟨N, p, hN, hp0, hpN, -, hpV, hplen⟩ := exists_polygonPath_le (S := univ) (ζ := ξ) dense_univ hV
    φ.continuous hγ hγV (η := (c - lfppLength ξ φ γ) / 2) (by linarith)
  have hsegV : ∀ i : Fin N, segment ℝ (p i) (p (i + 1)) ⊆ V := by
    intro i z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨v, hv, hpv⟩ := segPath_image_subset_polygonPath p N i.2 ⟨u, hu, rfl⟩
    rw [← segPath_eq_lineMap]
    rw [← hpv]
    exact hpV hv
  have hconn := isConnected_polygon_segments p hN
  have hnon : ∃ i : Fin N, p i ≠ p (i + 1) := by
    by_contra hall
    push Not at hall
    have : ∀ k ≤ N, p k = p 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [← ihk (by omega)]
        exact (hall ⟨k, by omega⟩).symm
    exact hxy (by rw [← hp0, ← hpN, this N le_rfl])
  obtain ⟨A, hA⟩ := exists_polygonalTrace_eq_iUnion_segment (fun i : Fin N => p i)
    (fun i : Fin N => p (i + 1)) hconn hnon
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; exact iUnion_subset hsegV
  · rw [hA]; exact hconn
  · rw [hA, ← hp0]
    exact mem_iUnion.mpr ⟨⟨0, hN⟩, left_mem_segment ℝ _ _⟩
  · rw [hA, ← hpN]
    refine mem_iUnion.mpr ⟨⟨N - 1, by omega⟩, ?_⟩
    have : (N - 1 : ℕ) + 1 = N := by omega
    simp only [this]
    exact right_mem_segment ℝ _ _
  · have hmeas : Measurable φ := φ.continuous.measurable
    calc A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z)))
        = ∫⁻ z in ⋃ i : Fin N, segment ℝ (p i) (p (i + 1)),
            ENNReal.ofReal (Real.exp (ξ * φ z)) ∂(Measure.hausdorffMeasure 1) := by
          rw [PolygonalTrace.mass, hA]
      _ ≤ ∑ i : Fin N, ∫⁻ z in segment ℝ (p i) (p (i + 1)),
            ENNReal.ofReal (Real.exp (ξ * φ z)) ∂(Measure.hausdorffMeasure 1) := by
          simpa only [tsum_fintype] using
            lintegral_iUnion_le (μ := Measure.hausdorffMeasure 1)
              (fun i : Fin N => segment ℝ (p i) (p (i + 1))) _
      _ = ∑ i : Fin N, weightedLength ξ φ (segPath (p i) (p (i + 1))) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (lfppLen_segPath_eq_hausdorff ξ hmeas _ _).symm
      _ = ∑ i : Fin N, ENNReal.ofReal (lfppLength ξ φ (segPath (p i) (p (i + 1)))) := by
          apply Finset.sum_congr rfl
          intro i _
          exact HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous (isPcwC1Path_segPath _ _)
      _ = ENNReal.ofReal (∑ i : Fin N, lfppLength ξ φ (segPath (p i) (p (i + 1)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          exact lfppLength_nonneg ξ φ _
      _ = ENNReal.ofReal (lfppLength ξ φ (polygonPath p N)) := by
          rw [lfppLength_polygonPath φ.continuous p N, Finset.sum_range]
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Vertex-recorded realizations (SV-08.12 countable coding) -/

/-- Every edge endpoint of the presentation `A` lies in `Q`. With `Q` countable this is the
countable coding of finite polygonal graphs used in SV-08.12. -/
def PolygonalTrace.VertsIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : PolygonalTrace E) (Q : Set E) : Prop :=
  ∀ i, A.start i ∈ Q ∧ A.finish i ∈ Q

namespace PolygonalTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem VertsIn.mono {A : PolygonalTrace E} {Q Q' : Set E} (h : A.VertsIn Q) (hQ : Q ⊆ Q') :
    A.VertsIn Q' := fun i => ⟨hQ (h i).1, hQ (h i).2⟩

theorem vertsIn_empty (Q : Set E) : (s08Empty : PolygonalTrace E).VertsIn Q := fun i => Fin.elim0 i

theorem VertsIn.append {A B : PolygonalTrace E} {Q : Set E} (hA : A.VertsIn Q)
    (hB : B.VertsIn Q) : (A.append B).VertsIn Q := by
  have key : ∀ k : Fin (A.edgeCount + B.edgeCount),
      Fin.addCases (motive := fun _ => E) A.start B.start k ∈ Q ∧
        Fin.addCases (motive := fun _ => E) A.finish B.finish k ∈ Q := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.addCases_left, Fin.addCases_left]; exact hA j
    · rw [Fin.addCases_right, Fin.addCases_right]; exact hB j
  exact fun i => key i

theorem vertsIn_unionList {Q : Set E} :
    ∀ l : List (PolygonalTrace E), (∀ A ∈ l, A.VertsIn Q) → (unionList l).VertsIn Q
  | [], _ => vertsIn_empty Q
  | A :: l, h => (h A List.mem_cons_self).append
      (vertsIn_unionList l fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem vertsIn_unionFinset {X : Type*} {Q : Set E} (S : Finset X) (T : X → PolygonalTrace E)
    (h : ∀ x ∈ S, (T x).VertsIn Q) : (unionFinset S T).VertsIn Q := by
  apply vertsIn_unionList
  intro A hA
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
  exact h x (Finset.mem_toList.mp hx)

end PolygonalTrace

/-- `exists_polygonalTrace_eq_iUnion_segment` with the edge endpoints recorded. -/
theorem exists_polygonalTrace_eq_iUnion_segment_verts {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a b : ι → E) (hconn : IsConnected (⋃ i, segment ℝ (a i) (b i)))
    (hnonconstant : ∃ i, a i ≠ b i) :
    ∃ A : PolygonalTrace E, A.trace = ⋃ i, segment ℝ (a i) (b i) ∧
      ∀ j, ∃ i, A.start j = a i ∧ A.finish j = b i := by
  classical
  let F : Finset (E × E) := (Finset.univ.filter (fun i => a i ≠ b i)).image
    (fun i => (a i, b i))
  have hF : ∀ e ∈ F, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hi).2
  refine ⟨SegmentRefinement.ofEdges F hF, ?_, fun j => ?_⟩
  · rw [SegmentRefinement.ofEdges_trace,
      iUnion_segment_eq_nondegenerate a b hconn hnonconstant]
    ext x
    constructor
    · intro hx
      obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact mem_iUnion.mpr ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, hx⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      apply mem_iUnion₂.mpr
      refine ⟨(a i.val, b i.val), Finset.mem_image.mpr ⟨i.val, ?_, rfl⟩, hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
  · have h := SegmentRefinement.ofEdges_pair_mem F hF j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact ⟨i, (congrArg Prod.fst hi).symm, (congrArg Prod.snd hi).symm⟩

/-- **SV-08.12, rational realization.** As `exists_polygonal_realization`, and every edge endpoint
of the realization is one of the two given points or a point with rational coordinates. -/
theorem exists_polygonal_realization_rat {ξ : ℝ} {φ : C(Space d, ℝ)} {V : Set (Space d)}
    (hV : IsOpen V) {x y : Space d} (hxy : x ≠ y) (hj : PcwJoined V x y) {c : ℝ}
    (hc : lfppDistOn ξ φ V x y < c) :
    ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧ IsConnected A.trace ∧ x ∈ A.trace ∧
      y ∈ A.trace ∧
      A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤ ENNReal.ofReal c ∧
      A.VertsIn (insert x (insert y (range HigherDimLFPP.ratPt))) := by
  obtain ⟨γ, hγ, hγV, hlen⟩ := exists_lfppLength_lt hj hc
  obtain ⟨N, p, hN, hp0, hpN, hpS, hpV, hplen⟩ := exists_polygonPath_le
    (S := range HigherDimLFPP.ratPt) (ζ := ξ) HigherDimLFPP.dense_range_ratPt hV
    φ.continuous hγ hγV (η := (c - lfppLength ξ φ γ) / 2) (by linarith)
  have hsegV : ∀ i : Fin N, segment ℝ (p i) (p (i + 1)) ⊆ V := by
    intro i z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨v, hv, hpv⟩ := segPath_image_subset_polygonPath p N i.2 ⟨u, hu, rfl⟩
    rw [← segPath_eq_lineMap]
    rw [← hpv]
    exact hpV hv
  have hconn := isConnected_polygon_segments p hN
  have hnon : ∃ i : Fin N, p i ≠ p (i + 1) := by
    by_contra hall
    push Not at hall
    have : ∀ k ≤ N, p k = p 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [← ihk (by omega)]
        exact (hall ⟨k, by omega⟩).symm
    exact hxy (by rw [← hp0, ← hpN, this N le_rfl])
  obtain ⟨A, hA, hAv⟩ := exists_polygonalTrace_eq_iUnion_segment_verts (fun i : Fin N => p i)
    (fun i : Fin N => p (i + 1)) hconn hnon
  have hpQ : ∀ k ≤ N, p k ∈ insert x (insert y (range HigherDimLFPP.ratPt)) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl hp0
    · rcases lt_or_eq_of_le hk with hkN | rfl
      · exact Or.inr (Or.inr (hpS k hk0 hkN))
      · exact Or.inr (Or.inl hpN)
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; exact iUnion_subset hsegV
  · rw [hA]; exact hconn
  · rw [hA, ← hp0]
    exact mem_iUnion.mpr ⟨⟨0, hN⟩, left_mem_segment ℝ _ _⟩
  · rw [hA, ← hpN]
    refine mem_iUnion.mpr ⟨⟨N - 1, by omega⟩, ?_⟩
    have : (N - 1 : ℕ) + 1 = N := by omega
    simp only [this]
    exact right_mem_segment ℝ _ _
  · have hmeas : Measurable φ := φ.continuous.measurable
    calc A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z)))
        = ∫⁻ z in ⋃ i : Fin N, segment ℝ (p i) (p (i + 1)),
            ENNReal.ofReal (Real.exp (ξ * φ z)) ∂(Measure.hausdorffMeasure 1) := by
          rw [PolygonalTrace.mass, hA]
      _ ≤ ∑ i : Fin N, ∫⁻ z in segment ℝ (p i) (p (i + 1)),
            ENNReal.ofReal (Real.exp (ξ * φ z)) ∂(Measure.hausdorffMeasure 1) := by
          simpa only [tsum_fintype] using
            lintegral_iUnion_le (μ := Measure.hausdorffMeasure 1)
              (fun i : Fin N => segment ℝ (p i) (p (i + 1))) _
      _ = ∑ i : Fin N, weightedLength ξ φ (segPath (p i) (p (i + 1))) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (lfppLen_segPath_eq_hausdorff ξ hmeas _ _).symm
      _ = ∑ i : Fin N, ENNReal.ofReal (lfppLength ξ φ (segPath (p i) (p (i + 1)))) := by
          apply Finset.sum_congr rfl
          intro i _
          exact HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous (isPcwC1Path_segPath _ _)
      _ = ENNReal.ofReal (∑ i : Fin N, lfppLength ξ φ (segPath (p i) (p (i + 1)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          exact lfppLength_nonneg ξ φ _
      _ = ENNReal.ofReal (lfppLength ξ φ (polygonPath p N)) := by
          rw [lfppLength_polygonPath φ.continuous p N, Finset.sum_range]
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (by linarith)
  · intro j
    obtain ⟨i, h1, h2⟩ := hAv j
    exact ⟨h1 ▸ hpQ i i.2.le, h2 ▸ hpQ (i + 1) (by omega)⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_polygonal_realization
#print axioms PositiveQMetric.exists_polygonal_realization_rat
