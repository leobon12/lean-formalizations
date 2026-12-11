import ParameterizedWalk.Tiling.Exhaustion
import BouRabeeGwynne.Section3CylinderVolume
import Mathlib.Analysis.Convex.Measure

/-!
# The discrete Poincaré inequality

Blueprint W2 Lemma 3.E, Corollary 3.F, Proposition 3.6, Corollaries 3.7 and 3.8 (paper §3.3), for arbitrary (possibly
infinite) sets `A` of vertices (request Q6(3)).

Instead of the coordinate projection `π_j : ℝ^d → ℝ^{d-1}` we use BRG's `hyperplaneProjection e_j`, with values in
the hyperplane `e_j^⊥` of `Euc d`, and `μHE[d-1]` on it. The energy is in `ℝ≥0∞`, as half the sum over ordered pairs,
in agreement with `discreteEnergy`. All diameters are extended diameters `Metric.ediam`.
-/

open scoped BigOperators ENNReal NNReal MeasureTheory Topology
open MeasureTheory Filter

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {d : ℕ}

/-- `𝒟(g, Ē[A]) = ∑_{e ∈ Ē[A]} a(e) |∇g(e)|²`, in `ℝ≥0∞`, as half the sum over ordered pairs. -/
noncomputable def edgeEnergy (T : OrthogonalTiling d) (A : Set T.V) (g : T.V → ℝ) : ℝ≥0∞ :=
  (∑' p : T.V × T.V, {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator
    (fun p => ENNReal.ofReal (T.conductanceReal p.1 p.2 * (g p.2 - g p.1) ^ 2)) p) / 2

/-- `H^{d-1}(X) = 0` for the Euclidean-normalized Hausdorff measure (blueprint Lemma 3.A(c)). -/
theorem euclideanHausdorff_singularSet_eq_zero {T : OrthogonalTiling d} (hd : 2 ≤ d)
    (hz : ZeroPerimeterAtInfinity T) : μHE[d - 1] (singularSet T) = 0 := by
  rw [Measure.euclideanHausdorffMeasure_def]
  simp [hausdorffMeasure_singularSet_eq_zero T hd hz]

/-- A cell inside the open set `D` of a tiling with `T.domain = D \ X` and zero perimeter at `∞` is essentially
covered (this covers the cells of `\overline{V[U]}`, by `cell_subset_of_mem_closedCellsMeeting`). -/
theorem essentiallyCovered_of_zeroPerimeter {T : OrthogonalTiling d} (hd : 2 ≤ d)
    (hz : ZeroPerimeterAtInfinity T) {D : Set (Euc d)} (hD : IsOpen D)
    (hdom : T.domain = D \ singularSet T) {v : T.V} (hv : (T.cell v).carrier ⊆ D) :
    EssentiallyCovered T v :=
  essentiallyCovered_of_singularSet_null hD hdom (euclideanHausdorff_singularSet_eq_zero hd hz) hv

/-- The same for a tiling of a sequence as in Setup 1.4. -/
theorem IsTilingSequenceFor.essentiallyCovered {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)}
    (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hD : IsOpen D) {n : ℕ} {v : (G n).V}
    (hv : ((G n).cell v).carrier ⊆ D) : EssentiallyCovered (G n) v :=
  essentiallyCovered_of_zeroPerimeter hd (hG.covers n).2 hD (hG.domain_eq n) hv

/-- One step of the Cauchy–Schwarz inequality along a path, (3.32). -/
private lemma cauchySchwarz_step {x x' c S L : ℝ} (hc : 0 < c) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (h : x' ^ 2 ≤ S * L) : (x + x') ^ 2 ≤ (x ^ 2 / c + S) * (c + L) := by
  set s := x ^ 2 / c with hs
  have hs0 : 0 ≤ s := by positivity
  have hsc : x ^ 2 = s * c := by rw [hs]; field_simp
  have hkey : (2 * (x * x')) ^ 2 ≤ (s * L + S * c) ^ 2 := by
    have h1 : (x * x') ^ 2 ≤ s * c * (S * L) := by
      rw [mul_pow, hsc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    nlinarith [sq_nonneg (s * L - S * c)]
  have h2 := abs_le_of_sq_le_sq hkey (by positivity)
  have h3 : (x + x') ^ 2 = x ^ 2 + 2 * (x * x') + x' ^ 2 := by ring
  rw [h3, hsc]
  nlinarith [(le_abs_self (2 * (x * x'))).trans h2]

section Column

variable {n : ℕ} {T : OrthogonalTiling (n + 1)}

/-- The edges in `Ē[A]`, oriented upward in the direction `e_i`. -/
def upEdge (T : OrthogonalTiling (n + 1)) (A : Set T.V) (i : Fin (n + 1)) : Set (T.V × T.V) :=
  {p | touchingEdge T A p.1 p.2 ∧ 0 < (T.pos p.2 - T.pos p.1) i}

/-- The sum on the right side of (3.A2): `∑_e |∇g(e)|² / |⟨e_i, v - w⟩| f_e(y)`. -/
noncomputable def columnEnergy (T : OrthogonalTiling (n + 1)) (A : Set T.V) (g : T.V → ℝ)
    (i : Fin (n + 1)) (y : Euc (n + 1)) : ℝ≥0∞ :=
  ∑' p : T.V × T.V, (upEdge T A i).indicator
    (fun p => (hyperplaneProjection (coordinateAxis i) '' T.facet p.1 p.2).indicator
      (fun _ => ENNReal.ofReal ((g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i)) y) p

theorem measurable_columnEnergy (A : Set T.V) (g : T.V → ℝ) (i : Fin (n + 1)) :
    Measurable (columnEnergy T A g i) := by
  have := countable_vertices T
  refine Measurable.tsum fun p => ?_
  by_cases hp : p ∈ upEdge T A i
  · simp only [Set.indicator_of_mem hp]
    exact measurable_const.indicator
      (T.projected_facet_compact (coordinateAxis i) p.1 p.2).measurableSet
  · simp only [Set.indicator_of_notMem hp]
    exact measurable_const

/-- The columns which are good for `A` in the direction `e_i`: Lemma 3.E holds for them. -/
structure IsGoodColumn (T : OrthogonalTiling (n + 1)) (A : Set T.V) (i : Fin (n + 1)) (y : Euc (n + 1)) :
    Prop where
  finite : {w | y ∈ (T.cell w).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)}.Finite
  covered : ∀ v ∈ A, y ∉ hyperplaneProjection (coordinateAxis i) ''
    ((T.cell v).carrier \ interior T.domain)
  contact : ∀ v ∈ A, ∀ w, w ≠ v → y ∈ hyperplaneProjection (coordinateAxis i) '' T.facet v w →
    T.adj v w ∧ inner ℝ (T.pos w - T.pos v) (coordinateAxis i) ≠ 0

/-- Blueprint Lemma 3.E: almost every column is good. -/
theorem ae_isGoodColumn (hd : 2 ≤ n + 1) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hz : ZeroPerimeterAtInfinity T) {A : Set T.V} (hA : ∀ v ∈ A, EssentiallyCovered T v)
    (i : Fin (n + 1)) : ∀ᵐ y ∂μHE[n], IsGoodColumn T A i y := by
  have := countable_vertices T
  have hX := euclideanHausdorff_singularSet_eq_zero hd hz
  have h1 : ∀ᵐ y ∂μHE[n], y ∉ hyperplaneProjection (coordinateAxis i) '' singularSet T := by
    apply measure_eq_zero_iff_ae_notMem.mp
    exact le_antisymm ((lipschitzOne_euclideanHausdorffMeasure_image_le
      (hyperplaneProjection_lipschitz _) _).trans_eq hX) zero_le
  have h2 : ∀ᵐ y ∂μHE[n], ∀ v : T.V, v ∈ A →
      (y ∉ hyperplaneProjection (coordinateAxis i) '' ((T.cell v).carrier \ interior T.domain)) ∧
      ∀ w, w ≠ v → y ∈ hyperplaneProjection (coordinateAxis i) '' T.facet v w →
        T.adj v w ∧ inner ℝ (T.pos w - T.pos v) (coordinateAxis i) ≠ 0 := by
    refine ae_all_iff.mpr fun v => ?_
    by_cases hv : v ∈ A
    · filter_upwards [ae_good_column (by omega) _ (coordinateAxis_ne_zero i) (hA v hv)] with y hy _
      exact hy
    · exact Eventually.of_forall fun _ h => (hv h).elim
  filter_upwards [h1, h2] with y hy1 hy2
  refine ⟨?_, fun v hv => (hy2 v hv).1, fun v hv => (hy2 v hv).2⟩
  -- the line meets finitely many cells
  let K : Set (Euc (n + 1)) := closure (⋃ v, (T.cell v).carrier) ∩
    hyperplaneProjection (coordinateAxis i) ⁻¹' {y}
  have hK : IsCompact K := hb.isCompact_closure.inter_right
    (isClosed_singleton.preimage (hyperplaneProjection _).continuous)
  have hKX : Disjoint K (singularSet T) :=
    Set.disjoint_left.mpr fun x hx hxX => hy1 ⟨x, hxX, hx.2⟩
  refine (finite_cellsMeeting_of_isCompact T hK hKX).subset fun w hw => ?_
  have hz' := (T.cell w).mem_line_iff (coordinateAxis_ne_zero i) y
    ((T.cell w).upperFiber (coordinateAxis i) (coordinateAxis_ne_zero i) y)
  have hzw : (T.cell w).upperEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y ∈
      (T.cell w).carrier := hz'.mpr ⟨hw.2.1, hw.2.2, le_rfl⟩
  exact ⟨_, hzw, subset_closure (Set.mem_iUnion.mpr ⟨w, hzw⟩),
    (T.cell w).project_upperEndpoint _ hw⟩

/-- Blueprint Lemma 3.E(d): on a good column, a cell of `A` is followed by an adjacent cell, strictly higher. -/
theorem IsGoodColumn.exists_next {A : Set T.V} {i : Fin (n + 1)} {y : Euc (n + 1)}
    (hy : IsGoodColumn T A i y) (hd : 1 ≤ n + 1) {v : T.V} (hvA : v ∈ A)
    (hv : y ∈ (T.cell v).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)) :
    ∃ w, T.adj v w ∧ 0 < (T.pos w - T.pos v) i ∧
      y ∈ hyperplaneProjection (coordinateAxis i) '' T.facet v w ∧
      y ∈ (T.cell w).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i) ∧
      (T.cell v).upperFiber (coordinateAxis i) (coordinateAxis_ne_zero i) y <
        (T.cell w).upperFiber (coordinateAxis i) (coordinateAxis_ne_zero i) y := by
  set e := coordinateAxis (n := n) i with he'
  have he : e ≠ 0 := coordinateAxis_ne_zero i
  have hzv : (T.cell v).upperEndpoint e he y ∈ (T.cell v).carrier :=
    ((T.cell v).mem_line_iff he y _).mpr ⟨hv.2.1, hv.2.2, le_rfl⟩
  have hzD : (T.cell v).upperEndpoint e he y ∈ interior T.domain := by
    by_contra hn
    exact hy.covered v hvA ⟨_, ⟨hzv, hn⟩, (T.cell v).project_upperEndpoint he hv⟩
  obtain ⟨w, hwv, hz, hyw, hgreater⟩ :=
    T.toTilingData.exists_touching_upperFiber_gt e he v hv hzD
  have hyp : y ∈ hyperplaneProjection e '' T.facet v w :=
    ⟨_, hz, (T.cell v).project_upperEndpoint he hv⟩
  obtain ⟨hadj, hne⟩ := hy.contact v hvA w hwv hyp
  have huzw : (T.cell w).upperEndpoint e he y ∈ (T.cell w).carrier :=
    ((T.cell w).mem_line_iff he y _).mpr ⟨hyw.2.1, hyw.2.2, le_rfl⟩
  have hn := (T.facet_normal_separation hd hadj hz).2.1 _ huzw
  have hdiff : (T.cell w).upperEndpoint e he y - (T.cell v).upperEndpoint e he y =
      ((T.cell w).upperFiber e he y - (T.cell v).upperFiber e he y) • e := by
    simp only [ConvexPolytope.upperEndpoint, sub_smul]
    abel
  rw [hdiff, inner_smul_right] at hn
  have hnonneg := (mul_nonneg_iff_of_pos_left (sub_pos.mpr hgreater)).mp hn
  have hpos := lt_of_le_of_ne hnonneg hne.symm
  rw [he', inner_coordinateAxis_right] at hpos
  exact ⟨w, hadj, hpos, hyp, hyw, hgreater⟩

/-- (3.32): on a good column, a vertex of `A` is joined by an increasing chain to a vertex of `∂A`. The chain is
recorded through its finite set of edges. -/
theorem IsGoodColumn.exists_chain {A : Set T.V} {i : Fin (n + 1)} {y : Euc (n + 1)}
    (hy : IsGoodColumn T A i y) (hd : 1 ≤ n + 1) (g : T.V → ℝ) {v : T.V} (hvA : v ∈ A)
    (hv : y ∈ (T.cell v).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)) :
    ∃ (E : Finset (T.V × T.V)) (a u : T.V), a ∈ A ∧ T.adj a u ∧ u ∉ A ∧
      (∀ p ∈ E, p ∈ upEdge T A i ∧ y ∈ hyperplaneProjection (coordinateAxis i) '' T.facet p.1 p.2 ∧
        (T.cell v).upperFiber (coordinateAxis i) (coordinateAxis_ne_zero i) y ≤
          (T.cell p.1).upperFiber (coordinateAxis i) (coordinateAxis_ne_zero i) y) ∧
      ∑ p ∈ E, (T.pos p.2 - T.pos p.1) i = (T.pos u - T.pos v) i ∧
      (g v - g u) ^ 2 ≤ (∑ p ∈ E, (g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i) *
        ∑ p ∈ E, (T.pos p.2 - T.pos p.1) i := by
  classical
  set e := coordinateAxis (n := n) i with he'
  have he : e ≠ 0 := coordinateAxis_ne_zero i
  let C := hy.finite.toFinset
  let fib : T.V → ℝ := fun w => (T.cell w).upperFiber e he y
  let N : T.V → ℕ := fun w => (C.filter fun w' => fib w < fib w').card
  induction hN : N v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    obtain ⟨w, hadj, hpos, hyp, hyw, hgt⟩ := hy.exists_next hd hvA hv
    have hsum_nonneg : (0 : ℝ) ≤ (g w - g v) ^ 2 / (T.pos w - T.pos v) i := by positivity
    by_cases hwA : w ∈ A
    · have hlt : N w < m := by
        rw [← hN]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
        · have hx' := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx'.1, hgt.trans hx'.2⟩
        · have hw' : w ∈ C := hy.finite.mem_toFinset.mpr hyw
          have := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hw', hgt⟩))
          exact lt_irrefl _ this.2
      obtain ⟨E, a, u, ha, hau, hu, hE, hsum, hcs⟩ := ih (N w) hlt hwA hyw rfl
      have hnot : (v, w) ∉ E := fun hmem => by
        have h3 := (hE _ hmem).2.2
        exact absurd h3 (not_le.mpr hgt)
      refine ⟨insert (v, w) E, a, u, ha, hau, hu, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨⟨⟨hadj, Or.inl hvA⟩, hpos⟩, hyp, le_rfl⟩
        · obtain ⟨h1, h2, h3⟩ := hE p hp
          exact ⟨h1, h2, hgt.le.trans h3⟩
      · rw [Finset.sum_insert hnot, hsum, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
        ring
      · rw [Finset.sum_insert hnot, Finset.sum_insert hnot]
        have hS : 0 ≤ ∑ p ∈ E, (g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i :=
          Finset.sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (hE p hp).1.2.le
        have hL : 0 ≤ ∑ p ∈ E, (T.pos p.2 - T.pos p.1) i :=
          Finset.sum_nonneg fun p hp => (hE p hp).1.2.le
        have hstep := cauchySchwarz_step (x := g w - g v) (x' := g u - g w) hpos hS hL
          (by simpa [sq, sub_mul, mul_sub] using (by nlinarith [hcs] :
            (g u - g w) ^ 2 ≤ (∑ p ∈ E, (g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i) *
              ∑ p ∈ E, (T.pos p.2 - T.pos p.1) i))
        have heq : (g v - g u) ^ 2 = (g w - g v + (g u - g w)) ^ 2 := by ring
        simpa [heq] using hstep
    · refine ⟨{(v, w)}, v, w, hvA, hadj, hwA, ?_, by simp, ?_⟩
      · intro p hp
        obtain rfl := Finset.mem_singleton.mp hp
        exact ⟨⟨⟨hadj, Or.inl hvA⟩, hpos⟩, hyp, le_rfl⟩
      · simp only [Finset.sum_singleton]
        rw [div_mul_cancel₀ _ hpos.ne']
        exact le_of_eq (by ring)

/-- The integrand of (3.27): `y ↦ sup(g(v)² : v ∈ V_y)`, in `ℝ≥0∞` (`0` if `V_y` is empty). -/
noncomputable def columnSup (T : OrthogonalTiling (n + 1)) (A : Set T.V) (g : T.V → ℝ)
    (i : Fin (n + 1)) (y : Euc (n + 1)) : ℝ≥0∞ :=
  ⨆ v : A, ((T.cell v).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)).indicator
    (fun _ => ENNReal.ofReal (g v ^ 2)) y

/-- Blueprint Prop 3.6: the integrand is measurable (a countable supremum of Borel functions). -/
theorem measurable_columnSup (A : Set T.V) (g : T.V → ℝ) (i : Fin (n + 1)) :
    Measurable (columnSup T A g i) := by
  have := countable_vertices T
  refine Measurable.iSup fun v => measurable_const.indicator ?_
  exact ((T.cell v).isCompact_projectedBase _).measurableSet

theorem pos_mem_starRegion {A : Set T.V} {v : T.V} (hv : v ∈ A) : T.pos v ∈ starRegion T A :=
  Set.mem_iUnion₂.mpr ⟨v, hv, Or.inl (interior_subset (T.pos_mem_interior v))⟩

theorem pos_mem_starRegion_of_adj {A : Set T.V} {a u : T.V} (ha : a ∈ A) (hau : T.adj a u) :
    T.pos u ∈ starRegion T A :=
  Set.mem_iUnion₂.mpr ⟨a, ha, Or.inr (Set.mem_iUnion₂.mpr
    ⟨u, hau, Or.inr (T.toTilingData.pos_mem_cellPyramid u a)⟩)⟩

/-- (3.A2): on a good column, `sup_{V_y} g² ≤ diam(Q_A) ∑_e |∇g(e)|² / |⟨e_i, v - w⟩| f_e(y)`. -/
theorem IsGoodColumn.columnSup_le {A : Set T.V} {i : Fin (n + 1)} {y : Euc (n + 1)}
    (hy : IsGoodColumn T A i y) (hd : 1 ≤ n + 1) {g : T.V → ℝ}
    (hzero : ∀ u ∈ T.vertexBoundary A, g u = 0) :
    columnSup T A g i y ≤ Metric.ediam (starRegion T A) * columnEnergy T A g i y := by
  refine iSup_le fun v => ?_
  by_cases hv : y ∈ (T.cell v).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)
  swap
  · rw [Set.indicator_of_notMem hv]
    exact zero_le
  rw [Set.indicator_of_mem hv]
  obtain ⟨E, a, u, ha, hau, hu, hE, hsum, hcs⟩ := hy.exists_chain hd g v.2 hv
  have hgu : g u = 0 := hzero u ⟨hu, a, ha, hau⟩
  rw [hgu, sub_zero, hsum] at hcs
  rw [mul_comm ((∑ p ∈ E, (g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i)), ] at hcs
  have hL : 0 ≤ (T.pos u - T.pos v) i := by
    rw [← hsum]
    exact Finset.sum_nonneg fun p hp => (hE p hp).1.2.le
  have hS : ∀ p ∈ E, 0 ≤ (g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i :=
    fun p hp => div_nonneg (sq_nonneg _) (hE p hp).1.2.le
  refine (ENNReal.ofReal_le_ofReal hcs).trans ?_
  rw [ENNReal.ofReal_mul hL]
  gcongr
  · have hle : (T.pos u - T.pos v) i ≤ ‖T.pos u - T.pos v‖ :=
      (le_abs_self _).trans (by simpa using PiLp.norm_apply_le (T.pos u - T.pos v) i)
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [← dist_eq_norm, ← edist_dist]
    exact Metric.edist_le_ediam_of_mem (pos_mem_starRegion_of_adj ha hau) (pos_mem_starRegion v.2)
  · rw [ENNReal.ofReal_sum_of_nonneg hS]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (ENNReal.sum_le_tsum E)
    rw [Set.indicator_of_mem (hE p hp).1, Set.indicator_of_mem (hE p hp).2.1]

/-- (3.34): `Vol_{d-1}(π_j(H_e)) = |⟨e_j, (v-w)/‖v-w‖⟩| Vol_{d-1}(H_e)`. -/
theorem measure_projected_facet (i : Fin (n + 1)) {v w : T.V} (hvw : T.adj v w)
    (hn : 0 < (T.pos w - T.pos v) i) :
    μHE[n] (hyperplaneProjection (coordinateAxis i) '' T.facet v w) =
      ENNReal.ofReal ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) * T.facetVolume v w := by
  have h := T.integral_upper_contact_eq_projection i hvw hn (fun _ => 1)
  simp only [mul_one, setIntegral_const, smul_eq_mul] at h
  have hne : μHE[n] (hyperplaneProjection (coordinateAxis i) '' T.facet v w) ≠ ⊤ :=
    T.projected_facet_measure_ne_top (coordinateAxis i) hvw
  have hnorm : 0 ≤ (T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖ := by positivity
  refine (ENNReal.toReal_eq_toReal_iff' hne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (T.toTilingData.facetVolume_ne_top hvw))).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnorm, mul_comm]
  change _ = (μHE[n] (T.facet v w)).toReal * _
  simpa [Measure.real] using h.symm

/-- (3.35), in ordered pairs: the integral of the column energy over the hyperplane is at most the energy. -/
theorem lintegral_columnEnergy_le (A : Set T.V) (g : T.V → ℝ) (i : Fin (n + 1)) :
    ∫⁻ y, columnEnergy T A g i y ∂μHE[n] ≤ edgeEnergy T A g := by
  have := countable_vertices T
  let F : T.V × T.V → ℝ≥0∞ := fun p => ENNReal.ofReal (T.conductanceReal p.1 p.2 * (g p.2 - g p.1) ^ 2)
  have hint : ∫⁻ y, columnEnergy T A g i y ∂μHE[n] = ∑' p, (upEdge T A i).indicator F p := by
    unfold columnEnergy
    rw [lintegral_tsum]
    · refine tsum_congr fun p => ?_
      by_cases hp : p ∈ upEdge T A i
      · simp only [Set.indicator_of_mem hp]
        rw [lintegral_indicator_const
          (T.projected_facet_compact (coordinateAxis i) p.1 p.2).measurableSet,
          measure_projected_facet i hp.1.1 hp.2, ← mul_assoc, ← ENNReal.ofReal_mul (by
            have := hp.2
            positivity)]
        have hne : (T.pos p.2 - T.pos p.1) i ≠ 0 := hp.2.ne'
        have hnorm : ‖T.pos p.2 - T.pos p.1‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr (T.toTilingData.pos_injective.ne hp.1.1.1.symm))
        simp only [F]
        have hpos := hp.2
        have hA : 0 ≤ (g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i *
            ((T.pos p.2 - T.pos p.1) i / ‖T.pos p.2 - T.pos p.1‖) := by positivity
        rw [T.conductanceReal_of_adj hp.1.1]
        calc
          _ = ENNReal.ofReal ((g p.2 - g p.1) ^ 2 / (T.pos p.2 - T.pos p.1) i *
                ((T.pos p.2 - T.pos p.1) i / ‖T.pos p.2 - T.pos p.1‖)) *
              ENNReal.ofReal (T.facetVolume p.1 p.2).toReal := by
            rw [ENNReal.ofReal_toReal (T.toTilingData.facetVolume_ne_top hp.1.1)]
          _ = _ := by
            rw [← ENNReal.ofReal_mul hA]
            congr 1
            field_simp
      · simp only [Set.indicator_of_notMem hp, lintegral_zero]
    · intro p
      by_cases hp : p ∈ upEdge T A i
      · simp only [Set.indicator_of_mem hp]
        exact (measurable_const.indicator
          (T.projected_facet_compact (coordinateAxis i) p.1 p.2).measurableSet).aemeasurable
      · simp only [Set.indicator_of_notMem hp]
        exact aemeasurable_const
  rw [hint, edgeEnergy, ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  have hswap : ∑' p : T.V × T.V, (upEdge T A i).indicator F p.swap =
      ∑' p, (upEdge T A i).indicator F p :=
    (Equiv.prodComm T.V T.V).tsum_eq (fun p => (upEdge T A i).indicator F p)
  have hFswap : ∀ p : T.V × T.V, F p.swap = F p := by
    intro p
    simp only [F, Prod.fst_swap, Prod.snd_swap, T.conductanceReal_symm p.2 p.1]
    congr 2
    ring
  calc
    _ = ∑' p, (upEdge T A i).indicator F p +
        ∑' p : T.V × T.V, (upEdge T A i).indicator F p.swap := by
      rw [hswap, mul_two]
    _ = ∑' p : T.V × T.V, ((upEdge T A i).indicator F p + (upEdge T A i).indicator F p.swap) :=
      ENNReal.tsum_add.symm
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      by_cases h1 : p ∈ upEdge T A i
      · have h2 : p.swap ∉ upEdge T A i := fun h => by
          have h3 := h.2
          have h4 := h1.2
          simp only [Prod.fst_swap, Prod.snd_swap, PiLp.sub_apply] at h3 h4
          linarith
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero,
          Set.indicator_of_mem (show p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from h1.1)]
      · rw [Set.indicator_of_notMem h1, zero_add]
        by_cases h2 : p.swap ∈ upEdge T A i
        · have hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} :=
            ⟨T.adj_symm h2.1.1, h2.1.2.symm⟩
          rw [Set.indicator_of_mem h2, Set.indicator_of_mem hp, hFswap]
        · rw [Set.indicator_of_notMem h2]
          exact zero_le

/-- **Blueprint Proposition 3.6, (3.27)**: `∫ sup_{V_y} g² dy ≤ diam(Q_A) 𝒟(g, Ē[A])`, for an arbitrary set `A` of
essentially covered cells and `g = 0` on `∂A`. -/
theorem lintegral_columnSup_le (hd : 2 ≤ n + 1)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    {A : Set T.V} (hA : ∀ v ∈ A, EssentiallyCovered T v) {g : T.V → ℝ}
    (hzero : ∀ u ∈ T.vertexBoundary A, g u = 0) (i : Fin (n + 1)) :
    ∫⁻ y, columnSup T A g i y ∂μHE[n] ≤ Metric.ediam (starRegion T A) * edgeEnergy T A g := by
  calc
    _ ≤ ∫⁻ y, Metric.ediam (starRegion T A) * columnEnergy T A g i y ∂μHE[n] := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_isGoodColumn hd hb hz hA i] with y hy
      exact hy.columnSup_le (by omega) hzero
    _ = _ := lintegral_const_mul _ (measurable_columnEnergy A g i)
    _ ≤ _ := by
      gcongr
      exact lintegral_columnEnergy_le A g i

/-- A bounded set has fibres of length at most its diameter in the direction `e_i`: the integral over `P` of a
function of the projection is at most `diam(P)` times the integral on the hyperplane. -/
theorem lintegral_comp_projection_le {P : Set (Euc (n + 1))} (hP : Bornology.IsBounded P)
    (i : Fin (n + 1)) {S : Euc (n + 1) → ℝ≥0∞} (hS : Measurable S) :
    ∫⁻ x in P, S (hyperplaneProjection (coordinateAxis i) x) ≤
      Metric.ediam P * ∫⁻ y, S y ∂μHE[n] := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  set e := coordinateAxis (n := n) i with he'
  have he : e ≠ 0 := coordinateAxis_ne_zero i
  let C : Set ℝ := (fun x : Euc (n + 1) => x i) '' P
  have hCne : C.Nonempty := hne.image _
  have hdist : ∀ x ∈ P, ∀ x' ∈ P, x i - x' i ≤ Metric.diam P := by
    intro x hx x' hx'
    have h1 : x i - x' i ≤ ‖x - x'‖ :=
      (le_abs_self _).trans (by simpa using PiLp.norm_apply_le (x - x') i)
    rw [← dist_eq_norm] at h1
    exact h1.trans (Metric.dist_le_diam_of_mem hP hx hx')
  have hCbelow : BddBelow C := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀ i - Metric.diam P, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hdist x₀ hx₀ x hx
    simp only
    linarith
  have hCabove : BddAbove C := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀ i + Metric.diam P, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hdist x hx x₀ hx₀
    simp only
    linarith
  let a := sInf C
  let b := sSup C
  have hab : b - a ≤ Metric.diam P := by
    have h : b ≤ a + Metric.diam P := by
      refine csSup_le hCne ?_
      rintro _ ⟨x, hx, rfl⟩
      have h2 : x i - Metric.diam P ≤ a := by
        refine le_csInf hCne ?_
        rintro _ ⟨x', hx', rfl⟩
        have := hdist x hx x' hx'
        simp only
        linarith
      simp only
      linarith
    linarith
  have hle : Measure.map (hyperplaneProjection e) (volume.restrict P) ≤
      Metric.ediam P • (μHE[n] : Measure (Euc (n + 1))) := by
    refine Measure.le_iff.mpr fun Y hY => ?_
    rw [Measure.map_apply (hyperplaneProjection e).continuous.measurable hY,
      Measure.restrict_apply ((hyperplaneProjection e).continuous.measurable hY)]
    let Y' : Set (Euc (n + 1)) := Y ∩ {y | inner ℝ e y = 0}
    have hY'm : MeasurableSet Y' :=
      hY.inter (isClosed_eq (by fun_prop) continuous_const).measurableSet
    have hsub : hyperplaneProjection e ⁻¹' Y ∩ P ⊆ orthogonalCylinder e a b Y' := by
      rintro x ⟨hxY, hxP⟩
      refine ⟨⟨hxY, inner_hyperplaneProjection he x⟩, ?_⟩
      have hval : inner ℝ e x / inner ℝ e e = x i := by
        have h1 : inner ℝ e e = 1 := by
          rw [real_inner_self_eq_norm_sq, he', norm_coordinateAxis]; norm_num
        rw [h1, div_one, real_inner_comm, he', inner_coordinateAxis_right]
      rw [hval]
      exact ⟨csInf_le hCbelow ⟨x, hxP, rfl⟩, le_csSup hCabove ⟨x, hxP, rfl⟩⟩
    have hcyl := orthogonalCylinder_volume e he a b hY'm (fun y hy => hy.2)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hcyl
    calc
      _ ≤ volume (orthogonalCylinder e a b Y') := measure_mono hsub
      _ = _ := hcyl
      _ ≤ Metric.ediam P * μHE[n] Y := by
        have h1 : ‖e‖ₑ = 1 := by
          rw [← ofReal_norm, he', norm_coordinateAxis]; simp
        rw [h1, one_mul]
        refine mul_le_mul' (ENNReal.ofReal_le_of_le_toReal hab) (measure_mono Set.inter_subset_left)
      _ = _ := by simp [Measure.smul_apply]
  calc
    _ = ∫⁻ y, S y ∂(Measure.map (hyperplaneProjection e) (volume.restrict P)) :=
      (lintegral_map hS (hyperplaneProjection e).continuous.measurable).symm
    _ ≤ ∫⁻ y, S y ∂(Metric.ediam P • (μHE[n] : Measure (Euc (n + 1)))) := lintegral_mono' hle le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

private lemma bounded_iUnion_cell_of_subset (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (A : Set T.V) : Bornology.IsBounded (⋃ v ∈ A, (T.cell v).carrier) :=
  hb.subset (Set.iUnion₂_subset fun v _ => Set.subset_iUnion (fun v => (T.cell v).carrier) v)

private lemma iUnion_cell_subset_starRegion (A : Set T.V) :
    (⋃ v ∈ A, (T.cell v).carrier) ⊆ starRegion T A :=
  Set.iUnion₂_mono fun _ _ => Set.subset_union_left

/-- Corollary 3.7 in the direction `e_i`. -/
private lemma tsum_sq_mul_volume_le_succ (hd : 2 ≤ n + 1)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    {A : Set T.V} (hA : ∀ v ∈ A, EssentiallyCovered T v) {g : T.V → ℝ}
    (hzero : ∀ u ∈ T.vertexBoundary A, g u = 0) (i : Fin (n + 1)) :
    ∑' v, A.indicator (fun v => ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier) v ≤
      Metric.ediam (starRegion T A) ^ 2 * edgeEnergy T A g := by
  classical
  have := countable_vertices T
  let J : T.V → Set (Euc (n + 1)) := fun v => if v ∈ A then interior (T.cell v).carrier else ∅
  have hJm (v : T.V) : MeasurableSet (J v) := by
    by_cases hv : v ∈ A <;> simp [J, hv, isOpen_interior.measurableSet]
  let PA : Set (Euc (n + 1)) := ⋃ v ∈ A, (T.cell v).carrier
  have hPAm : MeasurableSet PA :=
    MeasurableSet.biUnion (Set.to_countable A) fun v _ => (T.cell v).compact.measurableSet
  have hS := measurable_columnSup (T := T) A g i
  have hterm (v : T.V) : A.indicator (fun v => ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier) v =
      ∫⁻ x, (J v).indicator (fun _ => ENNReal.ofReal (g v ^ 2)) x := by
    rw [lintegral_indicator_const (hJm v)]
    by_cases hv : v ∈ A
    · have hvol : volume (interior (T.cell v).carrier) = volume (T.cell v).carrier :=
        measure_congr (interior_ae_eq_of_null_frontier (Convex.addHaar_frontier volume (T.cell v).convex))
      simp [J, hv, hvol]
    · simp [J, hv]
  have hpoint (x : Euc (n + 1)) :
      ∑' v, (J v).indicator (fun _ => ENNReal.ofReal (g v ^ 2)) x ≤
        PA.indicator (fun x => columnSup T A g i (hyperplaneProjection (coordinateAxis i) x)) x := by
    by_cases hx : ∃ v, x ∈ J v
    · obtain ⟨v, hv⟩ := hx
      have hvA : v ∈ A := by
        by_contra hn
        simp [J, hn] at hv
      have hvI : x ∈ interior (T.cell v).carrier := by simpa [J, hvA] using hv
      have hsingle : ∀ w, w ≠ v → (J w).indicator (fun _ => ENNReal.ofReal (g w ^ 2)) x = 0 := by
        intro w hw
        refine Set.indicator_of_notMem (fun hwJ => ?_) _
        have hwA : w ∈ A := by
          by_contra hn
          simp [J, hn] at hwJ
        have hwI : x ∈ interior (T.cell w).carrier := by simpa [J, hwA] using hwJ
        exact Set.disjoint_left.mp (T.interiors_pairwise_disjoint hw) hwI hvI
      rw [tsum_eq_single v hsingle, Set.indicator_of_mem hv]
      have hxP : x ∈ (T.cell v).carrier := interior_subset hvI
      rw [Set.indicator_of_mem (show x ∈ PA from Set.mem_iUnion₂.mpr ⟨v, hvA, hxP⟩)]
      have hmem : hyperplaneProjection (coordinateAxis i) x ∈
          (T.cell v).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i) := by
        rw [(T.cell v).projectedBase_eq_image]
        exact ⟨x, hxP, rfl⟩
      refine le_trans ?_ (le_iSup _ (⟨v, hvA⟩ : A))
      rw [Set.indicator_of_mem hmem]
    · push Not at hx
      rw [ENNReal.tsum_eq_zero.mpr fun v => Set.indicator_of_notMem (hx v) _]
      exact zero_le
  calc
    _ = ∑' v, ∫⁻ x, (J v).indicator (fun _ => ENNReal.ofReal (g v ^ 2)) x := tsum_congr hterm
    _ = ∫⁻ x, ∑' v, (J v).indicator (fun _ => ENNReal.ofReal (g v ^ 2)) x :=
      (lintegral_tsum fun v => (measurable_const.indicator (hJm v)).aemeasurable).symm
    _ ≤ ∫⁻ x, PA.indicator (fun x => columnSup T A g i (hyperplaneProjection (coordinateAxis i) x)) x :=
      lintegral_mono hpoint
    _ = ∫⁻ x in PA, columnSup T A g i (hyperplaneProjection (coordinateAxis i) x) :=
      lintegral_indicator hPAm _
    _ ≤ Metric.ediam PA * ∫⁻ y, columnSup T A g i y ∂μHE[n] :=
      lintegral_comp_projection_le (bounded_iUnion_cell_of_subset hb A) i hS
    _ ≤ Metric.ediam (starRegion T A) *
        (Metric.ediam (starRegion T A) * edgeEnergy T A g) :=
      mul_le_mul' (Metric.ediam_mono (iUnion_cell_subset_starRegion A))
        (lintegral_columnSup_le hd hb hz hA hzero i)
    _ = _ := by rw [sq, mul_assoc]

/-- Corollary 3.F in the direction `e_i`. -/
private lemma vertexBoundary_nonempty_succ (hd : 2 ≤ n + 1)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    {A : Set T.V} (hAne : A.Nonempty) (hA : ∀ v ∈ A, EssentiallyCovered T v) (i : Fin (n + 1)) :
    (T.vertexBoundary A).Nonempty := by
  classical
  obtain ⟨v, hv⟩ := hAne
  let B := (T.cell v).projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)
  have hBm : MeasurableSet B := ((T.cell v).isCompact_projectedBase _).measurableSet
  have hB : μHE[n] B ≠ 0 := by
    intro h0
    have hle := lintegral_comp_projection_le (P := (T.cell v).carrier) (T.cell v).compact.isBounded i
      (S := B.indicator 1) (measurable_one.indicator hBm)
    have hpos : 0 < volume (T.cell v).carrier :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume (T.cell v).interior_nonempty)
        (measure_mono interior_subset)
    have hset : ∫⁻ x in (T.cell v).carrier,
        B.indicator (1 : Euc (n + 1) → ℝ≥0∞) (hyperplaneProjection (coordinateAxis i) x) =
          volume (T.cell v).carrier := by
      rw [← setLIntegral_one]
      refine setLIntegral_congr_fun (T.cell v).compact.measurableSet fun x hx => ?_
      have hmem : hyperplaneProjection (coordinateAxis i) x ∈ B := by
        change _ ∈ (T.cell v).projectedBase _ _
        rw [(T.cell v).projectedBase_eq_image]
        exact ⟨x, hx, rfl⟩
      simp [Set.indicator_of_mem hmem]
    rw [hset, lintegral_indicator_one hBm, h0, mul_zero] at hle
    exact absurd hpos (not_lt.mpr hle)
  have hfreq : ∃ᵐ y ∂μHE[n], y ∈ B := frequently_ae_mem_iff.mpr hB
  obtain ⟨y, hyB, hy⟩ := (hfreq.and_eventually (ae_isGoodColumn hd hb hz hA i)).exists
  obtain ⟨_, a, u, ha, hau, hu, -⟩ := hy.exists_chain (by omega) (fun _ => 0) hv hyB
  exact ⟨u, hu, a, ha, hau⟩

end Column

section Corollaries

variable {T : OrthogonalTiling d}

/-- **Paper Cor 3.7; blueprint W2 Corollary 3.7, (3.36)**: the discrete Poincaré inequality
`‖g‖²_{L²(P_A)} ≤ diam(Q_A)² 𝒟(g, A)` for an arbitrary set `A` of essentially covered cells (in particular, for
every `A ⊆ V[U]` under (3.1)) and `g = 0` on `∂A`. -/
theorem tsum_sq_mul_volume_le (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    {A : Set T.V} (hA : ∀ v ∈ A, EssentiallyCovered T v) {g : T.V → ℝ}
    (hzero : ∀ u ∈ T.vertexBoundary A, g u = 0) :
    ∑' v, A.indicator (fun v => ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier) v ≤
      Metric.ediam (starRegion T A) ^ 2 * edgeEnergy T A g := by
  cases d with
  | zero => omega
  | succ n => exact tsum_sq_mul_volume_le_succ hd hb hz hA hzero 0

/-- **Blueprint W2 Corollary 3.F**: a nonempty set `A` of essentially covered cells has `∂A ≠ ∅`. -/
theorem vertexBoundary_nonempty (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    {A : Set T.V} (hAne : A.Nonempty) (hA : ∀ v ∈ A, EssentiallyCovered T v) :
    (T.vertexBoundary A).Nonempty := by
  cases d with
  | zero => omega
  | succ n => exact vertexBoundary_nonempty_succ hd hb hz hAne hA 0

/-- The subgraph induced by `A`. -/
def inducedGraph (T : OrthogonalTiling d) (A : Set T.V) : SimpleGraph A where
  Adj a b := T.adj a b
  symm := ⟨fun _ _ h => T.adj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The vertex set of a connected component of the subgraph induced by `A`. -/
def componentSet {A : Set T.V} (C : (inducedGraph T A).ConnectedComponent) : Set T.V :=
  Subtype.val '' C.supp

/-- (3.37) `D_A = sup_L diam(Q_L)`, over the connected components `L` of the subgraph induced by `A`. -/
noncomputable def componentDiam (T : OrthogonalTiling d) (A : Set T.V) : ℝ≥0∞ :=
  ⨆ C : (inducedGraph T A).ConnectedComponent, Metric.ediam (starRegion T (componentSet C))

/-- **Paper Cor 3.8; blueprint W2 Corollary 3.8, (3.38)**: `‖g‖²_{L²(P_A)} ≤ D_A² 𝒟(g, Ē[A])` for an arbitrary set `A`
of essentially covered cells and `g = 0` on `∂A` (the blueprint's hypothesis `g = 0` on `\overline{V[U]} \ A` implies
this). -/
theorem tsum_sq_mul_volume_le_componentDiam (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    {A : Set T.V} (hA : ∀ v ∈ A, EssentiallyCovered T v) {g : T.V → ℝ}
    (hzero : ∀ u ∈ T.vertexBoundary A, g u = 0) :
    ∑' v, A.indicator (fun v => ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier) v ≤
      componentDiam T A ^ 2 * edgeEnergy T A g := by
  classical
  let K := (inducedGraph T A).ConnectedComponent
  let t : T.V → ℝ≥0∞ := fun v => ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier
  have hmemL {C : K} {v : T.V} (hv : v ∈ componentSet C) :
      ∃ h : v ∈ A, (inducedGraph T A).connectedComponentMk ⟨v, h⟩ = C := by
    obtain ⟨a, ha, rfl⟩ := hv
    exact ⟨a.2, ha⟩
  have hLA {C : K} : componentSet C ⊆ A := fun v hv => (hmemL hv).1
  -- each component satisfies the hypotheses of Corollary 3.7
  have hcomp (C : K) := tsum_sq_mul_volume_le hd hb hz (A := componentSet C) (g := g)
    (fun v hv => hA v (hLA hv)) (by
      rintro u ⟨hu, a, ha, hau⟩
      refine hzero u ⟨fun huA => hu ?_, a, hLA ha, hau⟩
      obtain ⟨haA, hC⟩ := hmemL ha
      refine ⟨⟨u, huA⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hC]
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (T.adj_symm hau)))
  -- the vertices of `A` are the disjoint union of the components
  have hsplit (v : T.V) : A.indicator t v = ∑' C : K, (componentSet C).indicator t v := by
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv]
      let C₀ : K := (inducedGraph T A).connectedComponentMk ⟨v, hv⟩
      have hv₀ : v ∈ componentSet C₀ := ⟨⟨v, hv⟩, rfl, rfl⟩
      rw [tsum_eq_single C₀, Set.indicator_of_mem hv₀]
      intro C hC
      refine Set.indicator_of_notMem (fun hvC => hC ?_) _
      obtain ⟨_, h⟩ := hmemL hvC
      exact h.symm
    · rw [Set.indicator_of_notMem hv]
      exact (ENNReal.tsum_eq_zero.mpr fun C =>
        Set.indicator_of_notMem (fun hvC => hv (hLA hvC)) _).symm
  -- the edge sets of distinct components are disjoint
  let F : T.V × T.V → ℝ≥0∞ := fun p => ENNReal.ofReal (T.conductanceReal p.1 p.2 * (g p.2 - g p.1) ^ 2)
  have hedge (p : T.V × T.V) :
      ∑' C : K, {p : T.V × T.V | touchingEdge T (componentSet C) p.1 p.2}.indicator F p ≤
        {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator F p := by
    by_cases hp : ∃ C : K, p ∈ {p : T.V × T.V | touchingEdge T (componentSet C) p.1 p.2}
    · obtain ⟨C, hC⟩ := hp
      have hpA : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} :=
        ⟨hC.1, hC.2.imp (fun h => hLA h) (fun h => hLA h)⟩
      rw [Set.indicator_of_mem hpA, tsum_eq_single C, Set.indicator_of_mem hC]
      intro C' hC'
      refine Set.indicator_of_notMem (fun hmem => hC' ?_) _
      have hadj := hC.1
      have hsame : ∀ {D D' : K} {a b : T.V}, a ∈ componentSet D → b ∈ componentSet D' →
          T.adj a b → D = D' := by
        intro D D' a b ha hb hab
        obtain ⟨ha', rfl⟩ := hmemL ha
        obtain ⟨hb', rfl⟩ := hmemL hb
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hab)
      have huniq : ∀ {D D' : K} {a : T.V}, a ∈ componentSet D → a ∈ componentSet D' → D = D' := by
        intro D D' a ha hb
        obtain ⟨_, rfl⟩ := hmemL ha
        obtain ⟨_, rfl⟩ := hmemL hb
        rfl
      rcases hmem.2 with h1 | h1 <;> rcases hC.2 with h2 | h2
      · exact huniq h1 h2
      · exact hsame h1 h2 hadj
      · exact (hsame h2 h1 hadj).symm
      · exact huniq h1 h2
    · push Not at hp
      rw [ENNReal.tsum_eq_zero.mpr fun C => Set.indicator_of_notMem (hp C) _]
      exact zero_le
  have hedge' : ∑' C : K, edgeEnergy T (componentSet C) g ≤ edgeEnergy T A g := by
    simp only [edgeEnergy, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    gcongr
    rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_le_tsum hedge
  calc
    _ = ∑' v, ∑' C : K, (componentSet C).indicator t v := tsum_congr hsplit
    _ = ∑' C : K, ∑' v, (componentSet C).indicator t v := ENNReal.tsum_comm
    _ ≤ ∑' C : K, Metric.ediam (starRegion T (componentSet C)) ^ 2 * edgeEnergy T (componentSet C) g :=
      ENNReal.tsum_le_tsum hcomp
    _ ≤ ∑' C : K, componentDiam T A ^ 2 * edgeEnergy T (componentSet C) g := by
      refine ENNReal.tsum_le_tsum fun C => ?_
      gcongr
      exact le_iSup (fun C : K => Metric.ediam (starRegion T (componentSet C))) C
    _ = componentDiam T A ^ 2 * ∑' C : K, edgeEnergy T (componentSet C) g := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr

end Corollaries

end ParameterizedWalk.CellGeometry
