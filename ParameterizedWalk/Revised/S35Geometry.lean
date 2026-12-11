import ParameterizedWalk.Revised.S35Setting
import ParameterizedWalk.Revised.TilingConditions

/-!
# §3.3 of the revised paper: the geometric support of Lemma 3.4, Notation 3.5, Proposition 3.6, Corollaries 3.7, 3.8

Packet PW2-S35. Revised paper (7 Dec 2026), PDF pp. 19–21.

* `volume_sweep_eq_zero`: Lemma 3.4 (`H^{d-1}(X) = 0`, `v ≠ 0` ⟹ `Vol_d({x + t v}) = 0`), through BRG's
  `orthogonalCylinder_volume`;
* `cellUnion T A = P_A` (1.4); `firstCell`, `cellFunction`: Notation 3.5 (`g : A → ℝ` read on `P_A` through the first cell of a
  fixed enumeration containing the point); `lintegral_cellFunction`: `∫_{P_A} g² = ∑_{v ∈ A} g(v)² Vol_d(P_v)` (for every
  enumeration: the cells have disjoint interiors and null boundaries);
* `coordinateEmbedding j`: the inverse of `π_j` on the hyperplane `{x_j = 0}`; `map_coordinateEmbedding_le`: the image of
  Lebesgue measure of `ℝ^{d-1}` is at most `μHE[d-1]` (Proposition 3.6 integrates over `π_j(P_A) ⊆ ℝ^{d-1}`, the library over
  the hyperplane `e_j^⊥`);
* `isBounded_starRegion`, `ofReal_diam_starRegion`: `Q_A` is bounded and its diameter is the extended one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## Lemma 3.4 -/

/-- **Lemma 3.4**: if `H^{d-1}(X) = 0` and `v ≠ 0`, then `Vol_d({x + t v : x ∈ X, t ∈ ℝ}) = 0` (outer measure). -/
theorem volume_sweep_eq_zero {X : Set (Euc d)} (hX : μH[((d - 1 : ℕ) : ℝ)] X = 0) {v : Euc d} (hv : v ≠ 0) :
    volume {y : Euc d | ∃ x ∈ X, ∃ t : ℝ, y = x + t • v} = 0 := by
  set P := hyperplaneProjection v
  have hX' : μHE[d - 1] X = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hX, smul_zero]
  have hY0 : μHE[d - 1] (P '' X) = 0 :=
    le_antisymm ((lipschitzOne_euclideanHausdorffMeasure_image_le (hyperplaneProjection_lipschitz v) X).trans
      hX'.le) bot_le
  set Y : Set (Euc d) := toMeasurable μHE[d - 1] (P '' X) ∩ {y | ⟪v, y⟫ = 0} with hYdef
  have hYm : MeasurableSet Y :=
    (measurableSet_toMeasurable _ _).inter (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const).measurableSet
  have hY0' : μHE[d - 1] Y = 0 :=
    measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact hY0)
  have hcyl : ∀ k : ℕ, μHE[d] (orthogonalCylinder v (-k) k Y) = 0 := fun k => by
    rw [orthogonalCylinder_volume v hv _ _ hYm (fun y hy => hy.2), hY0', mul_zero]
  have hsub : {y : Euc d | ∃ x ∈ X, ∃ t : ℝ, y = x + t • v} ⊆ ⋃ k : ℕ, orthogonalCylinder v (-k) k Y := by
    rintro y ⟨x, hx, t, rfl⟩
    obtain ⟨k, hk⟩ := exists_nat_ge |⟪v, x + t • v⟫ / ⟪v, v⟫|
    refine mem_iUnion.2 ⟨k, ⟨?_, ?_⟩, ?_⟩
    · rw [hyperplaneProjection_add_smul hv]
      exact subset_toMeasurable _ _ ⟨x, hx, rfl⟩
    · exact inner_hyperplaneProjection hv _
    · exact ⟨by linarith [neg_abs_le (⟪v, x + t • v⟫ / ⟪v, v⟫)], (le_abs_self _).trans hk⟩
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_mono_null hsub (measure_iUnion_null hcyl)

/-! ## Notation 3.5 -/

section Notation35

variable (T : OrthogonalTiling d)

/-- `P_A = ⋃_{v ∈ A} P_v` (1.4). -/
def cellUnion (A : Set T.V) : Set (Euc d) := ⋃ v ∈ A, (T.cell v).carrier

variable {T}

lemma measurableSet_cellUnion (A : Set T.V) : MeasurableSet (cellUnion T A) := by
  have := countable_vertices T
  exact MeasurableSet.biUnion (Set.to_countable A) fun v _ => (T.cell v).compact.isClosed.measurableSet

lemma exists_index (e : T.V → ℕ) {A : Set T.V} (x : cellUnion T A) :
    ∃ n, ∃ v : A, e v = n ∧ (x : Euc d) ∈ (T.cell v).carrier := by
  obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 x.2
  exact ⟨e v, ⟨v, hv⟩, rfl, hx⟩

open Classical in
/-- Notation 3.5: the first `v ∈ A` in the enumeration `e` with `x ∈ P_v`. -/
noncomputable def firstCell (e : T.V → ℕ) (A : Set T.V) (x : cellUnion T A) : A :=
  (Nat.find_spec (exists_index e x)).choose

lemma firstCell_mem (e : T.V → ℕ) (A : Set T.V) (x : cellUnion T A) :
    (x : Euc d) ∈ (T.cell (firstCell e A x)).carrier := by
  classical
  exact (Nat.find_spec (exists_index e x)).choose_spec.2

lemma firstCell_le (e : T.V → ℕ) (A : Set T.V) (x : cellUnion T A) {w : T.V} (hw : w ∈ A)
    (hx : (x : Euc d) ∈ (T.cell w).carrier) : e (firstCell e A x) ≤ e w := by
  classical
  show e ((Nat.find_spec (exists_index e x)).choose : T.V) ≤ e w
  rw [(Nat.find_spec (exists_index e x)).choose_spec.1]
  exact Nat.find_min' (exists_index e x) ⟨⟨w, hw⟩, rfl, hx⟩

/-- **Notation 3.5**: `g : A → ℝ` read as a function on `P_A`, `g(x) = g(v)` for the first `v ∈ A` (enumeration `e`) with
`x ∈ P_v`. -/
noncomputable def cellFunction (e : T.V → ℕ) (A : Set T.V) (g : A → ℝ) (x : cellUnion T A) : ℝ := g (firstCell e A x)

/-- A point of the interior of `P_v` lies in no other cell. -/
lemma eq_of_mem_interior {v w : T.V} {x : Euc d} (hxv : x ∈ interior (T.cell v).carrier)
    (hxw : x ∈ (T.cell w).carrier) : v = w := by
  by_contra hvw
  have hcl : x ∈ closure (interior (T.cell w).carrier) := by
    rw [(T.cell w).convex.closure_interior_eq_closure_of_nonempty_interior (T.cell w).interior_nonempty,
      (T.cell w).compact.isClosed.closure_eq]
    exact hxw
  obtain ⟨y, hyv, hyw⟩ := mem_closure_iff_nhds.1 hcl _ (isOpen_interior.mem_nhds hxv)
  exact Set.disjoint_left.1 (T.interiors_pairwise_disjoint hvw) hyv hyw

/-- The cells of distinct vertices meet in a Lebesgue-null set. -/
lemma aedisjoint_cell {v w : T.V} (hvw : v ≠ w) :
    AEDisjoint volume (T.cell v).carrier (T.cell w).carrier := by
  refine measure_mono_null (t := frontier (T.cell v).carrier ∪ frontier (T.cell w).carrier) ?_
    (measure_union_null ((T.cell v).convex.addHaar_frontier volume) ((T.cell w).convex.addHaar_frontier volume))
  rintro x ⟨hxv, hxw⟩
  by_cases hiv : x ∈ interior (T.cell v).carrier
  · exact absurd (eq_of_mem_interior hiv hxw) hvw
  · exact Or.inl ⟨subset_closure hxv, hiv⟩

open Classical in
/-- The function of Notation 3.5, extended by `0` off `P_A`. -/
noncomputable def cellExtend (e : T.V → ℕ) (A : Set T.V) (g : A → ℝ) (x : Euc d) : ℝ :=
  if h : x ∈ cellUnion T A then cellFunction e A g ⟨x, h⟩ else 0

lemma cellExtend_of_mem_interior (e : T.V → ℕ) {A : Set T.V} (g : A → ℝ) {v : T.V} (hv : v ∈ A) {x : Euc d}
    (hx : x ∈ interior (T.cell v).carrier) : cellExtend e A g x = g ⟨v, hv⟩ := by
  have hxA : x ∈ cellUnion T A := mem_iUnion₂.2 ⟨v, hv, interior_subset hx⟩
  simp only [cellExtend, hxA, ↓reduceDIte, cellFunction]
  congr 1
  exact Subtype.ext (eq_of_mem_interior hx (firstCell_mem e A ⟨x, hxA⟩)).symm

/-- **`∫_{P_A} g(x)² dx = ∑_{v ∈ A} g(v)² Vol_d(P_v)`** for the function of Notation 3.5, for every enumeration. -/
theorem lintegral_cellExtend (e : T.V → ℕ) (A : Set T.V) (g : A → ℝ) :
    ∫⁻ x in cellUnion T A, ENNReal.ofReal (cellExtend e A g x ^ 2) =
      ∑' v : A, ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier := by
  have := countable_vertices T
  have hU : cellUnion T A = ⋃ v : A, (T.cell v).carrier := by
    rw [cellUnion, biUnion_eq_iUnion]
  rw [hU, lintegral_iUnion₀ (s := fun v : A => (T.cell (v : T.V)).carrier)
    (fun v => (T.cell (v : T.V)).compact.isClosed.measurableSet.nullMeasurableSet)
    (fun v w hvw => aedisjoint_cell (fun h => hvw (Subtype.ext h)))]
  refine tsum_congr fun v => ?_
  have hae : ∀ᵐ x ∂(volume.restrict (T.cell v).carrier),
      ENNReal.ofReal (cellExtend e A g x ^ 2) = ENNReal.ofReal (g v ^ 2) := by
    have hfr : volume.restrict (T.cell (v : T.V)).carrier (frontier (T.cell (v : T.V)).carrier) = 0 :=
      Measure.restrict_apply_eq_zero'
        (T.cell (v : T.V)).compact.isClosed.measurableSet |>.2 (measure_mono_null inter_subset_left
          ((T.cell (v : T.V)).convex.addHaar_frontier volume))
    have hin : ∀ᵐ x ∂(volume.restrict (T.cell (v : T.V)).carrier), x ∈ interior (T.cell (v : T.V)).carrier := by
      filter_upwards [ae_restrict_mem (T.cell (v : T.V)).compact.isClosed.measurableSet,
        measure_eq_zero_iff_ae_notMem.1 hfr] with x hx hxf
      by_contra hxi
      exact hxf ⟨subset_closure hx, hxi⟩
    filter_upwards [hin] with x hx
    rw [cellExtend_of_mem_interior e g v.2 hx]
  rw [lintegral_congr_ae hae, setLIntegral_const]

/-- The same, with the integral over `P_A` as a subtype (the literal `g : P_A → ℝ` of Notation 3.5). -/
theorem lintegral_cellFunction (e : T.V → ℕ) (A : Set T.V) (g : A → ℝ) :
    ∫⁻ x : cellUnion T A, ENNReal.ofReal (cellFunction e A g x ^ 2) ∂(volume.comap Subtype.val) =
      ∑' v : A, ENNReal.ofReal (g v ^ 2) * volume (T.cell v).carrier := by
  rw [← lintegral_cellExtend e A g, ← lintegral_subtype_comap (measurableSet_cellUnion A)]
  refine lintegral_congr fun x => ?_
  simp only [cellExtend, x.2, ↓reduceDIte]

end Notation35

/-! ## The star regions -/

section Star

variable {T : OrthogonalTiling d}

lemma starRegion_subset_iUnion (A : Set T.V) : starRegion T A ⊆ ⋃ v, (T.cell v).carrier :=
  iUnion₂_subset fun v _ => Revised.starCell_subset_iUnion T v

lemma isBounded_starRegion (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (A : Set T.V) :
    Bornology.IsBounded (starRegion T A) :=
  hb.subset (starRegion_subset_iUnion A)

lemma ofReal_diam_starRegion (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (A : Set T.V) :
    ENNReal.ofReal (Metric.diam (starRegion T A)) = Metric.ediam (starRegion T A) := by
  rw [Metric.diam, ENNReal.ofReal_toReal (isBounded_starRegion hb A).ediam_ne_top]

end Star

/-! ## Proposition 3.6: from the hyperplane `e_j^⊥` to `ℝ^{d-1}` -/

section Projection

variable {n : ℕ}

/-- The inverse of `π_j` on the hyperplane `{x_j = 0}`: insert the coordinate `0` at `j`. -/
def coordinateEmbedding (j : Fin (n + 1)) (y : Euc n) : Euc (n + 1) :=
  WithLp.toLp 2 (Fin.insertNth j (0 : ℝ) (fun k => y k))

@[simp] lemma coordinateEmbedding_apply_self (j : Fin (n + 1)) (y : Euc n) : coordinateEmbedding j y j = 0 := by
  simp [coordinateEmbedding]

@[simp] lemma coordinateEmbedding_apply_succAbove (j : Fin (n + 1)) (y : Euc n) (k : Fin n) :
    coordinateEmbedding j y (j.succAbove k) = y k := by
  simp [coordinateEmbedding]

lemma continuous_coordinateEmbedding (j : Fin (n + 1)) : Continuous (coordinateEmbedding j) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const
  · simp only [Fin.insertNth_apply_succAbove]
    exact PiLp.continuous_apply 2 _ k

lemma coordinateProjection_coordinateEmbedding (j : Fin (n + 1)) (y : Euc n) :
    coordinateProjection j (coordinateEmbedding j y) = y := by
  ext k
  simp

lemma inner_coordinateAxis_coordinateEmbedding (j : Fin (n + 1)) (y : Euc n) :
    ⟪coordinateAxis j, coordinateEmbedding j y⟫ = 0 := by
  rw [real_inner_comm, inner_coordinateAxis_right, coordinateEmbedding_apply_self]

/-- `e_j^⊥`-projection is the embedding of `π_j`. -/
lemma hyperplaneProjection_eq_coordinateEmbedding (j : Fin (n + 1)) (x : Euc (n + 1)) :
    hyperplaneProjection (coordinateAxis j) x = coordinateEmbedding j (coordinateProjection j x) := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · rw [coordinateEmbedding_apply_self]
    have := inner_hyperplaneProjection (coordinateAxis_ne_zero i) x
    rwa [real_inner_comm, inner_coordinateAxis_right] at this
  · rw [coordinateEmbedding_apply_succAbove, coordinateProjection_apply, ← coordinateProjection_apply,
      coordinateProjection_hyperplaneProjection, coordinateProjection_apply]

/-- **The image of Lebesgue measure of `ℝ^{d-1}` under the embedding is at most `μHE[d-1]`** (it is its restriction to the
hyperplane). -/
theorem map_coordinateEmbedding_le (j : Fin (n + 1)) :
    (volume : Measure (Euc n)).map (coordinateEmbedding j) ≤ μHE[n] := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.map_apply (continuous_coordinateEmbedding j).measurable hS]
  set H : Set (Euc (n + 1)) := {x | ⟪coordinateAxis j, x⟫ = 0}
  have h1 : coordinateEmbedding j ⁻¹' S ⊆ coordinateProjection j '' (S ∩ H) := fun y hy =>
    ⟨coordinateEmbedding j y, ⟨hy, inner_coordinateAxis_coordinateEmbedding j y⟩,
      coordinateProjection_coordinateEmbedding j y⟩
  calc volume (coordinateEmbedding j ⁻¹' S) ≤ volume (coordinateProjection j '' (S ∩ H)) := measure_mono h1
    _ = μHE[n] (S ∩ H) := (coordinate_perpendicular_measure_projection j (fun _ hx => hx.2)).symm
    _ ≤ μHE[n] S := measure_mono inter_subset_left

/-- `L_x ∩ P ≠ ∅` iff the embedded point lies in the `e_j^⊥`-projection of `P`. -/
lemma mem_hyperplaneProjection_image_iff (j : Fin (n + 1)) (P : Set (Euc (n + 1))) (x : Euc n) :
    coordinateEmbedding j x ∈ hyperplaneProjection (coordinateAxis j) '' P ↔
      (P ∩ coordinateProjection j ⁻¹' {x}).Nonempty := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    refine ⟨z, hz, ?_⟩
    have := congrArg (coordinateProjection j) hzx
    rw [hyperplaneProjection_eq_coordinateEmbedding, coordinateProjection_coordinateEmbedding,
      coordinateProjection_coordinateEmbedding] at this
    exact this
  · rintro ⟨z, hz, hzx⟩
    refine ⟨z, hz, ?_⟩
    rw [hyperplaneProjection_eq_coordinateEmbedding, show coordinateProjection j z = x from hzx]

end Projection

end ParameterizedWalk.Revised.S35
