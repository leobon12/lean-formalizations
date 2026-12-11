import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Tiling.SingularSet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Non-vacuity: finite cube grids

ARCHITECTURE §4 (statement audit of the frozen anchors): for every bounded `D ⊆ ℝ^d` there is a sequence of finite
orthogonal tilings satisfying `IsTilingSequenceFor G D`, the shape condition (Def 1.6) and the volume condition
(Def 1.7): the grid of `(n+1)^d` cubes of side `2R/(n+1)` tiling a cube `[-R, R]^d ⊇ D`, with marked points at the
centres. So the hypotheses of the frozen Theorems 1.8–1.10, 1.13, 1.14 on the tiling sequence can be met.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Box

/-- The closed box `∏_i [a i, b i]` in Euclidean space. -/
def boxSet (a b : Fin d → ℝ) : Set (Euc d) := {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

lemma boxSet_eq_preimage (a b : Fin d → ℝ) :
    boxSet a b = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Icc a b := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

lemma isCompact_boxSet (a b : Fin d → ℝ) : IsCompact (boxSet a b) := by
  rw [boxSet_eq_preimage]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

lemma convex_boxSet (a b : Fin d → ℝ) : Convex ℝ (boxSet a b) := by
  intro x hx y hy s t hs ht hst i
  have h := convex_Icc (a i) (b i) ⟨(hx i).1, (hx i).2⟩ ⟨(hy i).1, (hy i).2⟩ hs ht hst
  simpa using h

lemma interior_boxSet (a b : Fin d → ℝ) :
    interior (boxSet a b) = {x | ∀ i, a i < x i ∧ x i < b i} := by
  have hh := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_interior (Icc a b)
  have h : interior (Icc a b) = Set.pi univ fun i => Ioo (a i) (b i) := by
    rw [← Set.pi_univ_Icc, interior_pi_set finite_univ]
    simp
  rw [boxSet_eq_preimage]
  change interior ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' Icc a b) = _
  rw [← hh, h]
  ext x
  simp [Set.mem_pi]

/-- A nondegenerate box as a BRG convex polytope. -/
noncomputable def boxPolytope (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) : ConvexPolytope d := by
  classical
  exact
  { carrier := boxSet a b
    compact := isCompact_boxSet a b
    convex := convex_boxSet a b
    interior_nonempty := by
      rw [interior_boxSet]
      refine ⟨WithLp.toLp 2 fun i => (a i + b i) / 2, fun i => ?_⟩
      have := hab i
      constructor <;> simp <;> linarith
    halfspaces := (Finset.univ.image fun i => (EuclideanSpace.single i (1 : ℝ), b i)) ∪
      (Finset.univ.image fun i => (EuclideanSpace.single i (-1 : ℝ), -a i))
    halfspace_rep := by
      ext x
      simp only [boxSet, mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro h p (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · simpa [EuclideanSpace.inner_single_left] using (h i).2
        · simpa [EuclideanSpace.inner_single_left] using (h i).1
      · intro h i
        have h1 := h _ (Or.inl ⟨i, rfl⟩)
        have h2 := h _ (Or.inr ⟨i, rfl⟩)
        simp only [EuclideanSpace.inner_single_left] at h1 h2
        constructor
        · simpa using h2
        · simpa using h1 }

@[simp] lemma boxPolytope_carrier (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    (boxPolytope a b hab).carrier = boxSet a b := rfl

/-- Two points of a box of width at most `w` are at distance at most `d w`. -/
lemma dist_le_of_mem_boxSet {a b : Fin d → ℝ} {w : ℝ} (hw : 0 ≤ w) (hab : ∀ i, b i - a i ≤ w)
    {x y : Euc d} (hx : x ∈ boxSet a b) (hy : y ∈ boxSet a b) : dist x y ≤ d * w := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖(x - y) i‖ ^ 2 ≤ w ^ 2 := by
    intro i _
    have h1 := hx i
    have h2 := hy i
    have h3 := hab i
    have : |x i - y i| ≤ w := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ (d : ℝ) * w ^ 2 := hsum
    _ ≤ (d : ℝ) ^ 2 * w ^ 2 := by gcongr
    _ = (d * w) ^ 2 := by ring

/-- The volume of a box. -/
lemma volume_boxSet (a b : Fin d → ℝ) :
    volume (boxSet a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  have hp : boxSet a b = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Icc a b := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [hp, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]

end Box

section Grid

variable (R : ℝ) (M : ℕ)

/-- The side `2R/M` of the cubes. -/
noncomputable def gridStep : ℝ := 2 * R / M

/-- The lower end of the `j`-th interval of `[-R, R]`. -/
noncomputable def gridLo (j : Fin M) : ℝ := -R + gridStep R M * (j : ℕ)

/-- The upper end of the `j`-th interval of `[-R, R]`. -/
noncomputable def gridHi (j : Fin M) : ℝ := -R + gridStep R M * ((j : ℕ) + 1)

variable {R M}

lemma gridStep_pos (hR : 0 < R) (hM : 0 < M) : 0 < gridStep R M := by
  unfold gridStep
  have : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

lemma gridHi_sub_gridLo (j : Fin M) : gridHi R M j - gridLo R M j = gridStep R M := by
  unfold gridHi gridLo
  ring

lemma gridLo_lt_gridHi (hR : 0 < R) (hM : 0 < M) (j : Fin M) : gridLo R M j < gridHi R M j := by
  have := gridStep_pos hR hM
  have h := gridHi_sub_gridLo (R := R) j
  linarith

lemma gridHi_le_gridLo (hR : 0 < R) (hM : 0 < M) {j j' : Fin M} (h : j < j') :
    gridHi R M j ≤ gridLo R M j' := by
  unfold gridHi gridLo
  have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left h' (gridStep_pos hR hM).le
  linarith

/-- The cube of index `k`, as a subset of Euclidean space. -/
noncomputable def gridCube (R : ℝ) (M : ℕ) (k : Fin d → Fin M) : Set (Euc d) :=
  boxSet (fun i => gridLo R M (k i)) (fun i => gridHi R M (k i))

/-- The centre of the cube of index `k`. -/
noncomputable def gridCentre (R : ℝ) (M : ℕ) (k : Fin d → Fin M) : Euc d :=
  WithLp.toLp 2 fun i => (gridLo R M (k i) + gridHi R M (k i)) / 2

lemma gridCentre_injective (hR : 0 < R) (hM : 0 < M) :
    Function.Injective (gridCentre (d := d) R M) := by
  intro k l h
  funext i
  have hi : (gridLo R M (k i) + gridHi R M (k i)) / 2 = (gridLo R M (l i) + gridHi R M (l i)) / 2 := by
    simpa [gridCentre] using congrArg (fun x : Euc d => x i) h
  have hstep := gridStep_pos hR hM
  have hcast : (((k i : Fin M) : ℕ) : ℝ) = ((l i : Fin M) : ℕ) := by
    unfold gridHi gridLo at hi
    have : gridStep R M * (((k i : Fin M) : ℕ) : ℝ) = gridStep R M * ((l i : Fin M) : ℕ) := by linarith
    exact mul_left_cancel₀ hstep.ne' this
  exact Fin.ext (by exact_mod_cast hcast)

lemma gridCentre_mem_interior (hR : 0 < R) (hM : 0 < M) (k : Fin d → Fin M) :
    gridCentre R M k ∈ interior (gridCube R M k) := by
  rw [gridCube, interior_boxSet]
  intro i
  have := gridLo_lt_gridHi hR hM (k i)
  constructor <;> simp [gridCentre] <;> linarith

lemma disjoint_interior_gridCube (hR : 0 < R) (hM : 0 < M) {k l : Fin d → Fin M} (hkl : k ≠ l) :
    Disjoint (interior (gridCube R M k)) (interior (gridCube R M l)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkl
  rw [Set.disjoint_left]
  intro x hxk hxl
  rw [gridCube, interior_boxSet] at hxk hxl
  rcases lt_or_gt_of_ne hi with h | h
  · have := gridHi_le_gridLo hR hM h
    linarith [(hxk i).2, (hxl i).1]
  · have := gridHi_le_gridLo hR hM h
    linarith [(hxl i).2, (hxk i).1]

/-- Coordinates in which two cubes differ are constant on their intersection. -/
lemma coord_eq_of_mem_inter (hR : 0 < R) (hM : 0 < M) {k l : Fin d → Fin M} {i : Fin d}
    (hi : k i ≠ l i) {x y : Euc d} (hx : x ∈ gridCube R M k ∩ gridCube R M l)
    (hy : y ∈ gridCube R M k ∩ gridCube R M l) : x i = y i := by
  have hxk := hx.1 i
  have hxl := hx.2 i
  have hyk := hy.1 i
  have hyl := hy.2 i
  simp only at hxk hxl hyk hyl
  rcases lt_or_gt_of_ne hi with h | h
  · have := gridHi_le_gridLo hR hM h
    linarith [hxk.2, hxl.1, hyk.2, hyl.1]
  · have := gridHi_le_gridLo hR hM h
    linarith [hxk.1, hxl.2, hyk.1, hyl.2]

/-- The cubes cover `[-R, R)^d`. -/
lemma exists_mem_gridCube (hR : 0 < R) (hM : 0 < M) {x : Euc d} (hx : ∀ i : Fin d, -R ≤ x i ∧ x i < R) :
    ∃ k : Fin d → Fin M, x ∈ gridCube R M k := by
  have hstep := gridStep_pos hR hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hidx : ∀ i : Fin d, ⌊(x i + R) / gridStep R M⌋₊ < M := by
    intro i
    rw [Nat.floor_lt (div_nonneg (by linarith [(hx i).1]) hstep.le), div_lt_iff₀ hstep]
    have : (M : ℝ) * gridStep R M = 2 * R := by
      unfold gridStep
      field_simp
    linarith [(hx i).2]
  refine ⟨fun i => ⟨_, hidx i⟩, fun i => ?_⟩
  have h0 : 0 ≤ (x i + R) / gridStep R M := div_nonneg (by linarith [(hx i).1]) hstep.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((x i + R) / gridStep R M)
  rw [le_div_iff₀ hstep] at h1
  rw [div_lt_iff₀ hstep] at h2
  simp only [gridLo, gridHi]
  constructor <;> nlinarith

/-- The finite cube grid of `[-R, R]^d`, as a BRG orthogonal tiling with `domain = D`. -/
noncomputable def cubeGrid (D : Set (Euc d)) (R : ℝ) (M : ℕ) (hR : 0 < R) (hM : 0 < M)
    (hD : ∀ x ∈ D, ∀ i : Fin d, -R ≤ x i ∧ x i < R) : OrthogonalTiling d where
  V := Fin d → Fin M
  pos := gridCentre R M
  pos_injective := gridCentre_injective hR hM
  cell k := boxPolytope _ _ fun i => gridLo_lt_gridHi hR hM (k i)
  domain := D
  pos_mem_interior k := gridCentre_mem_interior hR hM k
  interiors_pairwise_disjoint k l hkl := disjoint_interior_gridCube hR hM hkl
  cells_cover_domain x hx := by
    obtain ⟨k, hk⟩ := exists_mem_gridCube hR hM (hD x hx)
    exact mem_iUnion.mpr ⟨k, hk⟩
  locallyFinite K _ _ := Set.toFinite _
  orthogonal := by
    intro k l _ x y hx hy
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : k i = l i
    · have : (gridCentre R M l - gridCentre R M k) i = 0 := by
        simp [gridCentre, hi]
      rw [this, inner_zero_left]
    · have : (x - y) i = 0 := by
        simpa [sub_eq_zero] using coord_eq_of_mem_inter hR hM hi hx hy
      rw [this, inner_zero_right]

end Grid

section Sequence

variable {D : Set (Euc d)} {R : ℝ}

/-- The cube grids with `n + 1` cubes per side. -/
noncomputable def cubeGridSeq (hR : 0 < R) (hD : ∀ x ∈ D, ∀ i : Fin d, -R ≤ x i ∧ x i < R) (n : ℕ) :
    OrthogonalTiling d :=
  cubeGrid D R (n + 1) hR n.succ_pos hD

variable (hR : 0 < R) (hD : ∀ x ∈ D, ∀ i : Fin d, -R ≤ x i ∧ x i < R)

instance finite_cubeGridSeq_V (n : ℕ) : Finite (cubeGridSeq hR hD n).V :=
  inferInstanceAs (Finite (Fin d → Fin (n + 1)))

omit hR in
lemma cubeGridSeq_step_pos (hR : 0 < R) (n : ℕ) : 0 < gridStep R (n + 1) := gridStep_pos hR n.succ_pos

/-- The mesh of the `n`-th grid is at most `d` times the side. -/
lemma cubeGridSeq_mesh_le (n : ℕ) :
    (cubeGridSeq hR hD n).mesh ≤ ENNReal.ofReal (d * gridStep R (n + 1)) := by
  refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
  have hstep := cubeGridSeq_step_pos hR n
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
  exact dist_le_of_mem_boxSet hstep.le (fun i => (gridHi_sub_gridLo (k i)).le) hx hy

lemma tendsto_gridStep : Tendsto (fun n : ℕ => gridStep R (n + 1)) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (2 * R)
  have h' := h.comp (tendsto_add_atTop_nat 1)
  refine h'.congr fun n => ?_
  simp [gridStep]

include hR in
lemma cubeGridSeq_mesh_tendsto : MeshTendsToZero (cubeGridSeq hR hD) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (d * gridStep R (n + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_gridStep (R := R)).const_mul (d : ℝ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    (cubeGridSeq_mesh_le hR hD)

/-- A tiling with empty singular set has zero perimeter at `∞` (empty family, padded by radius `0`). -/
theorem zeroPerimeterAtInfinity_of_singularSet_eq_empty (T : OrthogonalTiling d)
    (h : singularSet T = ∅) : ZeroPerimeterAtInfinity T := by
  intro ε _
  refine ⟨fun _ => 0, fun _ => 0, by simp [h], ?_⟩
  simp [tildeRegion, starRegion, OrthogonalTiling.interiorVertices]

/-- **Non-vacuity of `IsTilingSequenceFor`** (ARCHITECTURE §4): the cube grids. -/
theorem isTilingSequenceFor_cubeGridSeq : IsTilingSequenceFor (cubeGridSeq hR hD) D where
  locallyFinite n := fun _ => Set.toFinite _
  domain_eq n := by
    rw [singularSet_eq_empty_of_finite, sdiff_empty]
    rfl
  covers n := by
    refine ⟨fun x hx => ?_, zeroPerimeterAtInfinity_of_singularSet_eq_empty _
      (singularSet_eq_empty_of_finite _)⟩
    exact (cubeGridSeq hR hD n).cells_cover_domain hx.1
  bounded n := by
    have hfin : Finite (cubeGridSeq hR hD n).V := inferInstance
    exact Bornology.isBounded_iUnion.mpr fun v => ((cubeGridSeq hR hD n).cell v).compact.isBounded
  mesh := cubeGridSeq_mesh_tendsto hR hD

/-- The singular set of a cube grid is empty, in particular totally disconnected. -/
theorem isTotallyDisconnected_singularSet_cubeGridSeq (n : ℕ) :
    IsTotallyDisconnected (singularSet (cubeGridSeq hR hD n)) := by
  rw [singularSet_eq_empty_of_finite]
  exact isTotallyDisconnected_empty

/-- The volume of a cell of a cube grid. -/
lemma volume_cell_cubeGridSeq (n : ℕ) (k : (cubeGridSeq hR hD n).V) :
    volume ((cubeGridSeq hR hD n).cell k).carrier = ENNReal.ofReal (gridStep R (n + 1)) ^ d := by
  change volume (boxSet _ _) = _
  rw [volume_boxSet]
  simp [gridHi_sub_gridLo]

/-- Every star cell lies in the cube of the same centre and three times the side. -/
lemma starCell_cubeGridSeq_subset (n : ℕ) (k : (cubeGridSeq hR hD n).V) :
    starCell (cubeGridSeq hR hD n) k ⊆
      boxSet (fun i => gridLo R (n + 1) (k i) - gridStep R (n + 1))
        (fun i => gridHi R (n + 1) (k i) + gridStep R (n + 1)) := by
  have hstep := cubeGridSeq_step_pos hR n
  have hself : ((cubeGridSeq hR hD n).cell k).carrier ⊆
      boxSet (fun i => gridLo R (n + 1) (k i) - gridStep R (n + 1))
        (fun i => gridHi R (n + 1) (k i) + gridStep R (n + 1)) := by
    intro x hx i
    have h := hx i
    simp only at h
    constructor <;> simp only <;> linarith [h.1, h.2]
  refine union_subset hself (iUnion₂_subset fun l hl => ?_)
  refine ((cubeGridSeq hR hD n).toTilingData.dualPolytope_subset_cells k l).trans (union_subset hself ?_)
  obtain ⟨z, hzk, hzl⟩ := hl.2.1
  intro x hx i
  have h := hx i
  have h1 := hzk i
  have h2 := hzl i
  have h3 := gridHi_sub_gridLo (R := R) (l i : Fin (n + 1))
  have h4 := gridHi_sub_gridLo (R := R) (k i : Fin (n + 1))
  simp only at h h1 h2
  constructor <;> simp only <;> linarith [h.1, h.2, h1.1, h1.2, h2.1, h2.2]

/-- **Non-vacuity of the shape condition** (Def 1.6): cube grids have `diam(Q_v) ≤ 3 d Vol(Q_v)^{1/d}`. -/
theorem shapeCondition_cubeGridSeq (hd : 1 ≤ d) : ShapeCondition (cubeGridSeq hR hD) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨3 * d, (d : ℝ)⁻¹, by positivity, by positivity, fun n k => ?_⟩
  have hstep := cubeGridSeq_step_pos hR n
  have hdiam : Metric.ediam (starCell (cubeGridSeq hR hD n) k) ≤
      ENNReal.ofReal (3 * d * gridStep R (n + 1)) := by
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have := dist_le_of_mem_boxSet (w := 3 * gridStep R (n + 1)) (by positivity)
      (fun i => ?_) (starCell_cubeGridSeq_subset hR hD n k hx) (starCell_cubeGridSeq_subset hR hD n k hy)
    · linarith
    · have := gridHi_sub_gridLo (R := R) (k i : Fin (n + 1))
      linarith
  have hvol : ENNReal.ofReal (gridStep R (n + 1)) ≤ volume (starCell (cubeGridSeq hR hD n) k) ^ (d : ℝ)⁻¹ := by
    have h1 : ENNReal.ofReal (gridStep R (n + 1)) ^ d ≤ volume (starCell (cubeGridSeq hR hD n) k) := by
      rw [← volume_cell_cubeGridSeq hR hD n k]
      exact measure_mono subset_union_left
    have h2 := ENNReal.rpow_le_rpow h1 (z := (d : ℝ)⁻¹) (by positivity)
    rwa [ENNReal.pow_rpow_inv_natCast (by omega)] at h2
  refine hdiam.trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- `√ε log(1/ε) → 0` along the sides of the grids. -/
lemma tendsto_cubeGrid_volumeRate (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (((cubeGridSeq hR hD n).mesh.toReal) ^ (1 / 2 : ℝ)) *
      (-(d : ℝ) * Real.log (gridStep R (n + 1)))) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => (gridStep R (n + 1))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp <|
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_gridStep, Eventually.of_forall fun n => cubeGridSeq_step_pos hR n⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (gridStep R (n + 1))⁻¹ / ((gridStep R (n + 1))⁻¹) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero).comp hx
  have hbound := hlog.const_mul ((d : ℝ) ^ (1 / 2 : ℝ) * d)
  rw [mul_zero] at hbound
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hx.eventually_ge_atTop 1] with n hn
  have hstep := cubeGridSeq_step_pos hR n
  set ε := gridStep R (n + 1) with hε
  have hlogpos : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hn
  have hmesh : (cubeGridSeq hR hD n).mesh.toReal ≤ d * ε :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (cubeGridSeq_mesh_le hR hD n)
  have hm0 : 0 ≤ (cubeGridSeq hR hD n).mesh.toReal := ENNReal.toReal_nonneg
  have hL : -(d : ℝ) * Real.log ε = d * Real.log ε⁻¹ := by
    rw [Real.log_inv]
    ring
  have hrpow : ε ^ (1 / 2 : ℝ) = (ε⁻¹ ^ (1 / 2 : ℝ))⁻¹ := by
    rw [Real.inv_rpow hstep.le, inv_inv]
  have hm12 : (cubeGridSeq hR hD n).mesh.toReal ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) := by
    calc (cubeGridSeq hR hD n).mesh.toReal ^ (1 / 2 : ℝ) ≤ ((d : ℝ) * ε) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hm0 hmesh (by norm_num)
      _ = _ := Real.mul_rpow (by positivity) hstep.le
  rw [hL, Real.norm_of_nonneg (by positivity)]
  calc (cubeGridSeq hR hD n).mesh.toReal ^ (1 / 2 : ℝ) * (d * Real.log ε⁻¹)
      ≤ ((d : ℝ) ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ)) * (d * Real.log ε⁻¹) := by gcongr
    _ = (d : ℝ) ^ (1 / 2 : ℝ) * d * (Real.log ε⁻¹ / ε⁻¹ ^ (1 / 2 : ℝ)) := by
      rw [hrpow, div_eq_mul_inv]
      ring

/-- **Non-vacuity of the volume condition** (Def 1.7): cube grids satisfy it with `α = 1/2`. -/
theorem volumeCondition_cubeGridSeq (hd : 1 ≤ d) : VolumeCondition (cubeGridSeq hR hD) := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun n => -(d : ℝ) * Real.log (gridStep R (n + 1)),
    tendsto_cubeGrid_volumeRate hR hD hd, Eventually.of_forall fun n k => ?_⟩
  have hstep := cubeGridSeq_step_pos hR n
  have hexp : Real.exp (-(-(d : ℝ) * Real.log (gridStep R (n + 1)))) = gridStep R (n + 1) ^ d := by
    rw [neg_mul, neg_neg, Real.exp_nat_mul, Real.exp_log hstep]
  rw [volume_cell_cubeGridSeq, ← ENNReal.ofReal_pow hstep.le]
  exact (congrArg ENNReal.ofReal hexp).le

end Sequence

/-- The grid data for a bounded set: a half-side `R` with `D ⊆ [-R, R)^d`. -/
lemma exists_cube_of_isBounded {D : Set (Euc d)} (hD : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ D, ∀ i : Fin d, -R ≤ x i ∧ x i < R := by
  obtain ⟨R, hR⟩ := hD.exists_norm_le
  refine ⟨max R 0 + 1, by positivity, fun x hx i => ?_⟩
  have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have h2 := hR x hx
  have h3 := abs_le.mp (h1.trans (h2.trans (le_max_left R 0)))
  constructor <;> linarith [h3.1, h3.2]

/-- **Finite cube grids** (ARCHITECTURE §4): for every bounded `D` there is a tiling sequence of finite tilings with
the shape and the volume condition. -/
theorem exists_cubeGrid_sequence (hd : 1 ≤ d) {D : Set (Euc d)} (hD : Bornology.IsBounded D) :
    ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G D ∧ (∀ n, Finite (G n).V) ∧
      ShapeCondition G ∧ VolumeCondition G ∧ ∀ n, IsTotallyDisconnected (singularSet (G n)) := by
  obtain ⟨R, hR, hDR⟩ := exists_cube_of_isBounded hD
  exact ⟨cubeGridSeq hR hDR, isTilingSequenceFor_cubeGridSeq hR hDR, finite_cubeGridSeq_V hR hDR,
    shapeCondition_cubeGridSeq hR hDR hd, volumeCondition_cubeGridSeq hR hDR hd,
    isTotallyDisconnected_singularSet_cubeGridSeq hR hDR⟩

end ParameterizedWalk
