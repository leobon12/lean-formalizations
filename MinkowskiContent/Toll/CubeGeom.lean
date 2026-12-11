import MinkowskiContent.Toll.Counts
import MinkowskiContent.Coarse.Joint

/-!
# Cube geometry for the localization cap and the toll (blueprint B §5; packet MB-3)

Source: [MC] §9; blueprint `blueprint/B.md` §0 ("Cubes": `2C`, `(5/2)C` closed, `3C` open) and §5 (children `A_i`).

For `C = cube a s` (`s > 0`), MA-5's `cube`, `openCube`, `tripleCube` (`3C`):

* `dblCube a s = 2C = cube (a − s/2) (2s)` (MA-4's convention for `∂(2C)`), `fhCube a s = (5/2)C = cube (a − 3s/4) (5s/2)`;
* `interior_cube`: `int (cube b t) = openCube b t`; `isClosed_cube`; `frontier_cube_nonempty` (`d ≥ 1`);
* the nesting `C ⊆ int 2C`, `2C ⊆ int (5/2)C`, `(5/2)C ⊆ 3C`;
* separation `s/4 ≤ ‖x − y‖` for `x ∈ ∂(2C)`, `y ∈ ∂((5/2)C)`, compactness of both frontiers;
* `m`-adic children (MB-1's `subCorner a s m 1 k`, side `s / m`): pairwise disjoint interiors, frontiers in MB-1's
  `skeleton m a s`, each child meets the skeleton.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (ContMetric diamIn setDistIn)
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (gen mem_gen subCorner skeleton isCompact_cube isOpen_openCube cube_subset_tripleCube
  cornerPt cornerPt_mem)

variable {d : ℕ}

/-! ## Cubes -/

theorem isClosed_cube (b : Fin d → ℝ) (t : ℝ) : IsClosed (cube b t) := (isCompact_cube b t).isClosed

/-- `int (cube b t) = openCube b t`. -/
theorem interior_cube (b : Fin d → ℝ) (t : ℝ) : interior (cube b t) = openCube b t := by
  rw [MinkowskiContent.Scale.cube_eq_preimage, MinkowskiContent.Scale.openCube_eq_preimage]
  have := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_interior
    (Set.univ.pi fun i => Icc (b i) (b i + t))
  change _ = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' _
  change interior ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' _) = _
  rw [← this, interior_pi_set finite_univ]
  simp only [interior_Icc]

/-- A point of `∂(cube b t)` lies in the cube and on one of its faces. -/
theorem exists_face_of_mem_frontier {b : Fin d → ℝ} {t : ℝ} {x : Rd d} (hx : x ∈ frontier (cube b t)) :
    x ∈ cube b t ∧ ∃ i, x i = b i ∨ x i = b i + t := by
  rw [(isClosed_cube b t).frontier_eq, interior_cube] at hx
  refine ⟨hx.1, ?_⟩
  by_contra hno
  simp only [not_exists, not_or] at hno
  exact hx.2 fun i => ⟨lt_of_le_of_ne (hx.1 i).1 (Ne.symm (hno i).1), lt_of_le_of_ne (hx.1 i).2 (hno i).2⟩

/-- The frontier of a cube is nonempty (`d ≥ 1`): it contains the corner. -/
theorem frontier_cube_nonempty [NeZero d] (b : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (frontier (cube b t)).Nonempty := by
  refine ⟨cornerPt b, ?_⟩
  rw [(isClosed_cube b t).frontier_eq, interior_cube]
  refine ⟨cornerPt_mem ht, fun h => ?_⟩
  have h0 := (h 0).1
  exact lt_irrefl _ h0

theorem openCube_subset_interior (b : Fin d → ℝ) (t : ℝ) : openCube b t ⊆ interior (cube b t) := by
  rw [interior_cube]

/-! ## `2C`, `(5/2)C` -/

/-- `2C = cube (a − s/2) (2s)` for `C = cube a s`. -/
def dblCube (a : Fin d → ℝ) (s : ℝ) : Set (Rd d) := cube (fun i => a i - s / 2) (2 * s)

/-- `(5/2)C = cube (a − 3s/4) (5s/2)` for `C = cube a s`. -/
def fhCube (a : Fin d → ℝ) (s : ℝ) : Set (Rd d) := cube (fun i => a i - 3 * s / 4) (5 * s / 2)

theorem isClosed_dblCube (a : Fin d → ℝ) (s : ℝ) : IsClosed (dblCube a s) := isClosed_cube _ _

theorem isClosed_fhCube (a : Fin d → ℝ) (s : ℝ) : IsClosed (fhCube a s) := isClosed_cube _ _

theorem cube_subset_interior_dblCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) :
    cube a s ⊆ interior (dblCube a s) := by
  intro x hx
  rw [dblCube, interior_cube]
  intro i
  obtain ⟨h1, h2⟩ := hx i
  constructor <;> simp only <;> linarith

theorem dblCube_subset_interior_fhCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) :
    dblCube a s ⊆ interior (fhCube a s) := by
  intro x hx
  rw [fhCube, interior_cube]
  intro i
  obtain ⟨h1, h2⟩ := hx i
  simp only at h1 h2
  constructor <;> simp only <;> linarith

theorem fhCube_subset_tripleCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) : fhCube a s ⊆ tripleCube a s := by
  intro x hx i
  obtain ⟨h1, h2⟩ := hx i
  simp only at h1 h2
  show a i - s < x i ∧ x i < a i - s + 3 * s
  constructor <;> linarith

theorem dblCube_subset_tripleCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) : dblCube a s ⊆ tripleCube a s :=
  fun _ hx => fhCube_subset_tripleCube hs (interior_subset (dblCube_subset_interior_fhCube hs hx))

theorem frontier_dblCube_subset {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) :
    frontier (dblCube a s) ⊆ tripleCube a s :=
  (isClosed_dblCube a s).frontier_subset.trans (dblCube_subset_tripleCube hs)

theorem frontier_fhCube_subset {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) :
    frontier (fhCube a s) ⊆ tripleCube a s :=
  (isClosed_fhCube a s).frontier_subset.trans (fhCube_subset_tripleCube hs)

theorem isCompact_frontier_dblCube (a : Fin d → ℝ) (s : ℝ) : IsCompact (frontier (dblCube a s)) :=
  (isCompact_cube _ _).of_isClosed_subset isClosed_frontier (isClosed_dblCube a s).frontier_subset

theorem isCompact_frontier_fhCube (a : Fin d → ℝ) (s : ℝ) : IsCompact (frontier (fhCube a s)) :=
  (isCompact_cube _ _).of_isClosed_subset isClosed_frontier (isClosed_fhCube a s).frontier_subset

/-- `∂(2C)` and `∂((5/2)C)` are at Euclidean distance `≥ s/4`. -/
theorem quarter_le_norm_sub {a : Fin d → ℝ} {s : ℝ} {x y : Rd d} (hx : x ∈ frontier (dblCube a s))
    (hy : y ∈ frontier (fhCube a s)) : s / 4 ≤ ‖x - y‖ := by
  obtain ⟨hxC, -⟩ := exists_face_of_mem_frontier hx
  obtain ⟨-, i, hi⟩ := exists_face_of_mem_frontier hy
  obtain ⟨h1, h2⟩ := hxC i
  simp only at h1 h2 hi
  have hle : |x i - y i| ≤ ‖x - y‖ := by
    have := PiLp.norm_apply_le (x - y) i
    simpa [Real.norm_eq_abs] using this
  refine le_trans ?_ hle
  rcases hi with hi | hi
  · rw [hi, abs_of_nonneg (by linarith)]; linarith
  · rw [hi, abs_of_nonpos (by linarith)]; linarith

theorem frontier_dblCube_nonempty [NeZero d] (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (frontier (dblCube a s)).Nonempty := frontier_cube_nonempty _ (by linarith)

theorem frontier_fhCube_nonempty [NeZero d] (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (frontier (fhCube a s)).Nonempty := frontier_cube_nonempty _ (by linarith)

/-- The two frontiers are disjoint, so the crossing distance is positive for every continuous metric. -/
theorem setDistIn_frontier_pos (D : ContMetric d) {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) :
    0 < setDistIn D (tripleCube a s) (frontier (dblCube a s)) (frontier (fhCube a s)) :=
  MinkowskiContent.Coarse.setDistIn_pos D _ (isCompact_frontier_dblCube a s) (isCompact_frontier_fhCube a s)
    (disjoint_left.2 fun x hx hx' => by
      have := quarter_le_norm_sub hx hx'
      rw [sub_self, norm_zero] at this
      linarith)

/-! ## Children -/

/-- Distinct `m`-adic children have disjoint interiors. -/
theorem disjoint_interior_child {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) {k k' : Fin d → ℕ}
    (hne : k ≠ k') :
    Disjoint (interior (cube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
      (interior (cube (subCorner a s m 1 k') (s / (m : ℝ) ^ 1))) := by
  rw [interior_cube, interior_cube]
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have ht : 0 < s / (m : ℝ) ^ 1 := div_pos hs (pow_pos (Nat.cast_pos.2 hm) 1)
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h1', h2'⟩ := hx' i
  simp only [subCorner] at h1 h2 h1' h2'
  rcases lt_or_gt_of_ne hi with h | h
  · have hk : (k i : ℝ) + 1 ≤ k' i := by exact_mod_cast h
    nlinarith
  · have hk : (k' i : ℝ) + 1 ≤ k i := by exact_mod_cast h
    nlinarith

/-- The frontier of a child lies in the skeleton (by definition). -/
theorem frontier_child_subset_skeleton {a : Fin d → ℝ} {s : ℝ} {m : ℕ} {k : Fin d → ℕ} (hk : k ∈ gen d m 1) :
    frontier (cube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)) ⊆ skeleton m a s :=
  fun _ hx => mem_iUnion₂.2 ⟨k, hk, hx⟩

/-- Every child meets the skeleton (`d ≥ 1`). -/
theorem child_inter_skeleton_nonempty [NeZero d] {a : Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s) {m : ℕ}
    {k : Fin d → ℕ} (hk : k ∈ gen d m 1) :
    (cube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ∩ skeleton m a s).Nonempty := by
  obtain ⟨x, hx⟩ := frontier_cube_nonempty (subCorner a s m 1 k)
    (div_nonneg hs (pow_nonneg (Nat.cast_nonneg m) 1))
  exact ⟨x, (isClosed_cube _ _).frontier_subset hx, frontier_child_subset_skeleton hk hx⟩

theorem gen_one_nonempty (d : ℕ) {m : ℕ} (hm : 0 < m) : (gen d m 1).Nonempty :=
  ⟨0, mem_gen.2 fun _ => by simpa using hm⟩

end MinkowskiContent.Toll
