import MinkowskiContent.Boundary.Box

/-!
# Skeletons of cubes: the boundary complexes of §5–§6 (packet MA-4)

Source: [MC] §5 ("the lemma applies to cube boundaries, boundaries of nested cubes, and finite partition skeletons"),
§6 (`S_v` = union of the boundaries of the dyadic children of `C_v`), §7 (`∂(2C)`); blueprint B §2.2 (the `m`-adic
partition skeleton `S_C`).

* `skeleton o t m`: the `m`-adic skeleton of the cube `o + [0, t]^d`, i.e. the union of the `d (m + 1)` coordinate
  `(d−1)`-rectangles `{x ∈ cube o t | x_i = o_i + t j/m}` (`i < d`, `j ≤ m`), written as the boxes
  `box (skelCorner o t m (i, j)) (skelSide t (i, j))`; each has `boxDim ≤ d − 1`.
* `isPreconnected_skeleton` (`d ≥ 2`, `m ≥ 1`): faces in different directions meet, two faces in the same direction
  are joined through a face in another direction.
* `frontier_cube_subset_skeleton`: `∂(cube o t) ⊆ skeleton o t 1`; `frontier_child_subset_skeleton`: the boundary of
  every `m`-adic child of `cube o t` lies in `skeleton o t m` (so the union of the children's boundaries does).
* margins: a face's margin-`R` neighbourhood lies in `Π (o_i − R, o_i + t + R)`; `nbhd_cube_eq_tripleCube`:
  `Π (a_i − s, a_i + 2s) = 3C` (`MinkowskiContent.Endgame.tripleCube a s`).
* `skeleton_scale`: the image family `box (z + r skelCorner o t m p) (r skelSide t p)` is the family of
  `skeleton (z + r o) (r t) m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal

namespace MinkowskiContent.Boundary

open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube)

variable {d : ℕ}

/-- Faces of the `m`-adic skeleton: direction `i` and level `j ≤ m`. -/
def skelIdx (d m : ℕ) : Finset (Fin d × ℕ) := Finset.univ ×ˢ Finset.range (m + 1)

/-- The corner of the face `{x_i = o_i + t j/m}` of the `m`-adic skeleton of `cube o t`. -/
def skelCorner (o : Fin d → ℝ) (t : ℝ) (m : ℕ) (p : Fin d × ℕ) : Fin d → ℝ :=
  fun i => o i + if i = p.1 then t * p.2 / m else 0

/-- The sides of the face in direction `p.1`: `0` in direction `p.1`, `t` in the others. -/
def skelSide (t : ℝ) (p : Fin d × ℕ) : Fin d → ℝ := fun i => if i = p.1 then 0 else t

/-- The `m`-adic skeleton of `cube o t`. -/
def skeleton (o : Fin d → ℝ) (t : ℝ) (m : ℕ) : Set (Rd d) :=
  ⋃ p ∈ skelIdx d m, box (skelCorner o t m p) (skelSide t p)

theorem mem_skelIdx {m : ℕ} {p : Fin d × ℕ} : p ∈ skelIdx d m ↔ p.2 ≤ m := by
  simp [skelIdx]

theorem skelSide_nonneg {t : ℝ} (ht : 0 ≤ t) (p : Fin d × ℕ) : 0 ≤ skelSide t p := fun i => by
  simp only [skelSide, Pi.zero_apply]
  split_ifs <;> simp [ht]

theorem boxDim_skelSide_le (t : ℝ) (p : Fin d × ℕ) : boxDim (skelSide t p) ≤ d - 1 := by
  classical
  unfold boxDim
  calc (Finset.univ.filter fun i => skelSide t p i ≠ 0).card ≤ (Finset.univ.erase p.1).card := by
        refine Finset.card_le_card fun i hi => ?_
        rw [Finset.mem_filter] at hi
        refine Finset.mem_erase.2 ⟨fun h => hi.2 ?_, Finset.mem_univ i⟩
        simp [skelSide, h]
    _ = d - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem boxDim_le (ℓ : Fin d → ℝ) : boxDim ℓ ≤ d := by
  unfold boxDim
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

theorem mem_skelFace {o : Fin d → ℝ} {t : ℝ} {m : ℕ} {p : Fin d × ℕ} {x : Rd d} :
    x ∈ box (skelCorner o t m p) (skelSide t p) ↔
      x p.1 = o p.1 + t * p.2 / m ∧ ∀ i, i ≠ p.1 → o i ≤ x i ∧ x i ≤ o i + t := by
  constructor
  · intro hx
    refine ⟨?_, fun i hi => ?_⟩
    · have h := hx p.1
      simp only [skelCorner, skelSide, ite_true, add_zero] at h
      linarith [h.1, h.2]
    · have h := hx i
      simp only [skelCorner, skelSide, hi, ite_false, add_zero] at h
      exact h
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = p.1
    · subst hi
      simp only [skelCorner, skelSide, ite_true, add_zero]
      exact ⟨h1.ge, h1.le⟩
    · simp only [skelCorner, skelSide, hi, ite_false, add_zero]
      exact h2 i hi

/-- Two faces in different directions meet. -/
theorem skelFace_inter_nonempty {o : Fin d → ℝ} {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m) {p p' : Fin d × ℕ}
    (hp : p.2 ≤ m) (hp' : p'.2 ≤ m) (hne : p.1 ≠ p'.1) :
    (box (skelCorner o t m p) (skelSide t p) ∩ box (skelCorner o t m p') (skelSide t p')).Nonempty := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfrac : ∀ j : ℕ, j ≤ m → 0 ≤ t * j / m ∧ t * j / m ≤ t := fun j hj => by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm0]
    nlinarith
  refine ⟨rpt fun i => o i + if i = p.1 then t * p.2 / m else if i = p'.1 then t * p'.2 / m else 0, ?_, ?_⟩
  · refine mem_skelFace.2 ⟨by simp, fun i hi => ?_⟩
    simp only [rpt_apply, hi, ite_false]
    split_ifs with h
    · subst h; constructor <;> linarith [hfrac _ hp']
    · constructor <;> linarith
  · refine mem_skelFace.2 ⟨by simp [Ne.symm hne], fun i hi => ?_⟩
    simp only [rpt_apply, hi, ite_false]
    split_ifs with h
    · subst h; constructor <;> linarith [hfrac _ hp]
    · constructor <;> linarith

/-- **The `m`-adic skeleton is connected** (`d ≥ 2`, `m ≥ 1`). -/
theorem isPreconnected_skeleton (hd : 2 ≤ d) (o : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    IsPreconnected (skeleton o t m) := by
  unfold skeleton
  rw [← Finset.set_biUnion_coe]
  refine IsPreconnected.biUnion_of_reflTransGen (fun p _ => isPreconnected_box _ _) fun p hp p' hp' => ?_
  have hp2 : p.2 ≤ m := mem_skelIdx.1 hp
  have hp2' : p'.2 ≤ m := mem_skelIdx.1 hp'
  -- a direction different from `p.1`
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, i₀ ≠ p.1 := by
    by_cases h : (p.1 : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩
  have hmem : ∀ q : Fin d × ℕ, q.2 ≤ m → q ∈ (↑(skelIdx d m) : Set (Fin d × ℕ)) := fun q hq =>
    Finset.mem_coe.2 (mem_skelIdx.2 hq)
  by_cases hne : p.1 = p'.1
  · -- through the face `(i₀, 0)`
    have h1 := skelFace_inter_nonempty (o := o) ht hm hp2 (Nat.zero_le m) (p' := (i₀, 0)) (Ne.symm hi₀)
    have h2 := skelFace_inter_nonempty (o := o) ht hm (Nat.zero_le m) hp2' (p := (i₀, 0))
      (by rw [← hne]; exact hi₀)
    exact (Relation.ReflTransGen.single ⟨h1, hp⟩).tail ⟨h2, hmem _ (Nat.zero_le m)⟩
  · exact Relation.ReflTransGen.single ⟨skelFace_inter_nonempty ht hm hp2 hp2' hne, hp⟩

/-- The boundary of a cube lies in its `1`-adic skeleton (the union of its `2d` facets). -/
theorem frontier_cube_subset_skeleton (o : Fin d → ℝ) (t : ℝ) :
    frontier (cube o t) ⊆ skeleton o t 1 := by
  intro x hx
  have hcl : IsClosed (cube o t) := isClosed_box o fun _ => t
  have hxC : x ∈ cube o t := hcl.frontier_subset hx
  have hxi : x ∉ interior (cube o t) := hx.2
  have hopenC : IsOpen (openCube o t) := by
    have : openCube o t = nbhd o (fun _ => t) 0 := by ext y; simp [openCube, nbhd]
    rw [this]; exact isOpen_nbhd _ _ _
  have hopen : openCube o t ⊆ interior (cube o t) :=
    interior_maximal (fun y hy i => ⟨(hy i).1.le, (hy i).2.le⟩) hopenC
  have : ∃ i, x i = o i ∨ x i = o i + t := by
    by_contra hno
    push Not at hno
    exact hxi (hopen fun i => ⟨lt_of_le_of_ne (hxC i).1 (Ne.symm (hno i).1),
      lt_of_le_of_ne (hxC i).2 (hno i).2⟩)
  obtain ⟨i, hi⟩ := this
  refine mem_iUnion₂.2 ⟨(i, if x i = o i then 0 else 1), mem_skelIdx.2 (by split_ifs <;> simp), ?_⟩
  refine mem_skelFace.2 ⟨?_, fun i' _ => hxC i'⟩
  split_ifs with h
  · simp [h]
  · rcases hi with h' | h'
    · exact absurd h' h
    · simp [h']

/-- The boundary of every `m`-adic child `cube (o + (t/m) κ) (t/m)` (`κ_i < m`) lies in the `m`-adic skeleton. -/
theorem frontier_child_subset_skeleton (o : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m)
    {κ : Fin d → ℕ} (hκ : ∀ i, κ i < m) :
    frontier (cube (fun i => o i + t / m * κ i) (t / m)) ⊆ skeleton o t m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  intro x hx
  have hb := frontier_cube_subset_skeleton (fun i => o i + t / m * κ i) (t / m) hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hb
  obtain ⟨h1, h2⟩ := mem_skelFace.1 hxp
  have hp2 : p.2 ≤ 1 := mem_skelIdx.1 hp
  have hκ' : ∀ i, (κ i : ℝ) + 1 ≤ m := fun i => by exact_mod_cast hκ i
  refine mem_iUnion₂.2 ⟨(p.1, κ p.1 + p.2), mem_skelIdx.2 (by have := hκ p.1; omega), ?_⟩
  refine mem_skelFace.2 ⟨?_, fun i hi => ?_⟩
  · rw [h1]
    push_cast
    field_simp
    ring
  · obtain ⟨h3, h4⟩ := h2 i hi
    have hκi : (0 : ℝ) ≤ κ i := Nat.cast_nonneg _
    have e1 : 0 ≤ t / m * κ i := by positivity
    have e2 : t / m * κ i + t / m ≤ t := by
      rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ hm0]
      nlinarith [hκ' i]
    constructor <;> linarith

/-- A face of the skeleton lies in the cube, so its margin-`R` neighbourhood lies in `Π (o_i − R, o_i + t + R)`. -/
theorem skelFace_nbhd_subset (o : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m) {p : Fin d × ℕ}
    (hp : p.2 ≤ m) (R : ℝ) : nbhd (skelCorner o t m p) (skelSide t p) R ⊆ nbhd o (fun _ => t) R := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfrac : 0 ≤ t * p.2 / m ∧ t * p.2 / m ≤ t := by
    have hj' : (p.2 : ℝ) ≤ m := by exact_mod_cast hp
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm0]
    nlinarith
  intro x hx i
  have h := hx i
  simp only [skelCorner, skelSide] at h
  split_ifs at h with hi
  · constructor <;> linarith [h.1, h.2, hfrac.1, hfrac.2]
  · constructor <;> linarith [h.1, h.2]

theorem nbhd_cube_eq_tripleCube (a : Fin d → ℝ) (s : ℝ) : nbhd a (fun _ => s) s = tripleCube a s := by
  ext x
  simp only [nbhd, tripleCube, openCube, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem nbhd_double_eq_tripleCube (a : Fin d → ℝ) (s : ℝ) :
    nbhd (fun i => a i - s / 2) (fun _ => 2 * s) (s / 2) = tripleCube a s := by
  ext x
  simp only [nbhd, tripleCube, openCube, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem box_const_eq_cube (a : Fin d → ℝ) (s : ℝ) : box a (fun _ => s) = cube a s := rfl

/-- **Scaling the skeleton family**: `box (z + r skelCorner o t m p) (r skelSide t p)` is the face `p` of the skeleton
of `cube (z + r o) (r t)`. -/
theorem skel_scale (z o : Fin d → ℝ) (r t : ℝ) (m : ℕ) (p : Fin d × ℕ) :
    box (z + r • skelCorner o t m p) (r • skelSide t p) =
      box (skelCorner (z + r • o) (r * t) m p) (skelSide (r * t) p) := by
  congr 1
  · funext i
    simp only [skelCorner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · funext i
    simp only [skelSide, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

theorem skeleton_scale (z o : Fin d → ℝ) (r t : ℝ) (m : ℕ) :
    (⋃ p ∈ skelIdx d m, box (z + r • skelCorner o t m p) (r • skelSide t p)) = skeleton (z + r • o) (r * t) m := by
  unfold skeleton
  simp only [skel_scale]

theorem skel_scale_nbhd (z o : Fin d → ℝ) (r t R : ℝ) (m : ℕ) (p : Fin d × ℕ) :
    nbhd (z + r • skelCorner o t m p) (r • skelSide t p) R =
      nbhd (skelCorner (z + r • o) (r * t) m p) (skelSide (r * t) p) R := by
  congr 1
  · funext i
    simp only [skelCorner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · funext i
    simp only [skelSide, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-! ## Centred boxes (MA-3's convention `cbox c h`, `obox c h`) -/

theorem cbox_eq_cube (c : Rd d) (h : ℝ) :
    HigherDimLFPP.DGZ.cbox c h = cube (fun i => c i - h) (2 * h) := by
  ext x
  simp only [HigherDimLFPP.DGZ.cbox, cube, mem_ofPred_eq, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem obox_eq_nbhd (c : Rd d) (h R : ℝ) :
    HigherDimLFPP.DGZ.obox c (h + R) = nbhd (fun i => c i - h) (fun _ => 2 * h) R := by
  ext x
  simp only [HigherDimLFPP.DGZ.obox, nbhd, mem_ofPred_eq, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end MinkowskiContent.Boundary
