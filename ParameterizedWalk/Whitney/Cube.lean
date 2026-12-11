import ParameterizedWalk.NonVacuity.CubeGrid

/-!
# Closed cubes, their centres and their dyadic subdivisions (support for §8.1, packet PW2-W)

Revised paper (7 Dec 2026), §8.1.1, PDF p. 50: "We now dyadically subdivide each `Q_j`, attaining `2^{nd}` closed cubes at
level `n`". A closed cube is an axis-parallel cube `∏_i [a_i, a_i + L]` with side `L > 0` (`closedCube a L`, built on the
box `boxSet` of `NonVacuity/CubeGrid.lean`; `IsClosedCube Q`), as in Stein's Whitney decomposition.

* `diam_closedCube`, `ediam_closedCube`, `volume_closedCube`: `diam = √d L`, `Vol_d = L^d`;
* `centerOf a L = a + (L/2, …, L/2)`, `cubeCenter Q` (the centre of a closed cube given as a set; well defined by
  `closedCube_inj`), `norm_sub_centerOf_le` (`‖x - c‖ ≤ diam/2`), `half_le_norm_sub_centerOf` (a point outside the open
  cube is at distance `≥ L/2` from the centre);
* `dyadicSubcube a L n k` (`k ∈ {0, …, 2^n - 1}^d`) and `subdivision n Q`: the `2^{nd}` level-`n` dyadic subcubes
  (`ncard_subdivision`), covering `Q`, with pairwise disjoint interiors, each of diameter `diam Q / 2^n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk.Whitney

open BouRabeeGwynne

variable {d : ℕ}

/-! ## Coordinates and norms -/

lemma abs_apply_le_norm (x : Euc d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- A vector whose coordinates are at most `c` in absolute value has norm at most `√d c`. -/
lemma norm_le_sqrt_mul_of_forall_abs_le (x : Euc d) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) :
    ‖x‖ ≤ √(d : ℝ) * c := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖x.ofLp i‖ ^ 2 ≤ (d : ℝ) * c ^ 2 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖x.ofLp i‖ ^ 2 ≤ c ^ 2 := fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    simpa using Finset.sum_le_card_nsmul _ _ _ hterm
  calc √(∑ i, ‖x.ofLp i‖ ^ 2) ≤ √((d : ℝ) * c ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * c := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

/-! ## Closed cubes -/

/-- The closed axis-parallel cube `∏_i [a_i, a_i + L]` with lower corner `a` and side `L`. -/
def closedCube (a : Fin d → ℝ) (L : ℝ) : Set (Euc d) := boxSet a fun i => a i + L

variable {a a' : Fin d → ℝ} {L L' : ℝ}

lemma mem_closedCube {x : Euc d} : x ∈ closedCube a L ↔ ∀ i, a i ≤ x i ∧ x i ≤ a i + L := Iff.rfl

lemma interior_closedCube (a : Fin d → ℝ) (L : ℝ) :
    interior (closedCube a L) = {x | ∀ i, a i < x i ∧ x i < a i + L} :=
  interior_boxSet _ _

lemma isCompact_closedCube (a : Fin d → ℝ) (L : ℝ) : IsCompact (closedCube a L) := isCompact_boxSet _ _

lemma isClosed_closedCube (a : Fin d → ℝ) (L : ℝ) : IsClosed (closedCube a L) :=
  (isCompact_closedCube a L).isClosed

lemma convex_closedCube (a : Fin d → ℝ) (L : ℝ) : Convex ℝ (closedCube a L) := convex_boxSet _ _

lemma isBounded_closedCube (a : Fin d → ℝ) (L : ℝ) : Bornology.IsBounded (closedCube a L) :=
  (isCompact_closedCube a L).isBounded

/-- A closed cube: `∏_i [a_i, a_i + L]` for some corner `a` and some side `L > 0`. -/
def IsClosedCube (Q : Set (Euc d)) : Prop := ∃ (a : Fin d → ℝ) (L : ℝ), 0 < L ∧ Q = closedCube a L

/-- The point of Euclidean space with coordinates `a`. -/
def toEuc (a : Fin d → ℝ) : Euc d := WithLp.toLp 2 a

@[simp] lemma toEuc_apply (a : Fin d → ℝ) (i : Fin d) : toEuc a i = a i := rfl

/-- The centre `a + (L/2, …, L/2)` of `∏_i [a_i, a_i + L]`. -/
noncomputable def centerOf (a : Fin d → ℝ) (L : ℝ) : Euc d := toEuc fun i => a i + L / 2

@[simp] lemma centerOf_apply (a : Fin d → ℝ) (L : ℝ) (i : Fin d) : centerOf a L i = a i + L / 2 := rfl

lemma centerOf_mem_interior (hL : 0 < L) : centerOf a L ∈ interior (closedCube a L) := by
  rw [interior_closedCube]
  intro i
  simp only [centerOf_apply]
  constructor <;> linarith

lemma centerOf_mem (hL : 0 < L) : centerOf a L ∈ closedCube a L :=
  interior_subset (centerOf_mem_interior hL)

lemma corner_mem (hL : 0 ≤ L) : toEuc a ∈ closedCube a L := fun i => by
  simp only [toEuc_apply]
  constructor <;> linarith

lemma farCorner_mem (hL : 0 ≤ L) : toEuc (fun i => a i + L) ∈ closedCube a L := fun i => by
  simp only [toEuc_apply]
  constructor <;> linarith

lemma nonempty_interior_closedCube (hL : 0 < L) : (interior (closedCube a L)).Nonempty :=
  ⟨_, centerOf_mem_interior hL⟩

/-- Two points of a cube of side `L` are at distance at most `√d L`. -/
lemma dist_le_of_mem_closedCube (hL : 0 ≤ L) {x y : Euc d} (hx : x ∈ closedCube a L) (hy : y ∈ closedCube a L) :
    dist x y ≤ √(d : ℝ) * L := by
  rw [dist_eq_norm]
  refine norm_le_sqrt_mul_of_forall_abs_le _ hL fun i => ?_
  have h1 := hx i
  have h2 := hy i
  simp only [PiLp.sub_apply]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- A point of a cube is within half the diameter `√d L / 2` of the centre. -/
lemma norm_sub_centerOf_le (hL : 0 ≤ L) {x : Euc d} (hx : x ∈ closedCube a L) :
    ‖x - centerOf a L‖ ≤ √(d : ℝ) * (L / 2) := by
  refine norm_le_sqrt_mul_of_forall_abs_le _ (by linarith) fun i => ?_
  have h1 := hx i
  simp only [PiLp.sub_apply, centerOf_apply]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

lemma diam_closedCube (hL : 0 ≤ L) : Metric.diam (closedCube a L) = √(d : ℝ) * L := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy =>
    dist_le_of_mem_closedCube hL hx hy) ?_
  have h := Metric.dist_le_diam_of_mem (isBounded_closedCube a L) (corner_mem hL) (farCorner_mem (a := a) hL)
  have e : dist (toEuc a) (toEuc fun i => a i + L) = √(d : ℝ) * L := by
    rw [EuclideanSpace.dist_eq]
    have : ∀ i, dist ((toEuc a).ofLp i) ((toEuc fun i => a i + L).ofLp i) ^ 2 = L ^ 2 := fun i => by
      change dist (a i) (a i + L) ^ 2 = L ^ 2
      rw [Real.dist_eq, show a i - (a i + L) = -L by ring, abs_neg, sq_abs]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL]
  linarith

lemma ediam_closedCube (hL : 0 ≤ L) : Metric.ediam (closedCube a L) = ENNReal.ofReal (√(d : ℝ) * L) := by
  rw [← diam_closedCube hL, Metric.diam, ENNReal.ofReal_toReal]
  exact (Metric.isBounded_iff_ediam_ne_top).1 (isBounded_closedCube a L)

lemma volume_closedCube : volume (closedCube a L) = ENNReal.ofReal L ^ d := by
  rw [closedCube, volume_boxSet]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma volume_interior_closedCube : volume (interior (closedCube a L)) = ENNReal.ofReal L ^ d := by
  have hp : interior (closedCube a L) = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (univ.pi fun i => Ioo (a i) (a i + L)) := by
    rw [interior_closedCube]
    ext x
    simp [Set.mem_pi]
  rw [hp, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **A point outside the open cube is at distance at least `L/2` from the centre.** -/
lemma half_le_norm_sub_centerOf {q : Euc d} (hq : q ∉ interior (closedCube a L)) :
    L / 2 ≤ ‖q - centerOf a L‖ := by
  rw [interior_closedCube] at hq
  simp only [mem_ofPred_eq, not_forall] at hq
  obtain ⟨i, hi⟩ := hq
  refine le_trans ?_ (abs_apply_le_norm _ i)
  simp only [PiLp.sub_apply, centerOf_apply]
  rw [le_abs]
  by_cases h1 : a i < q i
  · have h2 : a i + L ≤ q i := by
      by_contra h2
      exact hi ⟨h1, lt_of_not_ge h2⟩
    left
    linarith
  · rw [not_lt] at h1
    right
    linarith

/-- **Uniqueness of the corner and the side** (coordinatewise, so that it also holds for `d = 0`). -/
lemma closedCube_inj (hL : 0 < L) (hL' : 0 < L') (h : closedCube a L = closedCube a' L') (i : Fin d) :
    a i = a' i ∧ L = L' := by
  have h1 : toEuc a' ∈ closedCube a L := h ▸ corner_mem hL'.le
  have h2 : toEuc a ∈ closedCube a' L' := h.symm ▸ corner_mem hL.le
  have h3 : toEuc (fun j => a' j + L') ∈ closedCube a L := h ▸ farCorner_mem hL'.le
  have h4 : toEuc (fun j => a j + L) ∈ closedCube a' L' := h.symm ▸ farCorner_mem hL.le
  have e1 := (h1 i).1
  have e2 := (h2 i).1
  have e3 := (h3 i).2
  have e4 := (h4 i).2
  simp only [toEuc_apply] at e1 e2 e3 e4
  constructor <;> linarith

lemma closedCube_eq_iff_of_pos (hL : 0 < L) (hL' : 0 < L') :
    closedCube a L = closedCube a' L' ↔ ∀ i, a i = a' i ∧ L = L' := by
  refine ⟨closedCube_inj hL hL', fun h => ?_⟩
  ext x
  simp only [mem_closedCube]
  exact forall_congr' fun i => by rw [(h i).1, (h i).2]

/-- The centre of a closed cube (`0` for a set that is not a closed cube). -/
noncomputable def cubeCenter (Q : Set (Euc d)) : Euc d := by
  classical
  exact if h : IsClosedCube Q then centerOf h.choose h.choose_spec.choose else 0

lemma cubeCenter_closedCube (hL : 0 < L) : cubeCenter (closedCube a L) = centerOf a L := by
  classical
  have h : IsClosedCube (closedCube a L) := ⟨a, L, hL, rfl⟩
  rw [cubeCenter, dite_eq_left h]
  obtain ⟨hpos, heq⟩ := h.choose_spec.choose_spec
  ext i
  have := closedCube_inj hpos hL heq.symm i
  simp only [centerOf_apply, this.1, this.2]

/-! ## Dyadic subdivision -/

/-- The level-`n` dyadic subcube of index `k ∈ {0, …, 2^n - 1}^d` of `∏_i [a_i, a_i + L]`:
`∏_i [a_i + k_i L/2^n, a_i + (k_i + 1) L/2^n]`. -/
def dyadicSubcube (a : Fin d → ℝ) (L : ℝ) (n : ℕ) (k : Fin d → Fin (2 ^ n)) : Set (Euc d) :=
  closedCube (fun i => a i + L / 2 ^ n * ((k i : ℕ) : ℝ)) (L / 2 ^ n)

variable {n : ℕ}

lemma dyadicSubcube_subset (hL : 0 ≤ L) (k : Fin d → Fin (2 ^ n)) : dyadicSubcube a L n k ⊆ closedCube a L := by
  intro x hx i
  have h := hx i
  simp only at h
  have hk : ((k i : ℕ) : ℝ) + 1 ≤ 2 ^ n := by
    have : (k i : ℕ) + 1 ≤ 2 ^ n := (k i).isLt
    exact_mod_cast this
  have hs : 0 ≤ L / 2 ^ n := by positivity
  have h1 : 0 ≤ L / 2 ^ n * ((k i : ℕ) : ℝ) := by positivity
  have h2 : L / 2 ^ n * ((k i : ℕ) : ℝ) + L / 2 ^ n ≤ L := by
    calc L / 2 ^ n * ((k i : ℕ) : ℝ) + L / 2 ^ n = L / 2 ^ n * (((k i : ℕ) : ℝ) + 1) := by ring
      _ ≤ L / 2 ^ n * 2 ^ n := mul_le_mul_of_nonneg_left hk hs
      _ = L := by field_simp
  constructor <;> linarith [h.1, h.2]

lemma interior_dyadicSubcube_subset (hL : 0 ≤ L) (k : Fin d → Fin (2 ^ n)) :
    interior (dyadicSubcube a L n k) ⊆ interior (closedCube a L) :=
  interior_mono (dyadicSubcube_subset hL k)

/-- The dyadic subcubes cover the cube. -/
lemma exists_mem_dyadicSubcube (hL : 0 < L) {x : Euc d} (hx : x ∈ closedCube a L) (n : ℕ) :
    ∃ k : Fin d → Fin (2 ^ n), x ∈ dyadicSubcube a L n k := by
  set s : ℝ := L / 2 ^ n with hs
  have hs0 : 0 < s := by positivity
  have hsn : s * 2 ^ n = L := by rw [hs]; field_simp
  let k : Fin d → Fin (2 ^ n) := fun i => ⟨min ⌊(x i - a i) / s⌋₊ (2 ^ n - 1), by
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega⟩
  refine ⟨k, fun i => ?_⟩
  have h := hx i
  have h0 : 0 ≤ (x i - a i) / s := div_nonneg (by linarith [h.1]) hs0.le
  simp only [k]
  have hpow1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  rcases le_total ⌊(x i - a i) / s⌋₊ (2 ^ n - 1) with hle | hle
  · rw [min_eq_left hle]
    have f1 := Nat.floor_le h0
    have f2 := Nat.lt_floor_add_one ((x i - a i) / s)
    rw [le_div_iff₀ hs0] at f1
    rw [div_lt_iff₀ hs0] at f2
    constructor <;> nlinarith
  · rw [min_eq_right hle]
    have hcast : (((2 ^ n - 1 : ℕ)) : ℝ) = 2 ^ n - 1 := by
      rw [Nat.cast_sub hpow1]
      simp
    rw [hcast]
    have f1 : (((2 ^ n - 1 : ℕ)) : ℝ) ≤ (x i - a i) / s := by
      have := (Nat.le_floor_iff h0).1 hle
      exact this
    rw [hcast, le_div_iff₀ hs0] at f1
    constructor
    · nlinarith
    · have : x i ≤ a i + L := h.2
      nlinarith

lemma disjoint_interior_dyadicSubcube (hL : 0 < L) {k k' : Fin d → Fin (2 ^ n)} (hkk : k ≠ k') :
    Disjoint (interior (dyadicSubcube a L n k)) (interior (dyadicSubcube a L n k')) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkk
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [dyadicSubcube, interior_closedCube] at hx hx'
  have h1 := hx i
  have h2 := hx' i
  simp only at h1 h2
  have hs : 0 < L / 2 ^ n := by positivity
  rcases lt_or_gt_of_ne hi with h | h
  · have hk : ((k i : ℕ) : ℝ) + 1 ≤ ((k' i : ℕ) : ℝ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk hs.le
    nlinarith [h1.2, h2.1]
  · have hk : ((k' i : ℕ) : ℝ) + 1 ≤ ((k i : ℕ) : ℝ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk hs.le
    nlinarith [h1.1, h2.2]

lemma dyadicSubcube_injective (hL : 0 < L) : Function.Injective (dyadicSubcube (d := d) a L n) := by
  intro k k' h
  by_contra hkk
  have hdisj := disjoint_interior_dyadicSubcube (a := a) hL hkk
  rw [h, disjoint_self, bot_eq_empty] at hdisj
  exact (nonempty_interior_closedCube (a := fun i => a i + L / 2 ^ n * ((k' i : ℕ) : ℝ))
    (by positivity : (0 : ℝ) < L / 2 ^ n)).ne_empty hdisj

lemma diam_dyadicSubcube (hL : 0 ≤ L) (k : Fin d → Fin (2 ^ n)) :
    Metric.diam (dyadicSubcube a L n k) = Metric.diam (closedCube a L) / 2 ^ n := by
  rw [dyadicSubcube, diam_closedCube (by positivity), diam_closedCube hL]
  ring

/-- The level-`n` dyadic subdivision of a closed cube `Q`: its `2^{nd}` dyadic subcubes of side `L/2^n` (empty if `Q` is
not a closed cube). -/
def subdivision (n : ℕ) (Q : Set (Euc d)) : Set (Set (Euc d)) :=
  {Q' | ∃ (a : Fin d → ℝ) (L : ℝ), 0 < L ∧ Q = closedCube a L ∧ ∃ k, Q' = dyadicSubcube a L n k}

lemma subdivision_closedCube (hL : 0 < L) : subdivision n (closedCube a L) = range (dyadicSubcube a L n) := by
  ext Q'
  constructor
  · rintro ⟨a', L', hL', heq, k, rfl⟩
    refine ⟨k, ?_⟩
    have h := closedCube_inj hL hL' heq
    ext x
    simp only [dyadicSubcube, mem_closedCube]
    exact forall_congr' fun i => by rw [(h i).1, (h i).2]
  · rintro ⟨k, rfl⟩
    exact ⟨a, L, hL, rfl, k, rfl⟩

lemma finite_subdivision (n : ℕ) (Q : Set (Euc d)) : (subdivision n Q).Finite := by
  by_cases hQ : IsClosedCube Q
  · obtain ⟨a, L, hL, rfl⟩ := hQ
    rw [subdivision_closedCube hL]
    exact Set.finite_range _
  · convert Set.finite_empty
    ext Q'
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨a, L, hL, rfl, -⟩
    exact hQ ⟨a, L, hL, rfl⟩

/-- **"Attaining `2^{nd}` closed cubes at level `n`."** -/
lemma ncard_subdivision (hL : 0 < L) (n : ℕ) : (subdivision n (closedCube a L)).ncard = 2 ^ (n * d) := by
  rw [subdivision_closedCube hL, Set.ncard_range_of_injective (dyadicSubcube_injective hL), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

lemma isClosedCube_of_mem_subdivision {Q Q' : Set (Euc d)} (hQ' : Q' ∈ subdivision n Q) : IsClosedCube Q' := by
  obtain ⟨a, L, hL, -, k, rfl⟩ := hQ'
  exact ⟨_, _, by positivity, rfl⟩

lemma subset_of_mem_subdivision {Q Q' : Set (Euc d)} (hQ' : Q' ∈ subdivision n Q) : Q' ⊆ Q := by
  obtain ⟨a, L, hL, rfl, k, rfl⟩ := hQ'
  exact dyadicSubcube_subset hL.le k

lemma sUnion_subdivision (hL : 0 < L) (n : ℕ) : ⋃₀ subdivision n (closedCube a L) = closedCube a L := by
  refine subset_antisymm (sUnion_subset fun Q' hQ' => subset_of_mem_subdivision hQ') fun x hx => ?_
  obtain ⟨k, hk⟩ := exists_mem_dyadicSubcube hL hx n
  exact ⟨_, ⟨a, L, hL, rfl, k, rfl⟩, hk⟩

lemma pairwise_disjoint_interior_subdivision (hL : 0 < L) (n : ℕ) :
    (subdivision n (closedCube a L)).Pairwise fun Q₁ Q₂ => Disjoint (interior Q₁) (interior Q₂) := by
  rw [subdivision_closedCube hL]
  rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
  exact disjoint_interior_dyadicSubcube hL fun h => hne (h ▸ rfl)

lemma diam_of_mem_subdivision (hL : 0 < L) {Q' : Set (Euc d)} (hQ' : Q' ∈ subdivision n (closedCube a L)) :
    Metric.diam Q' = Metric.diam (closedCube a L) / 2 ^ n := by
  rw [subdivision_closedCube hL] at hQ'
  obtain ⟨k, rfl⟩ := hQ'
  exact diam_dyadicSubcube hL.le k

end ParameterizedWalk.Whitney
