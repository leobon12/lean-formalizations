import ParameterizedWalk.Whitney.Existence

/-!
# The Whitney–Voronoi cells are convex polytopes (support for Proposition 8.1, packet PW2-W)

The proof of Proposition 8.1 (revised paper, PDF p. 52) takes "the orthogonal tiling graph coming from the Voronoi
tessellation formed from the level-`n` subdivisions `{Q^n_j}` of a Whitney decomposition"; that the cells (8.4) are compact
convex polytopes containing their centres in the interior, with disjoint interiors and orthogonal contacts, is used without
proof. Here, for a Whitney decomposition `𝒬` of a bounded open `Ω` and `S = levelCenters 𝒬 n`:

* `ball_subset_voronoiCell`: the cell of the centre `c` of a level-`n` cube of side `s` contains `B_{s/4}(c)` ((8.20): the
  other centres are outside the open cube, at distance `≥ s/2` from `c`);
* `exists_finite_voronoiCell_eq`: the cell is cut out by finitely many bisectors. With `η = min_{P} d(·, Ωᶜ) > 0` and `F` the
  (finitely many, Lemma 8.3) centres at distance `≥ η/4` from `Ωᶜ`, the cell `P` of `F` agrees with `P` near `P`; since it is
  convex, hence connected, it is `P`;
* `cellPolytope`: the cell as a BRG `ConvexPolytope`;
* `disjoint_interior_voronoiCell`, `inner_sub_eq_zero_of_mem_voronoiCell`: disjoint interiors and orthogonality (from
  `IsRadialNet.disjoint_interior_voronoiSet`, `IsRadialNet.inner_sub_eq_zero`, the cells being clipped to a box `⊇ Ω`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParameterizedWalk.Whitney

open BouRabeeGwynne

variable {d : ℕ}

/-! ## Voronoi cells as clipped Voronoi sets -/

lemma voronoiSet_eq_voronoiCell {K : ConvexPolytope d} {S : Set (Euc d)} {p : Euc d}
    (hK : voronoiCell S p ⊆ K.carrier) : voronoiSet K S p = voronoiCell S p := by
  ext x
  exact ⟨fun hx => hx.2, fun hx => ⟨hK hx, hx⟩⟩

/-- A box polytope containing a bounded set. -/
lemma exists_convexPolytope_superset {Ω : Set (Euc d)} (hΩb : Bornology.IsBounded Ω) :
    ∃ K : ConvexPolytope d, Ω ⊆ K.carrier := by
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  refine ⟨boxPolytope (fun _ => -(|R| + 1)) (fun _ => |R| + 1) fun _ => by
    have := abs_nonneg R
    linarith, fun x hx i => ?_⟩
  have h1 := hR hx
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 := abs_apply_le_norm x i
  have h3 := le_abs_self R
  constructor <;> simp only <;> linarith [abs_le.1 h2]

lemma disjoint_interior_voronoiCell {Ω S : Set (Euc d)} (hΩb : Bornology.IsBounded Ω) {p q : Euc d}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) (hpΩ : voronoiCell S p ⊆ Ω) (hqΩ : voronoiCell S q ⊆ Ω) :
    Disjoint (interior (voronoiCell S p)) (interior (voronoiCell S q)) := by
  obtain ⟨K, hK⟩ := exists_convexPolytope_superset hΩb
  have := IsRadialNet.disjoint_interior_voronoiSet (K := K) hp hq hpq
  rwa [voronoiSet_eq_voronoiCell (hpΩ.trans hK), voronoiSet_eq_voronoiCell (hqΩ.trans hK)] at this

lemma inner_sub_eq_zero_of_mem_voronoiCell {S : Set (Euc d)} {p q x y : Euc d} (hp : p ∈ S) (hq : q ∈ S)
    (hx : x ∈ voronoiCell S p ∩ voronoiCell S q) (hy : y ∈ voronoiCell S p ∩ voronoiCell S q) :
    ⟪q - p, x - y⟫ = 0 := by
  -- the unclipped cells are the clipped ones for a box containing the four points
  obtain ⟨K, hK⟩ := exists_convexPolytope_superset (Set.toFinite ({x, y} : Set (Euc d))).isBounded
  have hxK : x ∈ K.carrier := hK (by simp)
  have hyK : y ∈ K.carrier := hK (by simp)
  exact IsRadialNet.inner_sub_eq_zero (K := K) hp hq ⟨⟨hxK, hx.1⟩, ⟨hxK, hx.2⟩⟩ ⟨⟨hyK, hy.1⟩, ⟨hyK, hy.2⟩⟩

namespace IsWhitneyDecomposition

variable {Ω : Set (Euc d)} {𝒬 : Set (Set (Euc d))} (h : IsWhitneyDecomposition Ω 𝒬) {n : ℕ}
include h

/-! ## The cells contain balls -/

/-- **(8.20)**: the cell of the centre of a level-`n` cube of side `s` contains the ball of radius `s/4` about it. -/
lemma ball_subset_voronoiCell {b : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hQ' : closedCube b s ∈ levelCubes 𝒬 n) :
    ball (centerOf b s) (s / 4) ⊆ voronoiCell (levelCenters 𝒬 n) (centerOf b s) := by
  intro x hx q hq
  obtain ⟨Q₂, hQ₂, rfl⟩ := hq
  rw [mem_ball, dist_eq_norm] at hx
  by_cases hQ : closedCube b s = Q₂
  · subst hQ
    rw [cubeCenter_closedCube hs]
  · have h1 := h.cubeCenter_notMem_interior hQ' hQ₂ hQ
    have h2 := half_le_norm_sub_centerOf h1
    have h3 : ‖cubeCenter Q₂ - centerOf b s‖ ≤ ‖x - cubeCenter Q₂‖ + ‖x - centerOf b s‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm x]
      exact dist_triangle _ _ _
    linarith

lemma mem_interior_voronoiCell {b : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hQ' : closedCube b s ∈ levelCubes 𝒬 n) :
    centerOf b s ∈ interior (voronoiCell (levelCenters 𝒬 n) (centerOf b s)) :=
  mem_interior.2 ⟨_, h.ball_subset_voronoiCell hs hQ', isOpen_ball, mem_ball_self (by positivity)⟩

/-- Every centre is in the interior of its cell. -/
lemma mem_interior_voronoiCell' {p : Euc d} (hp : p ∈ levelCenters 𝒬 n) :
    p ∈ interior (voronoiCell (levelCenters 𝒬 n) p) := by
  obtain ⟨Q', hQ', rfl⟩ := hp
  obtain ⟨b, s, hs, rfl⟩ := isClosedCube_of_mem_levelCubes hQ'
  rw [cubeCenter_closedCube hs]
  exact h.mem_interior_voronoiCell hs hQ'

/-! ## The cells are cut out by finitely many bisectors -/

/-- **The cell is the Voronoi cell of finitely many centres.** -/
theorem exists_finite_voronoiCell_eq (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : Euc d}
    (hp : p ∈ levelCenters 𝒬 n) :
    ∃ F : Set (Euc d), F.Finite ∧ F ⊆ levelCenters 𝒬 n ∧ voronoiCell (levelCenters 𝒬 n) p = voronoiCell F p := by
  set S := levelCenters 𝒬 n with hS
  set P := voronoiCell S p with hP
  have hPc : IsCompact P := h.isCompact_voronoiCell hΩ hΩb hp
  have hPΩ : P ⊆ Ω := h.voronoiCell_subset hΩ hp
  have hpP : p ∈ P := self_mem_voronoiCell S p
  obtain ⟨y₀, hy₀P, hmin⟩ := hPc.exists_isMinOn ⟨p, hpP⟩ (continuous_infDist_pt Ωᶜ).continuousOn
  set η : ℝ := infDist y₀ Ωᶜ with hη
  have hη0 : 0 < η := h.infDist_pos hΩ (hPΩ hy₀P)
  -- the relevant centres
  set K' : Set (Euc d) := {z | η / 4 ≤ infDist z Ωᶜ} with hK'
  have hK'Ω : K' ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have : infDist z Ωᶜ = 0 := infDist_zero_of_mem hzΩ
    have hz' : η / 4 ≤ infDist z Ωᶜ := hz
    linarith
  have hK'c : IsCompact K' :=
    isCompact_of_isClosed_isBounded (isClosed_le continuous_const (continuous_infDist_pt _)) (hΩb.subset hK'Ω)
  set F : Set (Euc d) := {q ∈ S | q ∈ K'} with hF
  have hFfin : F.Finite := h.finite_levelCenters_inter hΩ hΩb hK'c hK'Ω n
  refine ⟨F, hFfin, fun q hq => hq.1, ?_⟩
  have hsub : P ⊆ voronoiCell F p := fun x hx q hq => hx q hq.1
  -- the local claim: near `P`, the cell of `F` is `P`
  have hlocal : ∀ y ∈ P, ∀ z ∈ voronoiCell F p, dist z y < η / 8 → z ∈ P := by
    intro y hy z hz hzy q hq
    by_cases hqF : q ∈ K'
    · exact hz q ⟨hq, hqF⟩
    · have hq' : infDist q Ωᶜ < η / 4 := lt_of_not_ge hqF
      have hyη : η ≤ infDist y Ωᶜ := hmin hy
      have h1 := (h.norm_sub_le_infDist_of_mem_voronoiCell hΩ hp hy).2
      have h2 : infDist y Ωᶜ / 2 ^ (n + 1) ≤ infDist y Ωᶜ / 2 := by
        gcongr
        · exact infDist_nonneg
        · calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : infDist y Ωᶜ ≤ infDist q Ωᶜ + ‖y - q‖ := by
        rw [← dist_eq_norm]
        exact infDist_le_infDist_add_dist
      have h4 : ‖z - p‖ ≤ ‖z - y‖ + ‖y - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h5 : ‖y - q‖ ≤ ‖y - z‖ + ‖z - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [dist_eq_norm] at hzy
      rw [norm_sub_rev y z] at h5
      linarith
  -- the cell of `F` is convex, hence preconnected, and `P` is open and closed in it
  refine subset_antisymm hsub fun z hz => ?_
  by_contra hzP
  have hconn : IsPreconnected (voronoiCell F p) := (convex_voronoiCell F p).isPreconnected
  obtain ⟨w, hw, hw1, hw2⟩ := hconn (thickening (η / 8) P) Pᶜ isOpen_thickening
    (isClosed_voronoiCell S p).isOpen_compl
    (fun x _ => by
      by_cases hxP : x ∈ P
      · exact Or.inl (self_subset_thickening (by positivity) P hxP)
      · exact Or.inr hxP)
    ⟨p, hsub hpP, self_subset_thickening (by positivity) P hpP⟩ ⟨z, hz, hzP⟩
  obtain ⟨y, hyP, hwy⟩ := mem_thickening_iff.1 hw1
  exact hw2 (hlocal y hyP w hw hwy)

/-- The halfspaces `{x : ⟪q - p, x⟫ ≤ (‖q‖² - ‖p‖²)/2}` of a finite set of centres. -/
noncomputable def bisectorHalfspaces (F : Set (Euc d)) (hF : F.Finite) (p : Euc d) : Finset (Euc d × ℝ) :=
  hF.toFinset.image fun q => (q - p, (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2)

omit h in
lemma voronoiCell_eq_halfspaces {F : Set (Euc d)} (hF : F.Finite) (p : Euc d) :
    voronoiCell F p = {x | ∀ r ∈ bisectorHalfspaces F hF p, ⟪r.1, x⟫ ≤ r.2} := by
  ext x
  simp only [voronoiCell, bisectorHalfspaces, mem_ofPred_eq, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro hx r ⟨q, hq, rfl⟩
    exact (norm_sub_le_norm_sub_iff x p q).1 (hx q hq)
  · intro hx q hq
    exact (norm_sub_le_norm_sub_iff x p q).2 (hx _ ⟨q, hq, rfl⟩)

/-- **The cell of a level-`n` centre as a BRG convex polytope.** -/
noncomputable def cellPolytope (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : Euc d}
    (hp : p ∈ levelCenters 𝒬 n) : ConvexPolytope d where
  carrier := voronoiCell (levelCenters 𝒬 n) p
  compact := h.isCompact_voronoiCell hΩ hΩb hp
  convex := convex_voronoiCell _ p
  interior_nonempty := ⟨p, h.mem_interior_voronoiCell' hp⟩
  halfspaces := bisectorHalfspaces _ (h.exists_finite_voronoiCell_eq hΩ hΩb hp).choose_spec.1 p
  halfspace_rep :=
    (h.exists_finite_voronoiCell_eq hΩ hΩb hp).choose_spec.2.2.trans (voronoiCell_eq_halfspaces _ p)

@[simp] lemma cellPolytope_carrier (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : Euc d}
    (hp : p ∈ levelCenters 𝒬 n) : (h.cellPolytope hΩ hΩb hp).carrier = voronoiCell (levelCenters 𝒬 n) p := rfl

end IsWhitneyDecomposition

end ParameterizedWalk.Whitney
