import ParameterizedWalk.Whitney.Cube
import ParameterizedWalk.Glue.VoronoiCells
import ParameterizedWalk.Revised.S35Setting
import ParameterizedWalk.Path.TilingCrossings

/-!
# Whitney decompositions and their dyadic subdivisions (support for §8.1.1, packet PW2-W)

Revised paper (7 Dec 2026), §8.1.1, PDF pp. 50–52 (Remark 8.2 – Lemma 8.7). Throughout, `Ω ⊆ ℝ^d` is a bounded open set and
`𝒬` a Whitney decomposition of `Ω` (`IsWhitneyDecomposition Ω 𝒬`, Remark 8.2):

* a countable set of closed cubes with union `Ω`, pairwise disjoint interiors and `diam Q ≤ d(Q, Ωᶜ) ≤ 4 diam Q`, where
  `d(A, B) = inf_{x ∈ A, y ∈ B} ‖x - y‖` is `Revised.S35.setEDist A B` (in `ℝ≥0∞`, so that `d(Q, ∅) = ∞` and `ℝ^d` has no
  Whitney decomposition);
* `levelCubes 𝒬 n = {Q^n_j}_j`, the level-`n` dyadic subcubes of the cubes of `𝒬`; `levelCenters 𝒬 n = {v^n_j}_j`, their
  centres; `voronoiCell S p = {x : ‖x - p‖ ≤ ‖x - q‖ ∀ q ∈ S}` (8.4).

Main results (the entries of §8.1.1, stated in `Paper/S8Whitney.lean`):

* `finite_levelCubes_inter` (Lemma 8.3): a compact `K ⊆ Ω` meets only finitely many level-`n` cubes;
* `exists_tendsto_cubeCenter` (Lemma 8.4): every `y ∈ ∂Ω` is a limit of level-`n` centres;
* `iUnion_voronoiCell_eq` (Lemma 8.5): the Voronoi cells of the level-`n` centres cover exactly `Ω`;
* `ediam_voronoiCell_le` (Proposition 8.6): `diam P_{v^n_j} ≤ 10 diam Q^n_j`;
* `finite_voronoiCell_inter` (Lemma 8.7): a compact `K ⊆ Ω` meets only finitely many cells.

The key estimate (8.8) is `norm_sub_cubeCenter_le_infDist`: a point `x` of a level-`n` cube is within
`d(x, Ωᶜ)/2^{n+1}` of its centre; hence `norm_sub_le_infDist_of_mem_voronoiCell`: a point of the cell of `v^n_j` lies in `Ω`
and is within `d(x, Ωᶜ)/2^{n+1}` of `v^n_j`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk.Whitney

open BouRabeeGwynne
open ParameterizedWalk.Revised.S35 (setEDist)

variable {d : ℕ}

/-! ## The distance between two sets (`Revised.S35.setEDist`) -/

lemma setEDist_le_infEDist {A B : Set (Euc d)} {x : Euc d} (hx : x ∈ A) : setEDist A B ≤ infEDist x B :=
  iInf₂_le (f := fun x (_ : x ∈ A) => ⨅ y ∈ B, edist x y) x hx

/-- `d(v, B) ≤ d(A, B) + diam A` for `v ∈ A`. -/
lemma infEDist_le_setEDist_add_ediam {A B : Set (Euc d)} {v : Euc d} (hv : v ∈ A) :
    infEDist v B ≤ setEDist A B + Metric.ediam A := by
  rw [Revised.S35.setEDist, ENNReal.iInf_add]
  refine le_iInf fun x => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hx => ?_
  change infEDist v B ≤ infEDist x B + Metric.ediam A
  calc infEDist v B ≤ infEDist x B + edist v x := infEDist_le_infEDist_add_edist
    _ ≤ infEDist x B + Metric.ediam A := by gcongr; exact Metric.edist_le_ediam_of_mem hv hx

lemma infEDist_eq_ofReal_infDist {B : Set (Euc d)} (hB : B.Nonempty) (x : Euc d) :
    infEDist x B = ENNReal.ofReal (infDist x B) :=
  (ENNReal.ofReal_toReal (infEDist_ne_top hB)).symm

/-! ## Whitney decompositions -/

/-- **A Whitney decomposition** of `Ω ⊆ ℝ^d` (Remark 8.2): a countable collection `𝒬` of closed cubes such that
(1) `⋃_j Q_j = Ω`, (2) `Int(Q_j) ∩ Int(Q_k) = ∅` for `j ≠ k`, (3) `diam(Q_j) ≤ d(Q_j, Ωᶜ) ≤ 4 diam(Q_j)` for all `j`
(diameters and distances in `ℝ≥0∞`). -/
structure IsWhitneyDecomposition (Ω : Set (Euc d)) (𝒬 : Set (Set (Euc d))) : Prop where
  countable : 𝒬.Countable
  isClosedCube : ∀ Q ∈ 𝒬, IsClosedCube Q
  sUnion_eq : ⋃₀ 𝒬 = Ω
  pairwise_disjoint_interior : 𝒬.Pairwise fun Q Q' => Disjoint (interior Q) (interior Q')
  ediam_le : ∀ Q ∈ 𝒬, Metric.ediam Q ≤ setEDist Q Ωᶜ
  setEDist_le : ∀ Q ∈ 𝒬, setEDist Q Ωᶜ ≤ 4 * Metric.ediam Q

namespace IsWhitneyDecomposition

variable {Ω : Set (Euc d)} {𝒬 : Set (Set (Euc d))} (h : IsWhitneyDecomposition Ω 𝒬)
include h

lemma subset {Q : Set (Euc d)} (hQ : Q ∈ 𝒬) : Q ⊆ Ω := fun _ hx => h.sUnion_eq ▸ ⟨Q, hQ, hx⟩

lemma isBounded_of_mem {Q : Set (Euc d)} (hQ : Q ∈ 𝒬) : Bornology.IsBounded Q := by
  obtain ⟨a, L, -, rfl⟩ := h.isClosedCube Q hQ
  exact isBounded_closedCube a L

/-- A Whitney decomposition with a cube is one of a set with nonempty complement (`d(Q, ∅) = ∞`). -/
lemma compl_nonempty {Q : Set (Euc d)} (hQ : Q ∈ 𝒬) : Ωᶜ.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨a, L, hL, rfl⟩ := h.isClosedCube _ hQ
  have h1 := h.setEDist_le _ hQ
  have h2 : setEDist (closedCube a L) Ωᶜ = ⊤ := by
    rw [hne]
    simp [Revised.S35.setEDist]
  rw [h2, ediam_closedCube hL.le, top_le_iff] at h1
  exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top h1

lemma compl_nonempty_of_mem {x : Euc d} (hx : x ∈ Ω) : Ωᶜ.Nonempty := by
  rw [← h.sUnion_eq] at hx
  obtain ⟨Q, hQ, -⟩ := hx
  exact h.compl_nonempty hQ

/-- (3), first inequality, in real form: `diam Q ≤ d(x, Ωᶜ)` for `x ∈ Q`. -/
lemma diam_le_infDist {Q : Set (Euc d)} (hQ : Q ∈ 𝒬) {x : Euc d} (hx : x ∈ Q) : Metric.diam Q ≤ infDist x Ωᶜ := by
  have hne := h.compl_nonempty hQ
  have h1 := (h.ediam_le Q hQ).trans (setEDist_le_infEDist hx)
  rw [infEDist_eq_ofReal_infDist hne, ← ENNReal.ofReal_toReal ((Metric.isBounded_iff_ediam_ne_top).1
    (h.isBounded_of_mem hQ))] at h1
  exact (ENNReal.ofReal_le_ofReal_iff infDist_nonneg).1 h1

/-- (3), second inequality, with (8.12): `d(v, Ωᶜ) ≤ diam Q + d(Q, Ωᶜ) ≤ 5 diam Q` for `v ∈ Q`. -/
lemma infDist_le_five_mul_diam {Q : Set (Euc d)} (hQ : Q ∈ 𝒬) {v : Euc d} (hv : v ∈ Q) :
    infDist v Ωᶜ ≤ 5 * Metric.diam Q := by
  have hne := h.compl_nonempty hQ
  have hb := (Metric.isBounded_iff_ediam_ne_top).1 (h.isBounded_of_mem hQ)
  have h1 : infEDist v Ωᶜ ≤ 5 * Metric.ediam Q := by
    calc infEDist v Ωᶜ ≤ setEDist Q Ωᶜ + Metric.ediam Q := infEDist_le_setEDist_add_ediam hv
      _ ≤ 4 * Metric.ediam Q + Metric.ediam Q := by gcongr; exact h.setEDist_le Q hQ
      _ = 5 * Metric.ediam Q := by ring
  rw [infEDist_eq_ofReal_infDist hne, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_ofNat 5,
    ← ENNReal.ofReal_mul (by norm_num)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

lemma infDist_pos {x : Euc d} (hΩ : IsOpen Ω) (hx : x ∈ Ω) : 0 < infDist x Ωᶜ :=
  (hΩ.isClosed_compl.notMem_iff_infDist_pos (h.compl_nonempty_of_mem hx)).1 (fun hc => hc hx)

end IsWhitneyDecomposition

/-! ## The level-`n` cubes, their centres and the Voronoi cells -/

/-- The level-`n` dyadic subdivisions `{Q^n_j}_{j ≥ 1}` of the cubes of `𝒬` (Remark 8.2). -/
def levelCubes (𝒬 : Set (Set (Euc d))) (n : ℕ) : Set (Set (Euc d)) := ⋃ Q ∈ 𝒬, subdivision n Q

/-- The centres `{v^n_j}_{j ≥ 1}` of the level-`n` cubes. -/
noncomputable def levelCenters (𝒬 : Set (Set (Euc d))) (n : ℕ) : Set (Euc d) := cubeCenter '' levelCubes 𝒬 n

/-- The Voronoi cell (8.4) of `p` in the point set `S`: `{x ∈ ℝ^d : ‖x - p‖ ≤ ‖x - q‖ for all q ∈ S}`. -/
def voronoiCell (S : Set (Euc d)) (p : Euc d) : Set (Euc d) := {x | ∀ q ∈ S, ‖x - p‖ ≤ ‖x - q‖}

lemma mem_levelCubes {𝒬 : Set (Set (Euc d))} {n : ℕ} {Q' : Set (Euc d)} :
    Q' ∈ levelCubes 𝒬 n ↔ ∃ Q ∈ 𝒬, Q' ∈ subdivision n Q := by
  simp [levelCubes]

lemma self_mem_voronoiCell (S : Set (Euc d)) (p : Euc d) : p ∈ voronoiCell S p := fun q _ => by
  simp

lemma isClosed_voronoiCell (S : Set (Euc d)) (p : Euc d) : IsClosed (voronoiCell S p) := by
  have : voronoiCell S p = ⋂ q ∈ S, {x : Euc d | ‖x - p‖ ≤ ‖x - q‖} := by
    ext x
    simp [voronoiCell]
  rw [this]
  exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop)

lemma convex_voronoiCell (S : Set (Euc d)) (p : Euc d) : Convex ℝ (voronoiCell S p) := by
  have : voronoiCell S p = ⋂ q ∈ S, {x : Euc d | inner ℝ (q - p) x ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2} := by
    ext x
    simp only [voronoiCell, mem_ofPred_eq, mem_iInter]
    exact forall₂_congr fun q _ => norm_sub_le_norm_sub_iff x p q
  rw [this]
  exact convex_iInter₂ fun q _ => convex_halfSpace_le (innerₗ _ (q - p)).isLinear _

namespace IsWhitneyDecomposition

variable {Ω : Set (Euc d)} {𝒬 : Set (Set (Euc d))} (h : IsWhitneyDecomposition Ω 𝒬) {n : ℕ}
include h

omit h in
/-- The data of a level-`n` cube: its Whitney cube `Q = ∏ [a_i, a_i + L]` and its index `k`. -/
lemma exists_of_mem_levelCubes {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) :
    ∃ Q ∈ 𝒬, ∃ (a : Fin d → ℝ) (L : ℝ), 0 < L ∧ Q = closedCube a L ∧ ∃ k, Q' = dyadicSubcube a L n k := by
  obtain ⟨Q, hQ, hQ'⟩ := mem_levelCubes.1 hQ'
  exact ⟨Q, hQ, hQ'⟩

omit h in
lemma cubeCenter_dyadicSubcube {a : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (k : Fin d → Fin (2 ^ n)) :
    cubeCenter (dyadicSubcube a L n k) =
      centerOf (fun i => a i + L / 2 ^ n * ((k i : ℕ) : ℝ)) (L / 2 ^ n) :=
  cubeCenter_closedCube (by positivity)

omit h in
lemma isClosedCube_of_mem_levelCubes {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) : IsClosedCube Q' := by
  obtain ⟨Q, -, hQ'⟩ := mem_levelCubes.1 hQ'
  exact isClosedCube_of_mem_subdivision hQ'

omit h in
lemma cubeCenter_mem_interior {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) : cubeCenter Q' ∈ interior Q' := by
  obtain ⟨b, s, hs, rfl⟩ := isClosedCube_of_mem_levelCubes hQ'
  rw [cubeCenter_closedCube hs]
  exact centerOf_mem_interior hs

omit h in
lemma cubeCenter_mem {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) : cubeCenter Q' ∈ Q' :=
  interior_subset (cubeCenter_mem_interior hQ')

lemma subset_of_mem_levelCubes {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) : Q' ⊆ Ω := by
  obtain ⟨Q, hQ, hQ'⟩ := mem_levelCubes.1 hQ'
  exact (subset_of_mem_subdivision hQ').trans (h.subset hQ)

lemma levelCenters_subset : levelCenters 𝒬 n ⊆ Ω := by
  rintro _ ⟨Q', hQ', rfl⟩
  exact h.subset_of_mem_levelCubes hQ' (cubeCenter_mem hQ')

/-- The level-`n` cubes cover `Ω`. -/
lemma exists_mem_levelCubes {x : Euc d} (hx : x ∈ Ω) (n : ℕ) : ∃ Q' ∈ levelCubes 𝒬 n, x ∈ Q' := by
  rw [← h.sUnion_eq] at hx
  obtain ⟨Q, hQ, hxQ⟩ := hx
  obtain ⟨a, L, hL, rfl⟩ := h.isClosedCube Q hQ
  obtain ⟨k, hk⟩ := exists_mem_dyadicSubcube hL hxQ n
  exact ⟨_, mem_levelCubes.2 ⟨_, hQ, a, L, hL, rfl, k, rfl⟩, hk⟩

lemma sUnion_levelCubes (n : ℕ) : ⋃₀ levelCubes 𝒬 n = Ω := by
  refine subset_antisymm (sUnion_subset fun Q' hQ' => h.subset_of_mem_levelCubes hQ') fun x hx => ?_
  obtain ⟨Q', hQ', hxQ'⟩ := h.exists_mem_levelCubes hx n
  exact ⟨Q', hQ', hxQ'⟩

/-- **Distinct level-`n` cubes have disjoint interiors.** -/
lemma pairwise_disjoint_interior_levelCubes (n : ℕ) :
    (levelCubes 𝒬 n).Pairwise fun Q₁ Q₂ => Disjoint (interior Q₁) (interior Q₂) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  obtain ⟨P₁, hP₁, hQ₁⟩ := mem_levelCubes.1 hQ₁
  obtain ⟨P₂, hP₂, hQ₂⟩ := mem_levelCubes.1 hQ₂
  by_cases hP : P₁ = P₂
  · subst hP
    obtain ⟨a, L, hL, rfl⟩ := h.isClosedCube P₁ hP₁
    exact pairwise_disjoint_interior_subdivision hL n hQ₁ hQ₂ hne
  · exact (h.pairwise_disjoint_interior hP₁ hP₂ hP).mono (interior_mono (subset_of_mem_subdivision hQ₁))
      (interior_mono (subset_of_mem_subdivision hQ₂))

/-- The centre of another level-`n` cube is not in the interior of `Q'`. -/
lemma cubeCenter_notMem_interior {Q₁ Q₂ : Set (Euc d)} (hQ₁ : Q₁ ∈ levelCubes 𝒬 n) (hQ₂ : Q₂ ∈ levelCubes 𝒬 n)
    (hne : Q₁ ≠ Q₂) : cubeCenter Q₂ ∉ interior Q₁ := fun hc =>
  Set.disjoint_left.1 (h.pairwise_disjoint_interior_levelCubes n hQ₁ hQ₂ hne) hc (cubeCenter_mem_interior hQ₂)

/-- Centres of distinct level-`n` cubes are distinct. -/
lemma cubeCenter_injOn : InjOn cubeCenter (levelCubes 𝒬 n) := by
  intro Q₁ hQ₁ Q₂ hQ₂ heq
  by_contra hne
  exact h.cubeCenter_notMem_interior hQ₁ hQ₂ hne (heq ▸ cubeCenter_mem_interior hQ₁)

omit h in
/-- A level-`n` cube has diameter `diam Q / 2^n`, where `Q` is its Whitney cube. -/
lemma diam_of_mem_levelCubes {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) :
    ∃ Q ∈ 𝒬, Q' ⊆ Q ∧ Metric.diam Q' = Metric.diam Q / 2 ^ n := by
  obtain ⟨Q, hQ, a, L, hL, rfl, k, rfl⟩ := exists_of_mem_levelCubes hQ'
  exact ⟨_, hQ, dyadicSubcube_subset hL.le k, diam_dyadicSubcube hL.le k⟩

omit h in
lemma norm_sub_cubeCenter_le {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) {x : Euc d} (hx : x ∈ Q') :
    ‖x - cubeCenter Q'‖ ≤ Metric.diam Q' / 2 := by
  obtain ⟨b, s, hs, rfl⟩ := isClosedCube_of_mem_levelCubes hQ'
  rw [cubeCenter_closedCube hs, diam_closedCube hs.le]
  have := norm_sub_centerOf_le hs.le hx
  linarith

/-- **(8.8)**: a point of a level-`n` cube is within `d(x, Ωᶜ)/2^{n+1}` of the centre of the cube. -/
lemma norm_sub_cubeCenter_le_infDist {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) {x : Euc d} (hx : x ∈ Q') :
    ‖x - cubeCenter Q'‖ ≤ infDist x Ωᶜ / 2 ^ (n + 1) := by
  obtain ⟨Q, hQ, hsub, hdiam⟩ := diam_of_mem_levelCubes hQ'
  have h1 := norm_sub_cubeCenter_le hQ' hx
  have h2 := h.diam_le_infDist hQ (hsub hx)
  rw [hdiam] at h1
  calc ‖x - cubeCenter Q'‖ ≤ Metric.diam Q / 2 ^ n / 2 := h1
    _ ≤ infDist x Ωᶜ / 2 ^ n / 2 := by gcongr
    _ = infDist x Ωᶜ / 2 ^ (n + 1) := by rw [pow_succ, div_div]

/-! ## Lemma 8.3: local finiteness of the cubes -/

/-- A compact subset of `Ω` meets only finitely many Whitney cubes (the case `n = 0` of Lemma 8.3, (8.1)–(8.3)). -/
lemma finite_inter (hΩb : Bornology.IsBounded Ω) {K : Set (Euc d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hΩ : IsOpen Ω) : {Q ∈ 𝒬 | (Q ∩ K).Nonempty}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  rcases 𝒬.eq_empty_or_nonempty with h𝒬 | ⟨Q₀, hQ₀⟩
  · simp [h𝒬]
  have hne := h.compl_nonempty hQ₀
  -- the distance `ε` from `K` to `Ωᶜ`
  obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt Ωᶜ).continuousOn
  set ε : ℝ := infDist x₀ Ωᶜ with hε
  have hε0 : 0 < ε := h.infDist_pos hΩ (hKΩ hx₀K)
  -- every cube meeting `K` has side at least `ε/(5√d)`
  set c : ℝ≥0∞ := ENNReal.ofReal (ε / (5 * √(d : ℝ))) ^ d with hc
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hc, hd]
    · have : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
      exact ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by positivity)) _
  let ι := {Q : Set (Euc d) // Q ∈ 𝒬 ∧ (Q ∩ K).Nonempty}
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion (volume : Measure (Euc d)) hc0
    (As := fun Q : ι => interior (Q : Set (Euc d))) (fun _ => isOpen_interior.measurableSet)
    (fun Q₁ Q₂ hne => h.pairwise_disjoint_interior Q₁.2.1 Q₂.2.1 fun e => hne (Subtype.ext e))
    (by
      refine ne_top_of_le_ne_top hΩb.measure_lt_top.ne (measure_mono (iUnion_subset fun Q => ?_))
      exact interior_subset.trans (h.subset Q.2.1))
  have huniv : {Q : ι | c ≤ volume (interior (Q : Set (Euc d)))} = univ := by
    refine eq_univ_of_forall fun Q => ?_
    obtain ⟨Q, hQ, x, hxQ, hxK⟩ := Q
    obtain ⟨a, L, hL, rfl⟩ := h.isClosedCube Q hQ
    show c ≤ volume (interior (closedCube a L))
    rw [volume_interior_closedCube]
    have h1 : ε ≤ infDist x Ωᶜ := hmin hxK
    have h2 := h.infDist_le_five_mul_diam hQ hxQ
    rw [diam_closedCube hL.le] at h2
    have h5 : 0 < 5 * √(d : ℝ) := by
      by_contra hcon
      have : 5 * √(d : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
      nlinarith
    have h3 : ε / (5 * √(d : ℝ)) ≤ L := by
      rw [div_le_iff₀ h5]
      nlinarith
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal h3) _
  rw [huniv, Set.finite_univ_iff] at hfin
  have : ({Q ∈ 𝒬 | (Q ∩ K).Nonempty} : Set (Set (Euc d))) = range (Subtype.val : ι → Set (Euc d)) := by
    ext Q
    simp only [mem_ofPred_eq, mem_range]
    exact ⟨fun hQ => ⟨⟨Q, hQ⟩, rfl⟩, by rintro ⟨Q', rfl⟩; exact Q'.2⟩
  rw [this]
  exact Set.finite_range _

/-- **Lemma 8.3** (Local Finiteness): a compact `K ⊆ Ω` meets only finitely many level-`n` cubes. -/
theorem finite_levelCubes_inter (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {K : Set (Euc d)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (n : ℕ) : {Q' ∈ levelCubes 𝒬 n | (Q' ∩ K).Nonempty}.Finite := by
  refine ((h.finite_inter hΩb hK hKΩ hΩ).biUnion fun Q _ => finite_subdivision n Q).subset ?_
  rintro Q' ⟨hQ', x, hxQ', hxK⟩
  obtain ⟨Q, hQ, hQ'Q⟩ := mem_levelCubes.1 hQ'
  exact mem_iUnion₂.2 ⟨Q, ⟨hQ, x, subset_of_mem_subdivision hQ'Q hxQ', hxK⟩, hQ'Q⟩

/-- Only finitely many level-`n` centres lie in a compact `K ⊆ Ω`. -/
lemma finite_levelCenters_inter (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {K : Set (Euc d)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (n : ℕ) : {p ∈ levelCenters 𝒬 n | p ∈ K}.Finite := by
  refine ((h.finite_levelCubes_inter hΩ hΩb hK hKΩ n).image cubeCenter).subset ?_
  rintro p ⟨⟨Q', hQ', rfl⟩, hpK⟩
  exact ⟨Q', ⟨hQ', _, cubeCenter_mem hQ', hpK⟩, rfl⟩

/-! ## Lemma 8.4: centres accumulate at the boundary -/

/-- **Lemma 8.4**: every `y ∈ ∂Ω` is the limit of the centres of a sequence of level-`n` cubes. -/
theorem exists_tendsto_cubeCenter (hΩ : IsOpen Ω) {y : Euc d} (hy : y ∈ frontier Ω) (n : ℕ) :
    ∃ Q : ℕ → Set (Euc d), (∀ k, Q k ∈ levelCubes 𝒬 n) ∧ Tendsto (fun k => ‖y - cubeCenter (Q k)‖) atTop (𝓝 0) := by
  have hyΩ : y ∉ Ω := fun hyΩ => (hΩ.inter_frontier_eq.subset ⟨hyΩ, hy⟩ : y ∈ (∅ : Set (Euc d)))
  obtain ⟨x, hxΩ, hxy⟩ := mem_closure_iff_seq_limit.1 hy.1
  choose Q hQ hxQ using fun k => h.exists_mem_levelCubes (hxΩ k) n
  refine ⟨Q, hQ, ?_⟩
  have hlim : Tendsto (fun k => 2 * ‖x k - y‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hxy).const_mul 2
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
  have h1 := h.norm_sub_cubeCenter_le_infDist (hQ k) (hxQ k)
  have h2 : infDist (x k) Ωᶜ ≤ ‖x k - y‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hyΩ
  have h3 : infDist (x k) Ωᶜ / 2 ^ (n + 1) ≤ infDist (x k) Ωᶜ :=
    div_le_self infDist_nonneg (one_le_pow₀ (by norm_num))
  have h4 : ‖y - cubeCenter (Q k)‖ ≤ ‖x k - y‖ + ‖x k - cubeCenter (Q k)‖ := by
    rw [norm_sub_rev (x k) y]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-! ## Lemma 8.5: the cells cover exactly `Ω` -/

/-- The cells of the level-`n` centres lie in `Ω` (the inclusion `⋃_j P_{v^n_j} ⊆ Ω` of Lemma 8.5). -/
lemma voronoiCell_subset (hΩ : IsOpen Ω) {p : Euc d} (hp : p ∈ levelCenters 𝒬 n) :
    voronoiCell (levelCenters 𝒬 n) p ⊆ Ω := by
  intro x hx
  by_contra hxΩ
  have hpΩ : p ∈ Ω := h.levelCenters_subset hp
  obtain ⟨y, hyseg, hyfr⟩ := inter_frontier_nonempty_of_isPreconnected (convex_segment p x).isPreconnected hΩ
    ⟨p, left_mem_segment ℝ p x, hpΩ⟩ ⟨x, right_mem_segment ℝ p x, hxΩ⟩
  have hyP : y ∈ voronoiCell (levelCenters 𝒬 n) p :=
    (convex_voronoiCell _ p).segment_subset (self_mem_voronoiCell _ p) hx hyseg
  have hyΩ : y ∉ Ω := fun hyΩ => (hΩ.inter_frontier_eq.subset ⟨hyΩ, hyfr⟩ : y ∈ (∅ : Set (Euc d)))
  have hyp : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hyΩ (e ▸ hpΩ))
  obtain ⟨Q, hQ, hlim⟩ := h.exists_tendsto_cubeCenter hΩ hyfr n
  obtain ⟨k, hk⟩ := ((hlim.eventually (gt_mem_nhds hyp))).exists
  exact absurd (hyP _ ⟨Q k, hQ k, rfl⟩) (not_le.2 hk)

/-- **The covering half of Lemma 8.5**: every `x ∈ Ω` lies in the cell of some level-`n` centre. The nearest centre
exists because, by (8.8), the ball `B̄_{‖x - v^n_j‖}(x)` is a compact subset of `Ω`, which meets finitely many cubes. -/
lemma exists_mem_voronoiCell (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {x : Euc d} (hx : x ∈ Ω) (n : ℕ) :
    ∃ Q' ∈ levelCubes 𝒬 n, x ∈ voronoiCell (levelCenters 𝒬 n) (cubeCenter Q') := by
  obtain ⟨Q₀, hQ₀, hxQ₀⟩ := h.exists_mem_levelCubes hx n
  set ρ : ℝ := ‖x - cubeCenter Q₀‖ with hρ
  have hpos := h.infDist_pos hΩ hx
  have hρle : ρ < infDist x Ωᶜ := by
    have h1 := h.norm_sub_cubeCenter_le_infDist hQ₀ hxQ₀
    have h2 : infDist x Ωᶜ / 2 ^ (n + 1) < infDist x Ωᶜ :=
      div_lt_self hpos (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
    linarith
  have hKΩ : closedBall x ρ ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have h1 : infDist x Ωᶜ ≤ dist x z := infDist_le_dist_of_mem hzΩ
    rw [mem_closedBall, dist_comm] at hz
    linarith
  have hfin := h.finite_levelCenters_inter hΩ hΩb (isCompact_closedBall x ρ) hKΩ n
  have hfin' : {q | q ∈ levelCenters 𝒬 n ∧ ‖x - q‖ ≤ ρ}.Finite := by
    refine hfin.subset fun q hq => ⟨hq.1, ?_⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hq.2
  obtain ⟨p, hp, hmin⟩ := hfin'.exists_minimalFor (fun q => ‖x - q‖) _ ⟨_, ⟨Q₀, hQ₀, rfl⟩, le_rfl⟩
  obtain ⟨Q', hQ', hpQ'⟩ := hp.1
  refine ⟨Q', hQ', fun q hq => ?_⟩
  rw [hpQ']
  by_contra hlt
  rw [not_le] at hlt
  exact absurd (hmin ⟨hq, hlt.le.trans hp.2⟩ hlt.le) (not_le.2 hlt)

/-- **Lemma 8.5**: for all `n`, `⋃_j P_{v^n_j} = Ω`. -/
theorem iUnion_voronoiCell_eq (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (n : ℕ) :
    ⋃ Q' ∈ levelCubes 𝒬 n, voronoiCell (levelCenters 𝒬 n) (cubeCenter Q') = Ω := by
  refine subset_antisymm (iUnion₂_subset fun Q' hQ' => h.voronoiCell_subset hΩ ⟨Q', hQ', rfl⟩) fun x hx => ?_
  obtain ⟨Q', hQ', hxQ'⟩ := h.exists_mem_voronoiCell hΩ hΩb hx n
  exact mem_iUnion₂.2 ⟨Q', hQ', hxQ'⟩

/-- **(8.8) for the cells**: a point `x` of the cell of a level-`n` centre `p` lies in `Ω` and
`‖x - p‖ ≤ d(x, Ωᶜ)/2^{n+1}`. -/
lemma norm_sub_le_infDist_of_mem_voronoiCell (hΩ : IsOpen Ω) {p : Euc d} (hp : p ∈ levelCenters 𝒬 n)
    {x : Euc d} (hx : x ∈ voronoiCell (levelCenters 𝒬 n) p) : x ∈ Ω ∧ ‖x - p‖ ≤ infDist x Ωᶜ / 2 ^ (n + 1) := by
  have hxΩ := h.voronoiCell_subset hΩ hp hx
  obtain ⟨Q', hQ', hxQ'⟩ := h.exists_mem_levelCubes hxΩ n
  exact ⟨hxΩ, (hx _ ⟨Q', hQ', rfl⟩).trans (h.norm_sub_cubeCenter_le_infDist hQ' hxQ')⟩

/-- A point of the cell of `p` is within `d(p, Ωᶜ)` of `p`: from `‖x - p‖ ≤ d(x, Ωᶜ)/2 ≤ (d(p, Ωᶜ) + ‖x - p‖)/2`. -/
lemma norm_sub_le_infDist_center (hΩ : IsOpen Ω) {p : Euc d} (hp : p ∈ levelCenters 𝒬 n)
    {x : Euc d} (hx : x ∈ voronoiCell (levelCenters 𝒬 n) p) : ‖x - p‖ ≤ infDist p Ωᶜ := by
  have h1 := (h.norm_sub_le_infDist_of_mem_voronoiCell hΩ hp hx).2
  have h2 : infDist x Ωᶜ ≤ infDist p Ωᶜ + ‖x - p‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_infDist_add_dist
  have h3 : infDist x Ωᶜ / 2 ^ (n + 1) ≤ infDist x Ωᶜ / 2 := by
    gcongr
    · exact infDist_nonneg
    · calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-! ## Proposition 8.6 and Lemma 8.7 -/

/-- **(8.10)–(8.14)**: a point of the cell of the centre of `Q^n_j` is within `5 diam(Q^n_j)` of the centre. -/
lemma norm_sub_cubeCenter_le_five_mul_diam (hΩ : IsOpen Ω) {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n)
    {x : Euc d} (hx : x ∈ voronoiCell (levelCenters 𝒬 n) (cubeCenter Q')) :
    ‖x - cubeCenter Q'‖ ≤ 5 * Metric.diam Q' := by
  obtain ⟨Q, hQ, hsub, hdiam⟩ := diam_of_mem_levelCubes hQ'
  set v := cubeCenter Q' with hv
  have h1 := (h.norm_sub_le_infDist_of_mem_voronoiCell hΩ ⟨Q', hQ', rfl⟩ hx).2
  have h2 : infDist x Ωᶜ ≤ infDist v Ωᶜ + ‖x - v‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_infDist_add_dist
  have h3 := h.infDist_le_five_mul_diam hQ (hsub (cubeCenter_mem hQ'))
  have hN : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hQQ' : Metric.diam Q = 2 ^ n * Metric.diam Q' := by
    rw [hdiam]
    field_simp
  set t := ‖x - v‖ with ht
  set D := Metric.diam Q' with hD
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have ht0 : 0 ≤ t := norm_nonneg _
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  -- `t 2^{n+1} ≤ 5 · 2^n D + t`
  have key : t * 2 ^ (n + 1) ≤ 5 * 2 ^ n * D + t := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n + 1))).1 h1
    rw [hQQ'] at h3
    nlinarith
  rw [hpow] at key hN
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith

/-- **Proposition 8.6**: `diam(P_{v^n_j}) ≤ 10 diam(Q^n_j)` (in `ℝ≥0∞`). -/
theorem ediam_voronoiCell_le (hΩ : IsOpen Ω) {Q' : Set (Euc d)} (hQ' : Q' ∈ levelCubes 𝒬 n) :
    Metric.ediam (voronoiCell (levelCenters 𝒬 n) (cubeCenter Q')) ≤ 10 * Metric.ediam Q' := by
  obtain ⟨b, s, hs, rfl⟩ := isClosedCube_of_mem_levelCubes hQ'
  rw [ediam_closedCube hs.le, ← diam_closedCube (a := b) hs.le, ← ENNReal.ofReal_ofNat 10,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := h.norm_sub_cubeCenter_le_five_mul_diam hΩ hQ' hx
  have h2 := h.norm_sub_cubeCenter_le_five_mul_diam hΩ hQ' hy
  rw [dist_eq_norm]
  calc ‖x - y‖ ≤ ‖x - cubeCenter (closedCube b s)‖ + ‖y - cubeCenter (closedCube b s)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans (by rw [norm_sub_rev (cubeCenter _) y])
    _ ≤ 10 * Metric.diam (closedCube b s) := by linarith

lemma isBounded_voronoiCell (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : Euc d}
    (hp : p ∈ levelCenters 𝒬 n) : Bornology.IsBounded (voronoiCell (levelCenters 𝒬 n) p) :=
  hΩb.subset (h.voronoiCell_subset hΩ hp)

lemma isCompact_voronoiCell (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : Euc d}
    (hp : p ∈ levelCenters 𝒬 n) : IsCompact (voronoiCell (levelCenters 𝒬 n) p) :=
  isCompact_of_isClosed_isBounded (isClosed_voronoiCell _ p) (h.isBounded_voronoiCell hΩ hΩb hp)

/-- **Lemma 8.7**: a compact `K ⊆ Ω` meets only finitely many cells `P_{v^n_j}`. (Proof: by (8.8) the centre of a cell
meeting `K` is at distance at least `d(K, Ωᶜ)/2` from `Ωᶜ`, a compact subset of `Ω`; then Lemma 8.3.) -/
theorem finite_voronoiCell_inter (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {K : Set (Euc d)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (n : ℕ) :
    {Q' ∈ levelCubes 𝒬 n | (voronoiCell (levelCenters 𝒬 n) (cubeCenter Q') ∩ K).Nonempty}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt Ωᶜ).continuousOn
  set ε : ℝ := infDist x₀ Ωᶜ with hε
  have hε0 : 0 < ε := h.infDist_pos hΩ (hKΩ hx₀K)
  set K' : Set (Euc d) := {z | ε / 2 ≤ infDist z Ωᶜ} with hK'
  have hK'Ω : K' ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have : infDist z Ωᶜ = 0 := infDist_zero_of_mem hzΩ
    have hz' : ε / 2 ≤ infDist z Ωᶜ := hz
    linarith
  have hK'c : IsCompact K' :=
    isCompact_of_isClosed_isBounded (isClosed_le continuous_const (continuous_infDist_pt _)) (hΩb.subset hK'Ω)
  refine (h.finite_levelCubes_inter hΩ hΩb hK'c hK'Ω n).subset ?_
  rintro Q' ⟨hQ', x, hxP, hxK⟩
  refine ⟨hQ', cubeCenter Q', cubeCenter_mem hQ', ?_⟩
  have h1 := h.norm_sub_le_infDist_of_mem_voronoiCell hΩ ⟨Q', hQ', rfl⟩ hxP
  have h2 : infDist x Ωᶜ ≤ infDist (cubeCenter Q') Ωᶜ + ‖x - cubeCenter Q'‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_infDist_add_dist
  have h3 : infDist x Ωᶜ / 2 ^ (n + 1) ≤ infDist x Ωᶜ / 2 := by
    gcongr
    · exact infDist_nonneg
    · calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : ε ≤ infDist x Ωᶜ := hmin hxK
  show ε / 2 ≤ infDist (cubeCenter Q') Ωᶜ
  linarith [h1.2]

end IsWhitneyDecomposition

end ParameterizedWalk.Whitney
