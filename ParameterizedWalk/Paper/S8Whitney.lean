import ParameterizedWalk.Whitney.Proposition81
import ParameterizedWalk.Paper.S1

/-!
# §8.1 of the revised paper: infinite tilings from Whitney decompositions (packet PW2-W)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §8.1, PDF pp. 50–53: Proposition 8.1,
Remark 8.2, Lemmas 8.3, 8.4, 8.5, Proposition 8.6, Lemmas 8.7, 8.8, named `ParameterizedWalk.Paper.<kind>_8_<n>` (ruling W31).
Support: `ParameterizedWalk/Whitney/` (nothing for Whitney decompositions existed in Mathlib or our libraries).

Encodings shared by the entries of §8.1.1 (standing setting: "a bounded open set `Ω ⊆ ℝ^d` and a Whitney decomposition
`{Q_j}_{j=1}^∞` of `Ω`"):

* a closed cube is an axis-parallel cube `∏_i [a_i, a_i + L]`, `L > 0` (`Whitney.closedCube`, `Whitney.IsClosedCube`), as
  in Stein's Whitney decomposition; its centre is `Whitney.cubeCenter`;
* the countable collection `{Q_j}_{j≥1}` is a countable set `𝒬` of closed cubes (the index `j` is immaterial: distinct
  cubes have disjoint interiors); the distance `d(A, B) = inf_{x∈A, y∈B} ‖x - y‖` and the diameters of condition 3 are taken
  in `ℝ≥0∞` (`Revised.S35.setEDist`, `Metric.ediam`), so that `d(Q, ∅) = ∞`;
* the level-`n` subdivision `{Q^n_j}_{j≥1}` is the set `remark_8_2_levelCubes 𝒬 n` of the level-`n` dyadic subcubes of the
  cubes of `𝒬`, `v^n_j` is the centre `cubeCenter Q^n_j`, and the Voronoi cell (8.4)
  `P_{v^n_j} = {x : ‖x - v^n_j‖ ≤ ‖x - v^n_k‖ ∀ k}` is `Whitney.voronoiCell (Whitney.levelCenters 𝒬 n) (cubeCenter Q^n_j)`;
  statements "for all `j ≥ 1`" quantify over `Q^n_j ∈ remark_8_2_levelCubes 𝒬 n`;
* diameters in the conclusions are in `ℝ≥0∞` (no junk value for unbounded sets); companions give the `ℝ` form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

open ParameterizedWalk.Whitney

variable {d : ℕ}

/-! ## Remark 8.2 -/

/-- **Remark 8.2, the definition** (Whitney decomposition). Revised paper, PDF p. 50.
Printed: "a Whitney decomposition of an open set `Ω ⊆ ℝ^d` is a countable collection of closed cubes `{Q_j}_{j=1}^∞` such that
1. `⋃_j Q_j = Ω`, 2. `Int(Q_j) ∩ Int(Q_k) = ∅` for `j ≠ k`, 3. `diam(Q_j) ≤ d(Q_j, Ωᶜ) ≤ 4 diam(Q_j)` for all `j`".
Lean: literal (`Whitney.IsWhitneyDecomposition`): a countable set `𝒬` of closed axis-parallel cubes (`IsClosedCube`); in
condition 3, `d(Q, Ωᶜ) = inf_{x ∈ Q, y ∉ Ω} ‖x - y‖` (`Revised.S35.setEDist`) and `diam` are in `ℝ≥0∞`. Every Whitney
decomposition of a nonempty open `Ω` is infinite, as the index range `j = 1, …, ∞` suggests
(`Whitney.IsWhitneyDecomposition.infinite`). -/
abbrev remark_8_2_isWhitneyDecomposition (Ω : Set (Euc d)) (𝒬 : Set (Set (Euc d))) : Prop :=
  IsWhitneyDecomposition Ω 𝒬

/-- **Remark 8.2, the subdivision**: "We now dyadically subdivide each `Q_j`, attaining `2^{nd}` closed cubes at level `n`.
Let `{Q^n_j}_{j≥1}` be the set of `n`th-level subdivisions." Lean: `Whitney.levelCubes 𝒬 n = ⋃_{Q ∈ 𝒬} subdivision n Q`,
`subdivision n Q` the `2^{nd}` level-`n` dyadic subcubes of `Q` (`remark_8_2`). -/
abbrev remark_8_2_levelCubes (𝒬 : Set (Set (Euc d))) (n : ℕ) : Set (Set (Euc d)) := levelCubes 𝒬 n

/-- **Remark 8.2**. Revised paper, PDF p. 50.
Printed: the definition of a Whitney decomposition (`remark_8_2_isWhitneyDecomposition`); "The existence of Whitney
decompositions for arbitrary open sets in `ℝ^d` is Theorem 3 in [Ste70]"; "We now dyadically subdivide each `Q_j`, attaining
`2^{nd}` closed cubes at level `n`" (`remark_8_2_levelCubes`).
Lean: correction (ruling W35: the existence claim is false for `Ω = ℝ^d`, where condition 3 cannot hold since
`d(Q, ∅) = ∞`; `remark_8_2_univ`): (1) an open `Ω ⊆ ℝ^d` has a Whitney decomposition **iff `Ω ≠ ℝ^d`** (Stein's hypothesis
`Ωᶜ ≠ ∅`; §8.1 uses only bounded `Ω`), proved here, not assumed ([Ste70], Ch. VI §1; the theorem number is unverified,
AUTHOR-NOTES C19); (2) the level-`n` subdivision of a closed cube `Q` consists of exactly `2^{nd}` closed cubes, contained in
`Q`, of diameter `diam Q / 2^n`, covering `Q`, with pairwise disjoint interiors.
Proof: `Whitney.exists_isWhitneyDecomposition_iff` (Stein's construction: the maximal admissible dyadic cubes,
`Whitney.isWhitneyDecomposition_whitneyCubes`), `Whitney.ncard_subdivision`, `Whitney.sUnion_subdivision`,
`Whitney.pairwise_disjoint_interior_subdivision`, `Whitney.diam_of_mem_subdivision`. -/
theorem remark_8_2 :
    (∀ Ω : Set (Euc d), IsOpen Ω → ((∃ 𝒬, remark_8_2_isWhitneyDecomposition Ω 𝒬) ↔ Ω ≠ univ)) ∧
      ∀ Q : Set (Euc d), IsClosedCube Q → ∀ n : ℕ,
        (subdivision n Q).ncard = 2 ^ (n * d) ∧
        (∀ Q' ∈ subdivision n Q, IsClosedCube Q' ∧ Q' ⊆ Q ∧ Metric.diam Q' = Metric.diam Q / 2 ^ n) ∧
        ⋃₀ subdivision n Q = Q ∧
        (subdivision n Q).Pairwise fun Q₁ Q₂ => Disjoint (interior Q₁) (interior Q₂) := by
  refine ⟨fun Ω hΩ => exists_isWhitneyDecomposition_iff hΩ, ?_⟩
  rintro Q ⟨a, L, hL, rfl⟩ n
  exact ⟨ncard_subdivision hL n, fun Q' hQ' => ⟨isClosedCube_of_mem_subdivision hQ', subset_of_mem_subdivision hQ',
    diam_of_mem_subdivision hL hQ'⟩, sUnion_subdivision hL n, pairwise_disjoint_interior_subdivision hL n⟩

/-- Remark 8.2 is false as printed for `Ω = ℝ^d`: `ℝ^d` has no Whitney decomposition (condition 3 would need
`d(Q, ∅) = ∞ ≤ 4 diam Q`). -/
theorem remark_8_2_univ : ¬ ∃ 𝒬, remark_8_2_isWhitneyDecomposition (univ : Set (Euc d)) 𝒬 :=
  fun ⟨𝒬, h⟩ => not_isWhitneyDecomposition_univ 𝒬 h

/-- The level-`n` subcubes of a Whitney decomposition are closed cubes with pairwise disjoint interiors covering `Ω`
(the subdivision of Remark 8.2, for a whole decomposition). -/
theorem remark_8_2_levelCubes_spec {Ω : Set (Euc d)} {𝒬 : Set (Set (Euc d))}
    (h𝒬 : remark_8_2_isWhitneyDecomposition Ω 𝒬) (n : ℕ) :
    (∀ Q' ∈ remark_8_2_levelCubes 𝒬 n, IsClosedCube Q') ∧ ⋃₀ remark_8_2_levelCubes 𝒬 n = Ω ∧
      (remark_8_2_levelCubes 𝒬 n).Pairwise fun Q₁ Q₂ => Disjoint (interior Q₁) (interior Q₂) :=
  ⟨fun _ hQ' => IsWhitneyDecomposition.isClosedCube_of_mem_levelCubes hQ', h𝒬.sUnion_levelCubes n,
    h𝒬.pairwise_disjoint_interior_levelCubes n⟩

/-! ## Lemmas 8.3–8.7 -/

/-- **Lemma 8.3** (Local Finiteness). Revised paper, PDF p. 50.
Printed: (standing: `Ω ⊆ ℝ^d` bounded open, `{Q_j}` a Whitney decomposition of `Ω`) "Fix a compact set `K ⊆ Ω` and `n ≥ 0`.
Only finitely many cubes `Q^n_j` meet `K`."
Lean: literal. Proof: `Whitney.IsWhitneyDecomposition.finite_levelCubes_inter`: as printed, (8.1)–(8.3): a Whitney cube
meeting `K` has `d(K, Ωᶜ) ≤ 5 diam Q`, so volume `≥ (d(K, Ωᶜ)/(5√d))^d`; the interiors are disjoint inside `Ω`, of finite volume
(`Measure.finite_const_le_meas_of_disjoint_iUnion`); each cube has `2^{nd}` subcubes. -/
theorem lemma_8_3 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {𝒬 : Set (Set (Euc d))}
    (h𝒬 : remark_8_2_isWhitneyDecomposition Ω 𝒬) {K : Set (Euc d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (n : ℕ) :
    {Q ∈ remark_8_2_levelCubes 𝒬 n | (Q ∩ K).Nonempty}.Finite :=
  h𝒬.finite_levelCubes_inter hΩ hΩb hK hKΩ n

/-- **Lemma 8.4**. Revised paper, PDF p. 51.
Printed: (standing setting of §8.1.1) "Let `y ∈ ∂Ω`. Then for each `n` there exists a sequence `{j_k}_{k≥1}` such that
`lim_{k→∞} ‖y - v^n_{j_k}‖ = 0`" (8.5).
Lean: literal: the sequence `{j_k}` is a sequence of level-`n` cubes `Q^n_{j_k}` and `v^n_{j_k} = cubeCenter Q^n_{j_k}`; `∂Ω` is
`frontier Ω` (the standing hypothesis `Ω` bounded is not needed).
Proof: `Whitney.IsWhitneyDecomposition.exists_tendsto_cubeCenter`: points `x_k ∈ Ω` tend to `y`, and the centre of the
level-`n` cube containing `x_k` is within `d(x_k, Ωᶜ)/2^{n+1} ≤ ‖x_k - y‖` of `x_k` ((8.6), (8.8)). -/
theorem lemma_8_4 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {𝒬 : Set (Set (Euc d))}
    (h𝒬 : remark_8_2_isWhitneyDecomposition Ω 𝒬) {y : Euc d} (hy : y ∈ frontier Ω) :
    ∀ n : ℕ, ∃ Q : ℕ → Set (Euc d), (∀ k, Q k ∈ remark_8_2_levelCubes 𝒬 n) ∧
      Tendsto (fun k => ‖y - cubeCenter (Q k)‖) atTop (𝓝 0) :=
  fun n => h𝒬.exists_tendsto_cubeCenter hΩ hy n

/-- **Lemma 8.5**. Revised paper, PDF p. 51.
Printed: (standing setting of §8.1.1, cells (8.4)) "For all `n ≥ 0`, `⋃_{j≥1} P_{v^n_j} = Ω`."
Lean: literal. Proof: `Whitney.IsWhitneyDecomposition.iUnion_voronoiCell_eq`: `⊆` as printed (a cell is convex; if it left
`Ω`, its segment to the centre would meet `∂Ω` at a point `y` of the cell, contradicting Lemma 8.4); `⊇` as printed ((8.8): the
ball `B̄_{‖x - v^n_j‖}(x) ⊆ Ω` meets finitely many cubes by Lemma 8.3, so a nearest centre exists). -/
theorem lemma_8_5 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {𝒬 : Set (Set (Euc d))}
    (h𝒬 : remark_8_2_isWhitneyDecomposition Ω 𝒬) :
    ∀ n : ℕ, ⋃ Q ∈ remark_8_2_levelCubes 𝒬 n, voronoiCell (levelCenters 𝒬 n) (cubeCenter Q) = Ω :=
  fun n => h𝒬.iUnion_voronoiCell_eq hΩ hΩb n

/-- **Proposition 8.6**. Revised paper, PDF p. 51.
Printed: (standing setting of §8.1.1) "For all `n ≥ 0` and `j ≥ 1` we have the bound `diam(P_{v^n_j}) ≤ 10 diam(Q^n_j)`" (8.9).
Lean: literal, with diameters in `ℝ≥0∞` (so the cell is also bounded; `proposition_8_6_diam` is the `ℝ` form); the standing
hypothesis `Ω` bounded is not needed. Proof: `Whitney.IsWhitneyDecomposition.ediam_voronoiCell_le`, the printed chain
(8.10)–(8.14): `‖x - v^n_j‖ ≤ 5 diam(Q^n_j)` on the cell (`norm_sub_cubeCenter_le_five_mul_diam`). -/
theorem proposition_8_6 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {𝒬 : Set (Set (Euc d))}
    (h𝒬 : remark_8_2_isWhitneyDecomposition Ω 𝒬) :
    ∀ n : ℕ, ∀ Q ∈ remark_8_2_levelCubes 𝒬 n,
      Metric.ediam (voronoiCell (levelCenters 𝒬 n) (cubeCenter Q)) ≤ 10 * Metric.ediam Q :=
  fun _ _ hQ => h𝒬.ediam_voronoiCell_le hΩ hQ

/-- Proposition 8.6 with diameters in `ℝ` (the cell is bounded). -/
theorem proposition_8_6_diam {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {𝒬 : Set (Set (Euc d))}
    (h𝒬 : remark_8_2_isWhitneyDecomposition Ω 𝒬) {n : ℕ} {Q : Set (Euc d)} (hQ : Q ∈ remark_8_2_levelCubes 𝒬 n) :
    Bornology.IsBounded (voronoiCell (levelCenters 𝒬 n) (cubeCenter Q)) ∧
      Metric.diam (voronoiCell (levelCenters 𝒬 n) (cubeCenter Q)) ≤ 10 * Metric.diam Q := by
  have h1 := proposition_8_6 hΩ h𝒬 n Q hQ
  obtain ⟨a, L, -, rfl⟩ := IsWhitneyDecomposition.isClosedCube_of_mem_levelCubes hQ
  have hQb := (Metric.isBounded_iff_ediam_ne_top).1 (isBounded_closedCube a L)
  have hfin : Metric.ediam (voronoiCell (levelCenters 𝒬 n) (cubeCenter (closedCube a L))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hQb) h1
  refine ⟨(Metric.isBounded_iff_ediam_ne_top).2 hfin, ?_⟩
  rw [Metric.diam, Metric.diam, ← ENNReal.toReal_ofNat 10, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hQb) h1

/-- **Lemma 8.7**. Revised paper, PDF p. 52.
Printed: (standing setting of §8.1.1) "Fix `K ⊆ Ω` compact and `n ≥ 0`. Only finitely many cells `P_{v^n_j}` meet `K`."
Lean: literal (the cells indexed by their cubes `Q^n_j`). Proof: `Whitney.IsWhitneyDecomposition.finite_voronoiCell_inter`:
by (8.8) and Lemma 8.5 the centre of a cell meeting `K` lies in the compact set `{z : d(z, Ωᶜ) ≥ d(K, Ωᶜ)/2} ⊆ Ω`, which meets
finitely many cubes by Lemma 8.3 (shorter than the printed route through `S_ε` and Proposition 8.6; same statement). -/
theorem lemma_8_7 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {𝒬 : Set (Set (Euc d))}
    (h𝒬 : remark_8_2_isWhitneyDecomposition Ω 𝒬) {K : Set (Euc d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (n : ℕ) :
    {Q ∈ remark_8_2_levelCubes 𝒬 n | (voronoiCell (levelCenters 𝒬 n) (cubeCenter Q) ∩ K).Nonempty}.Finite :=
  h𝒬.finite_voronoiCell_inter hΩ hΩb hK hKΩ n

/-! ## Lemma 8.8 -/

/-- **Lemma 8.8**. Revised paper, PDF p. 52.
Printed: "For a Voronoi tessellation formed from a set of points `V`, `diam(Q_v) ≤ 4 diam(P_v)` for any `v ∈ V`."
Lean: literal: an orthogonal tiling graph `T` whose cells are the Voronoi cells of its vertex set,
`P_v = {x : ‖x - v‖ ≤ ‖x - w‖ ∀ w ∈ V}`; `Q_v` is the star cell (1.2) (`starCell`); diameters in `ℝ≥0∞` (`lemma_8_8_diam`
is the `ℝ` form). Proof: `Whitney.ediam_starCell_le`, as printed (8.17): `‖x - v‖ ≤ 2 diam(P_v)` on `Q_v`; it needs only
`‖y - v‖ = ‖y - w‖` on the contacts, so it also holds for sub-collections of a Voronoi tessellation
(`lemma_8_8_of_isVoronoiTilingOf`, used in Proposition 8.1). -/
theorem lemma_8_8 (T : OrthogonalTiling d) (hT : ∀ v, (T.cell v).carrier = {x | ∀ w, ‖x - T.pos v‖ ≤ ‖x - T.pos w‖})
    (v : T.V) : Metric.ediam (starCell T v) ≤ 4 * Metric.ediam (T.cell v).carrier := by
  have hV : IsVoronoiTilingOf T (range T.pos) := by
    refine ⟨fun w => mem_range_self w, fun w => ?_⟩
    rw [hT w]
    ext x
    simp
  exact ediam_starCell_le hV.hasBisectorContacts v

/-- Lemma 8.8 for a sub-collection of the Voronoi tessellation of a point set `S` (cells `P_v = {x : ‖x - v‖ ≤ ‖x - q‖
∀ q ∈ S}`, vertices in `S`). -/
theorem lemma_8_8_of_isVoronoiTilingOf {T : OrthogonalTiling d} {S : Set (Euc d)} (hT : IsVoronoiTilingOf T S)
    (v : T.V) : Metric.ediam (starCell T v) ≤ 4 * Metric.ediam (T.cell v).carrier :=
  ediam_starCell_le hT.hasBisectorContacts v

/-- Lemma 8.8 with diameters in `ℝ`. -/
theorem lemma_8_8_diam (T : OrthogonalTiling d)
    (hT : ∀ v, (T.cell v).carrier = {x | ∀ w, ‖x - T.pos v‖ ≤ ‖x - T.pos w‖}) (v : T.V) :
    Metric.diam (starCell T v) ≤ 4 * Metric.diam (T.cell v).carrier := by
  have hV : IsVoronoiTilingOf T (range T.pos) := by
    refine ⟨fun w => mem_range_self w, fun w => ?_⟩
    rw [hT w]
    ext x
    simp
  exact diam_starCell_le hV.hasBisectorContacts v

/-! ## Proposition 8.1 -/

/-- Proposition 8.1 in the frozen form of the standing hypotheses of §1.4: the Whitney–Voronoi tilings form a tiling sequence
of `U` (`IsTilingSequenceFor`) with the frozen shape condition and singular set `C`. -/
theorem proposition_8_1_isTilingSequenceFor (hd : 2 ≤ d) {C U : Set (Euc d)} (hC : IsCompact C)
    (hCH : μH[((d - 1 : ℕ) : ℝ)] C = 0) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hCU : C ⊆ U) :
    ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G U ∧ ShapeCondition G ∧ ∀ n, singularSet (G n) = C :=
  ⟨_, isTilingSequenceFor_prop81Tiling (by omega) hC hU hUb hCU hd hCH⟩

/-- **Proposition 8.1**. Revised paper, PDF p. 50.
Printed: let `C` be a compact set in `ℝ^d` with `H^{d-1}(C) = 0` and `U` a bounded open set containing `C`. "There exists a
sequence of orthogonal tiling graphs `{(V_n, E_n)}_{n≥1}` which satisfies the following conditions. For all `n`, `(V_n, E_n)`
covers `U` with zero perimeter at `∞` and has singularity set `C`. The sequence `{(V_n, E_n)}_{n≥1}` satisfies the shape
condition. `lim_{n→∞} sup_{v∈V_n} diam(P_v) = 0`."
Lean: literal (`d ≥ 2` standing, §1.2): an orthogonal tiling graph is a BRG `OrthogonalTiling` that is locally finite as a
graph (`GraphLocallyFinite`, §1.2; its BRG `domain` is `U \ C`); the sequence is indexed by `ℕ`; "covers `U` with zero perimeter
at `∞`" is `definition_1_1`, the singularity set (1.9) `definition_1_1_singularitySet`, the shape condition `definition_1_6`,
`lim_n sup_v diam(P_v) = 0` is `MeshTendsToZero` (the supremum in `ℝ≥0∞`); `H^{d-1} = μH[d-1]`.
Proof: the printed route (`Whitney.isTilingSequenceFor_prop81Tiling`): the Voronoi cells of the level-`n` centres of the
Whitney decomposition of `V \ C`, `V = {x : d(x, U) < 1} ⋑ U`, that meet `U` (`Whitney.prop81Tiling`); the cells are convex
polytopes (`Whitney.IsWhitneyDecomposition.cellPolytope`, used without proof in the paper); Step 1 mesh (8.18), Step 2 shape
(8.20)–(8.21) with Lemma 8.8 and Proposition 8.6, Step 3 singular set (Lemmas 8.4, 8.7, (8.22); `C` has empty interior since
`H^{d-1}(C) = 0`), Step 4 zero perimeter ((8.23)–(8.26), with the constant `7^d` in place of `241^d`); then
`definition_1_1_iff`, `definition_1_6_iff`. -/
theorem proposition_8_1 (hd : 2 ≤ d) {C U : Set (Euc d)} (hC : IsCompact C) (hCH : μH[((d - 1 : ℕ) : ℝ)] C = 0)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hCU : C ⊆ U) :
    ∃ G : ℕ → OrthogonalTiling d, (∀ n, GraphLocallyFinite (G n)) ∧
      (∀ n, definition_1_1 (G n) U ∧ definition_1_1_singularitySet (G n) = C) ∧
      definition_1_6 G ∧ MeshTendsToZero G := by
  obtain ⟨G, hG, hshape, hX⟩ := proposition_8_1_isTilingSequenceFor hd hC hCH hU hUb hCU
  exact ⟨G, hG.locallyFinite, fun n => ⟨(definition_1_1_iff hd (G n) U).2 (hG.covers n), hX n⟩,
    (definition_1_6_iff hG.bounded).2 hshape, hG.mesh⟩

end ParameterizedWalk.Paper
