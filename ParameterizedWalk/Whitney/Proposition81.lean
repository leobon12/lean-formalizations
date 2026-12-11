import ParameterizedWalk.Whitney.Tiling
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Proposition 8.1: infinite tilings from Whitney decompositions (packet PW2-W)

Revised paper (7 Dec 2026), Proposition 8.1 and its proof, PDF pp. 50, 52–53: for `C ⊆ ℝ^d` compact with `H^{d-1}(C) = 0`
and `U` bounded open with `C ⊆ U`, the tilings `(V_n[U], E_n[U])` of the Voronoi cells of the level-`n` centres of a Whitney
decomposition of `V \ C` (`U ⋐ V`) that meet `U` have singular set `C`, cover `U` with zero perimeter at `∞`, satisfy the
shape condition, and their mesh tends to `0`.

Here `V = U_1 = {x : d(x, U) < 1}` and `Ω = whitneyDomain C U = V \ C`, with the Whitney decomposition `whitneyCubes Ω`
(Remark 8.2, `Existence.lean`). Steps of the printed proof:

* Step 1 (mesh): `IsWhitneyDecomposition.mesh_restrictedTiling_le` (`ε_n ≤ 10 diam Ω/2^n`);
* Step 2 (shape): `IsWhitneyDecomposition.ediam_starCell_le_mul_volume_rpow`;
* Step 3 (singular set): `C ⊆ X` by Lemma 8.4 (`mem_singularSet_of_mem_frontier`: `C ⊆ ∂Ω` because `C` has empty
  interior, `interior_eq_empty_of_hausdorffMeasure_eq_zero`); `X ⊆ C` because a ball inside `Ω` meets finitely many
  cells (Lemma 8.7, `notMem_singularSet_of_mem`), and the cells meeting `U` lie in the compact set
  `Ū ∪ ⋃_{P_v ∩ ∂U ≠ ∅} P_v ⊆ V` (8.22) (`notMem_singularSet_of_notMem`);
* Step 4 (zero perimeter): a cover of `C` by balls `B_{r_j/2}(x_j)` meeting `C` with `∑ Vol_d(B_{r_j})/r_j ≤ δ`; by Lemma 8.8
  and (8.8), `Q_v ⊆ B̄_{4 d(v, Ωᶜ)}(v) ⊆ B̄_{6 r_j}(v)` for `v ∈ B_{r_j}(x_j)` ((8.24), (8.25)), so
  `\widetilde{B_{r_j}(x_j)} ∪ B_{r_j}(x_j) ⊆ B̄_{7 r_j}(x_j)` and the sum (1.10) is at most `7^d δ` ((8.26)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk.Whitney

open BouRabeeGwynne

variable {d : ℕ}

/-! ## The singular set of a restricted tiling -/

namespace IsWhitneyDecomposition

variable {Ω : Set (Euc d)} {𝒬 : Set (Set (Euc d))} (h : IsWhitneyDecomposition Ω 𝒬) (hΩ : IsOpen Ω)
  (hΩb : Bornology.IsBounded Ω) {n : ℕ} (U : Set (Euc d))
include h hΩ hΩb

/-- A point of `Ω` is not singular: a closed ball about it inside `Ω` meets finitely many cells (Lemma 8.7). -/
lemma notMem_singularSet_of_mem {x : Euc d} (hx : x ∈ Ω) : x ∉ singularSet (h.restrictedTiling hΩ hΩb n U) := by
  intro hX
  have hpos := h.infDist_pos hΩ hx
  have hKΩ : closedBall x (infDist x Ωᶜ / 2) ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have h1 : infDist x Ωᶜ ≤ dist x z := infDist_le_dist_of_mem hzΩ
    rw [mem_closedBall, dist_comm] at hz
    linarith
  refine hX (infDist x Ωᶜ / 2) (by positivity) (((h.finite_centers_cell_inter hΩ hΩb (isCompact_closedBall _ _)
    hKΩ n).preimage Subtype.val_injective.injOn).subset ?_)
  rintro v ⟨z, hzv, hz⟩
  exact ⟨v.2.1, z, hzv, ball_subset_closedBall hz⟩

/-- **A boundary point of `Ω` inside `U` is singular** (Lemma 8.4): the centres accumulate at it, and the cells of the
centres inside `U` belong to the tiling. -/
lemma mem_singularSet_of_mem_frontier (hU : IsOpen U) {y : Euc d} (hy : y ∈ frontier Ω) (hyU : y ∈ U) :
    y ∈ singularSet (h.restrictedTiling hΩ hΩb n U) := by
  intro ε hε hfin
  set T := h.restrictedTiling hΩ hΩb n U with hT
  set A := {v : T.V | ((T.cell v).carrier ∩ ball y ε).Nonempty} with hA
  have hyΩ : y ∉ Ω := fun hyΩ => (hΩ.inter_frontier_eq.subset ⟨hyΩ, hy⟩ : y ∈ (∅ : Set (Euc d)))
  -- the finitely many positions of `A` stay away from `y`
  have hPA : IsClosed (T.pos '' A) := (hfin.image _).isClosed
  have hyPA : y ∉ T.pos '' A := by
    rintro ⟨v, -, hv⟩
    exact hyΩ (hv ▸ h.levelCenters_subset v.2.1)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hPA.isOpen_compl y hyPA
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU y hyU
  obtain ⟨Q, hQ, hlim⟩ := h.exists_tendsto_cubeCenter hΩ hy n
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (lt_min (lt_min hδ hε) hr))).exists
  set c := cubeCenter (Q k) with hc
  have hck : dist c y < min (min δ ε) r := by rwa [dist_eq_norm, norm_sub_rev]
  have hcU : c ∈ U := hrU (by rw [mem_ball]; exact hck.trans_le (min_le_right _ _))
  have hcS : c ∈ levelCenters 𝒬 n := ⟨Q k, hQ k, rfl⟩
  let v : T.V := ⟨c, hcS, c, self_mem_voronoiCell _ c, hcU⟩
  have hvA : v ∈ A := ⟨c, self_mem_voronoiCell _ c, by
    rw [mem_ball]
    exact hck.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  exact hδsub (by rw [mem_ball]; exact hck.trans_le ((min_le_left _ _).trans (min_le_left _ _))) ⟨v, hvA, rfl⟩

/-- A point at positive distance from a compact set containing all the cells is not singular. -/
lemma notMem_singularSet_of_subset {K : Set (Euc d)} (hK : IsClosed K)
    (hcells : ∀ v, ((h.restrictedTiling hΩ hΩb n U).cell v).carrier ⊆ K) {x : Euc d} (hx : x ∉ K) :
    x ∉ singularSet (h.restrictedTiling hΩ hΩb n U) := by
  intro hX
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hx
  refine hX ε hε (Set.finite_empty.subset ?_)
  rintro v ⟨z, hzv, hz⟩
  exact hεsub hz (hcells v hzv)

end IsWhitneyDecomposition

/-! ## The setting of Proposition 8.1 -/

/-- `H^{d-1}(C) = 0` implies that `C` has empty interior (`d ≥ 1`): an open ball has Hausdorff dimension `d`. -/
lemma interior_eq_empty_of_hausdorffMeasure_eq_zero (hd : 1 ≤ d) {C : Set (Euc d)}
    (hCH : μH[((d - 1 : ℕ) : ℝ)] C = 0) : interior C = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  have hdim : dimH (interior C) = (d : ℝ≥0∞) := by
    rw [Real.dimH_of_mem_nhds (isOpen_interior.mem_nhds hx), finrank_euclideanSpace_fin]
  have hlt : (((d - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) < dimH (interior C) := by
    rw [hdim, ENNReal.coe_natCast, Nat.cast_lt]
    omega
  have hinf : μH[(((d - 1 : ℕ) : ℝ≥0) : ℝ)] (interior C) = ∞ := hausdorffMeasure_of_lt_dimH hlt
  rw [NNReal.coe_natCast] at hinf
  have hmono : μH[((d - 1 : ℕ) : ℝ)] (interior C) ≤ μH[((d - 1 : ℕ) : ℝ)] C := measure_mono interior_subset
  rw [hinf, hCH] at hmono
  exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.1 hmono)

/-- The open set `Ω = V \ C` of the proof of Proposition 8.1, with `V = U_1 = {x : d(x, U) < 1}` (so `U ⋐ V`). -/
def whitneyDomain (C U : Set (Euc d)) : Set (Euc d) := thickening 1 U \ C

variable {C U : Set (Euc d)}

lemma isOpen_whitneyDomain (hC : IsClosed C) : IsOpen (whitneyDomain C U) :=
  isOpen_thickening.sdiff hC

lemma isBounded_whitneyDomain (hUb : Bornology.IsBounded U) : Bornology.IsBounded (whitneyDomain C U) :=
  hUb.thickening.subset sdiff_subset

lemma whitneyDomain_ne_univ (hd : 1 ≤ d) (hUb : Bornology.IsBounded U) : whitneyDomain C U ≠ univ := by
  intro h
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hb := isBounded_whitneyDomain (C := C) hUb
  rw [h] at hb
  exact NormedSpace.unbounded_univ ℝ (Euc d) hb

lemma inter_whitneyDomain : U ∩ whitneyDomain C U = U \ C := by
  ext x
  exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, self_subset_thickening one_pos U hx.1, hx.2⟩⟩

lemma subset_frontier_whitneyDomain (hd : 1 ≤ d) (hCH : μH[((d - 1 : ℕ) : ℝ)] C = 0) (hCU : C ⊆ U) :
    C ⊆ frontier (whitneyDomain C U) := by
  intro y hy
  have hint := interior_eq_empty_of_hausdorffMeasure_eq_zero hd hCH
  refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_, fun hyi => (interior_subset hyi).2 hy⟩
  have hyV : y ∈ thickening 1 U := self_subset_thickening one_pos U (hCU hy)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 isOpen_thickening y hyV
  by_contra hcon
  push Not at hcon
  have hsub : ball y (min ε r) ⊆ C := by
    intro z hz
    by_contra hzC
    have hzV : z ∈ thickening 1 U := hrV (ball_subset_ball (min_le_right _ _) hz)
    have := hcon z ⟨hzV, hzC⟩
    rw [mem_ball, dist_comm] at hz
    exact absurd (hz.trans_le (min_le_left _ _)) (not_lt.2 this)
  have : y ∈ interior C := mem_interior.2 ⟨_, hsub, isOpen_ball, mem_ball_self (lt_min hε hr)⟩
  rw [hint] at this
  exact this

lemma frontier_subset_whitneyDomain (hU : IsOpen U) (hCU : C ⊆ U) : frontier U ⊆ whitneyDomain C U := by
  intro x hx
  refine ⟨closure_subset_thickening one_pos U (frontier_subset_closure hx), fun hxC => ?_⟩
  exact (hU.inter_frontier_eq.subset ⟨hCU hxC, hx⟩ : x ∈ (∅ : Set (Euc d)))

/-- The Whitney decomposition of `Ω = V \ C`. -/
lemma isWhitneyDecomposition_whitneyDomain (hd : 1 ≤ d) (hC : IsClosed C) (hUb : Bornology.IsBounded U) :
    IsWhitneyDecomposition (whitneyDomain C U) (whitneyCubes (whitneyDomain C U)) :=
  isWhitneyDecomposition_whitneyCubes (isOpen_whitneyDomain hC) (whitneyDomain_ne_univ hd hUb)

/-- **The tilings of Proposition 8.1**: `(V_n[U], E_n[U])` for the level-`n` subdivision of the Whitney decomposition of
`V \ C`. -/
noncomputable def prop81Tiling (hd : 1 ≤ d) (hC : IsClosed C) (hUb : Bornology.IsBounded U) (n : ℕ) :
    OrthogonalTiling d :=
  (isWhitneyDecomposition_whitneyDomain hd hC hUb).restrictedTiling (isOpen_whitneyDomain hC)
    (isBounded_whitneyDomain hUb) n U

section Prop81

variable (hd : 1 ≤ d) (hC : IsCompact C) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hCU : C ⊆ U)
include hd hC hU hUb hCU

/-- **Step 3**: the singular set of every `(V_n[U], E_n[U])` is `C`. -/
theorem singularSet_prop81Tiling (hCH : μH[((d - 1 : ℕ) : ℝ)] C = 0) (n : ℕ) :
    singularSet (prop81Tiling hd hC.isClosed hUb n) = C := by
  set h := isWhitneyDecomposition_whitneyDomain hd hC.isClosed hUb
  have hΩ := isOpen_whitneyDomain (U := U) hC.isClosed
  have hΩb := isBounded_whitneyDomain (C := C) hUb
  refine subset_antisymm (fun x hx => ?_) fun y hy =>
    h.mem_singularSet_of_mem_frontier hΩ hΩb U hU (subset_frontier_whitneyDomain hd hCH hCU hy) (hCU hy)
  by_contra hxC
  by_cases hxV : x ∈ thickening 1 U
  · exact h.notMem_singularSet_of_mem hΩ hΩb U ⟨hxV, hxC⟩ hx
  -- the cells meeting `U` lie in the compact set `Ū ∪ ⋃_{P_v ∩ ∂U ≠ ∅} P_v ⊆ V` (8.22)
  set S := levelCenters (whitneyCubes (whitneyDomain C U)) n with hS
  have hfr : IsCompact (frontier U) := hUb.closure.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans subset_closure)
  set B := {p | p ∈ S ∧ (voronoiCell S p ∩ frontier U).Nonempty} with hB
  have hBfin : B.Finite := h.finite_centers_cell_inter hΩ hΩb hfr (frontier_subset_whitneyDomain hU hCU) n
  set K := closure U ∪ ⋃ p ∈ B, voronoiCell S p with hK
  have hKc : IsCompact K := hUb.isCompact_closure.union
    (hBfin.isCompact_biUnion fun p hp => h.isCompact_voronoiCell hΩ hΩb hp.1)
  have hcells : ∀ v, ((prop81Tiling hd hC.isClosed hUb n).cell v).carrier ⊆ K := by
    intro v
    have hvS : (prop81Tiling hd hC.isClosed hUb n).pos v ∈ S := v.2.1
    have hvU : (voronoiCell S ((prop81Tiling hd hC.isClosed hUb n).pos v) ∩ U).Nonempty := v.2.2
    change voronoiCell S ((prop81Tiling hd hC.isClosed hUb n).pos v) ⊆ K
    by_cases hsub : voronoiCell S ((prop81Tiling hd hC.isClosed hUb n).pos v) ⊆ U
    · exact hsub.trans (subset_closure.trans subset_union_left)
    · rw [hK]
      refine subset_union_of_subset_right (subset_iUnion₂_of_subset (t := fun p (_ : p ∈ B) => voronoiCell S p)
        ((prop81Tiling hd hC.isClosed hUb n).pos v) ⟨hvS, ?_⟩ le_rfl) _
      obtain ⟨z, hzv, hzU⟩ := hvU
      obtain ⟨w, hwP, hwU⟩ := not_subset.1 hsub
      exact inter_frontier_nonempty_of_isPreconnected (convex_voronoiCell S _).isPreconnected hU
        ⟨z, hzv, hzU⟩ ⟨w, hwP, hwU⟩
  have hxK : x ∉ K := by
    rintro (hxU | hxB)
    · exact hxV (closure_subset_thickening one_pos U hxU)
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxB
      exact hxV (h.voronoiCell_subset hΩ hp.1 hxp).1
  exact h.notMem_singularSet_of_subset hΩ hΩb U hKc.isClosed hcells hxK hx

/-- **Step 4, (8.23)–(8.26)**: zero perimeter at `∞` (frozen form). -/
theorem zeroPerimeterAtInfinity_prop81Tiling (hd2 : 2 ≤ d) (hCH : μH[((d - 1 : ℕ) : ℝ)] C = 0) (n : ℕ) :
    ZeroPerimeterAtInfinity (prop81Tiling hd hC.isClosed hUb n) := by
  set h := isWhitneyDecomposition_whitneyDomain hd hC.isClosed hUb
  have hΩ := isOpen_whitneyDomain (U := U) hC.isClosed
  have hΩb := isBounded_whitneyDomain (C := C) hUb
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set T := prop81Tiling hd hC.isClosed hUb n with hT
  intro ε hε
  set A : ℝ≥0∞ := (7 : ℝ≥0∞) ^ d with hA
  have hA0 : A ≠ 0 := pow_ne_zero _ (by norm_num)
  have hAt : A ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  obtain ⟨x, r, hr, hcov, hsum⟩ :=
    Revised.ballCoverCondition_of_hausdorffMeasure_eq_zero hd2 hCH (ε / A.toReal)
      (div_pos hε (ENNReal.toReal_pos hA0 hAt))
  classical
  let r' : ℕ → ℝ≥0 := fun j => if (ball (x j) (r j / 2) ∩ C).Nonempty then (r j).toNNReal else 0
  refine ⟨x, r', ?_, ?_⟩
  · rw [singularSet_prop81Tiling hd hC hU hUb hCU hCH n]
    intro c hc
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hc)
    have hmeet : (ball (x j) (r j / 2) ∩ C).Nonempty := ⟨c, hj, hc⟩
    refine mem_iUnion.2 ⟨j, ?_⟩
    simp only [r', hmeet, ↓reduceIte, Real.coe_toNNReal _ (hr j).le]
    exact hj
  · -- each term is at most `7^d Vol(B_{r_j}(x_j))/r_j`
    have hterm : ∀ j, volume (tildeRegion T (ball (x j) (r' j)) ∪ ball (x j) (r' j)) / (r' j : ℝ≥0∞) ≤
        A * (volume (ball (x j) (r j)) / ENNReal.ofReal (r j)) := by
      intro j
      by_cases hmeet : (ball (x j) (r j / 2) ∩ C).Nonempty
      · have hrj : ((r' j : ℝ≥0) : ℝ) = r j := by
          simp only [r', hmeet, ↓reduceIte, Real.coe_toNNReal _ (hr j).le]
        have hrj' : ((r' j : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r j) := by
          rw [← hrj, ENNReal.ofReal_coe_nnreal]
        rw [hrj, hrj', ← mul_div_assoc]
        refine ENNReal.div_le_div_right ?_ _
        obtain ⟨c, hcb, hcC⟩ := hmeet
        -- the tilde region lies in `B̄_{7 r_j}(x_j)`
        have hsub : tildeRegion T (ball (x j) (r j)) ∪ ball (x j) (r j) ⊆ closedBall (x j) (7 * r j) := by
          refine union_subset ?_ (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr j])))
          refine iUnion₂_subset fun v hv => ?_
          have hv' : dist (T.pos v) (x j) < r j := hv
          have h1 := h.starCell_restrictedTiling_subset hΩ hΩb U v
          have h2 : infDist (T.pos v) (whitneyDomain C U)ᶜ ≤ infDist (T.pos v) C :=
            infDist_le_infDist_of_subset (fun z hz hzΩ => hzΩ.2 hz) ⟨c, hcC⟩
          have h3 : infDist (T.pos v) C ≤ dist (T.pos v) c := infDist_le_dist_of_mem hcC
          have h4 : dist (T.pos v) c ≤ dist (T.pos v) (x j) + dist (x j) c := dist_triangle _ _ _
          have h5 : dist (x j) c < r j / 2 := by rw [dist_comm]; exact hcb
          intro z hz
          have h6 : dist z (T.pos v) ≤ 4 * infDist (T.pos v) (whitneyDomain C U)ᶜ := h1 hz
          rw [mem_closedBall]
          have h7 : dist z (x j) ≤ dist z (T.pos v) + dist (T.pos v) (x j) := dist_triangle _ _ _
          linarith
        calc volume (tildeRegion T (ball (x j) (r j)) ∪ ball (x j) (r j))
            ≤ volume (closedBall (x j) (7 * r j)) := measure_mono hsub
          _ = A * volume (ball (x j) (r j)) := by
            rw [Measure.addHaar_closedBall _ _ (by linarith [hr j]), Measure.addHaar_ball _ _ (hr j).le, mul_pow,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), hA, mul_assoc]
            norm_num
      · have hr0 : r' j = 0 := by simp only [r', hmeet, ↓reduceIte]
        rw [hr0]
        simp [tildeRegion, starRegion, OrthogonalTiling.interiorVertices]
    calc ∑' j, volume (tildeRegion T (ball (x j) (r' j)) ∪ ball (x j) (r' j)) / (r' j : ℝ≥0∞)
        ≤ ∑' j, A * (volume (ball (x j) (r j)) / ENNReal.ofReal (r j)) := ENNReal.tsum_le_tsum hterm
      _ = A * ∑' j, volume (ball (x j) (r j)) / ENNReal.ofReal (r j) := ENNReal.tsum_mul_left
      _ ≤ A * ENNReal.ofReal (ε / A.toReal) := by gcongr
      _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hA0 hAt), ENNReal.ofReal_toReal hAt,
          ENNReal.mul_div_cancel hA0 hAt]

/-- **Proposition 8.1, as a tiling sequence**: the Whitney–Voronoi tilings form a tiling sequence of `U` (frozen
`IsTilingSequenceFor`: locally finite, domain `U \ X_n`, covering `U` with zero perimeter at `∞`, bounded, mesh `→ 0`), with
the shape condition and singular set `C`. -/
theorem isTilingSequenceFor_prop81Tiling (hd2 : 2 ≤ d) (hCH : μH[((d - 1 : ℕ) : ℝ)] C = 0) :
    IsTilingSequenceFor (prop81Tiling hd hC.isClosed hUb) U ∧ ShapeCondition (prop81Tiling hd hC.isClosed hUb) ∧
      ∀ n, singularSet (prop81Tiling hd hC.isClosed hUb n) = C := by
  set h := isWhitneyDecomposition_whitneyDomain hd hC.isClosed hUb
  have hΩ := isOpen_whitneyDomain (U := U) hC.isClosed
  have hΩb := isBounded_whitneyDomain (C := C) hUb
  have hX := singularSet_prop81Tiling hd hC hU hUb hCU hCH
  refine ⟨⟨fun n => h.graphLocallyFinite_restrictedTiling hΩ hΩb U, fun n => ?_, fun n => ⟨?_,
    zeroPerimeterAtInfinity_prop81Tiling hd hC hU hUb hCU hd2 hCH n⟩, fun n =>
    h.isBounded_iUnion_cell_restrictedTiling hΩ hΩb U, ?_⟩, ?_, hX⟩
  · -- the domain
    rw [hX n]
    exact inter_whitneyDomain
  · -- covering
    rw [hX n]
    intro z hz
    exact (prop81Tiling hd hC.isClosed hUb n).cells_cover_domain (by
      change z ∈ U ∩ whitneyDomain C U
      rw [inter_whitneyDomain]
      exact hz)
  · -- the mesh tends to zero
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (10 * Metric.diam (whitneyDomain C U) / 2 ^ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 10 * Metric.diam (whitneyDomain C U) * (1 / 2) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (10 * Metric.diam (whitneyDomain C U))
      have h2 := ENNReal.tendsto_ofReal h1
      rw [ENNReal.ofReal_zero] at h2
      refine h2.congr fun n => ?_
      congr 1
      rw [one_div, inv_pow, div_eq_mul_inv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      fun n => h.mesh_restrictedTiling_le hΩ hΩb U
  · -- the shape condition
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    have hω0 : volume (ball (0 : Euc d) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
    have hωt : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hdinv : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
    have hW0 : volume (ball (0 : Euc d) 1) ^ (d : ℝ)⁻¹ ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hω0, hωt, hdinv]
    have hW : 0 < (volume (ball (0 : Euc d) 1) ^ (d : ℝ)⁻¹).toReal :=
      ENNReal.toReal_pos hW0 (ENNReal.rpow_ne_top_of_nonneg hdinv.le hωt)
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
    exact ⟨_, (d : ℝ)⁻¹, by positivity, hdinv, fun n v => h.ediam_starCell_le_mul_volume_rpow hΩ hΩb U hd v⟩

end Prop81

end ParameterizedWalk.Whitney
