import ParameterizedWalk.Whitney.Cells
import ParameterizedWalk.Whitney.Voronoi
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Revised.HausdorffBalls

/-!
# The Whitney–Voronoi tilings of Proposition 8.1 (packet PW2-W)

Revised paper (7 Dec 2026), proof of Proposition 8.1, PDF pp. 52–53. For a Whitney decomposition `𝒬` of a bounded open
`Ω`, `restrictedTiling h hΩ hΩb n U` is the orthogonal tiling graph `(V_n[U], E_n[U])`: the Voronoi cells (8.4) of the level-`n`
centres that meet `U` (vertices `cellsMeetingCenters 𝒬 n U`), with BRG domain `U ∩ Ω`. General facts:

* `isVoronoiTilingOf_restrictedTiling` (cells = Voronoi cells of all level-`n` centres), so Lemma 8.8 applies;
* `graphLocallyFinite_restrictedTiling` (Lemma 8.7), `mesh_restrictedTiling_le` (Step 1, (8.18): `ε_n ≤ 10 diam Ω/2^n`);
* `starCell_restrictedTiling_subset`: `Q_v ⊆ B̄_{4 d(v, Ωᶜ)}(v)` (Lemma 8.8 and (8.8));
* `ediam_starCell_le_mul_volume_rpow`: the shape inequality (Step 2, (8.20)–(8.21)) with `α = 1/d` and a constant depending
  only on `d`.

Then, for `C` compact with `H^{d-1}(C) = 0`, `U` bounded open, `C ⊆ U`, `V = U_1` (the `1`-thickening, `U ⋐ V`) and
`Ω = V \ C` (`exists_whitneyTilings`): the tilings have singular set `C` (Step 3), cover `U` with zero perimeter at `∞` (Step 4,
from a cover of `C` by balls with `∑ r_j^{d-1}` small, `Revised.ballCoverCondition_of_hausdorffMeasure_eq_zero`), satisfy the
shape condition and have mesh tending to `0`: `IsTilingSequenceFor G U ∧ ShapeCondition G ∧ ∀ n, singularSet (G n) = C`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParameterizedWalk.Whitney

open BouRabeeGwynne

variable {d : ℕ}

/-- `V_n[U]`: the level-`n` centres whose cells meet `U`. -/
def cellsMeetingCenters (𝒬 : Set (Set (Euc d))) (n : ℕ) (U : Set (Euc d)) : Set (Euc d) :=
  {p | p ∈ levelCenters 𝒬 n ∧ (voronoiCell (levelCenters 𝒬 n) p ∩ U).Nonempty}

namespace IsWhitneyDecomposition

variable {Ω : Set (Euc d)} {𝒬 : Set (Set (Euc d))} (h : IsWhitneyDecomposition Ω 𝒬) (hΩ : IsOpen Ω)
  (hΩb : Bornology.IsBounded Ω) {n : ℕ}
include h hΩ hΩb

/-- The centres whose cells meet a compact `K ⊆ Ω` are finitely many (Lemma 8.7). -/
lemma finite_centers_cell_inter {K : Set (Euc d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (n : ℕ) :
    {p | p ∈ levelCenters 𝒬 n ∧ (voronoiCell (levelCenters 𝒬 n) p ∩ K).Nonempty}.Finite := by
  refine ((h.finite_voronoiCell_inter hΩ hΩb hK hKΩ n).image cubeCenter).subset ?_
  rintro p ⟨⟨Q', hQ', rfl⟩, hpK⟩
  exact ⟨Q', ⟨hQ', hpK⟩, rfl⟩

/-- **The tiling graph `(V_n[U], E_n[U])`** of the proof of Proposition 8.1: the Voronoi cells of the level-`n` centres
that meet `U`, as a BRG orthogonal tiling with domain `U ∩ Ω`. -/
noncomputable def restrictedTiling (n : ℕ) (U : Set (Euc d)) : OrthogonalTiling d where
  V := cellsMeetingCenters 𝒬 n U
  pos := Subtype.val
  pos_injective := Subtype.val_injective
  cell p := h.cellPolytope hΩ hΩb p.2.1
  domain := U ∩ Ω
  pos_mem_interior p := h.mem_interior_voronoiCell' p.2.1
  interiors_pairwise_disjoint p q hpq :=
    disjoint_interior_voronoiCell hΩb p.2.1 q.2.1 (fun e => hpq (Subtype.ext e)) (h.voronoiCell_subset hΩ p.2.1)
      (h.voronoiCell_subset hΩ q.2.1)
  cells_cover_domain x hx := by
    obtain ⟨Q', hQ', hxP⟩ := h.exists_mem_voronoiCell hΩ hΩb hx.2 n
    exact mem_iUnion.2 ⟨⟨cubeCenter Q', ⟨Q', hQ', rfl⟩, x, hxP, hx.1⟩, hxP⟩
  locallyFinite K hK hKsub := by
    refine ((h.finite_centers_cell_inter hΩ hΩb hK (hKsub.trans inter_subset_right) n).preimage
      Subtype.val_injective.injOn).subset ?_
    intro v hv
    exact ⟨v.2.1, hv⟩
  orthogonal := by
    intro v w _ x y hx hy
    exact inner_sub_eq_zero_of_mem_voronoiCell v.2.1 w.2.1 hx hy

variable (U : Set (Euc d))

lemma restrictedTiling_cell (v : (h.restrictedTiling hΩ hΩb n U).V) :
    ((h.restrictedTiling hΩ hΩb n U).cell v).carrier =
      voronoiCell (levelCenters 𝒬 n) ((h.restrictedTiling hΩ hΩb n U).pos v) := rfl

lemma restrictedTiling_pos_mem (v : (h.restrictedTiling hΩ hΩb n U).V) :
    (h.restrictedTiling hΩ hΩb n U).pos v ∈ levelCenters 𝒬 n := v.2.1

lemma restrictedTiling_domain : (h.restrictedTiling hΩ hΩb n U).domain = U ∩ Ω := rfl

lemma isVoronoiTilingOf_restrictedTiling :
    IsVoronoiTilingOf (h.restrictedTiling hΩ hΩb n U) (levelCenters 𝒬 n) :=
  ⟨fun v => v.2.1, fun _ => rfl⟩

lemma cell_restrictedTiling_subset (v : (h.restrictedTiling hΩ hΩb n U).V) :
    ((h.restrictedTiling hΩ hΩb n U).cell v).carrier ⊆ Ω :=
  h.voronoiCell_subset hΩ v.2.1

lemma isBounded_iUnion_cell_restrictedTiling :
    Bornology.IsBounded (⋃ v, ((h.restrictedTiling hΩ hΩb n U).cell v).carrier) :=
  hΩb.subset (iUnion_subset fun v => h.cell_restrictedTiling_subset hΩ hΩb U v)

/-- **Finite degrees** (Lemma 8.7 applied to the compact cell `P_v ⊆ Ω`). -/
theorem graphLocallyFinite_restrictedTiling : GraphLocallyFinite (h.restrictedTiling hΩ hΩb n U) := by
  intro v
  refine ((h.finite_centers_cell_inter hΩ hΩb ((h.restrictedTiling hΩ hΩb n U).cell v).compact
    (h.cell_restrictedTiling_subset hΩ hΩb U v) n).preimage Subtype.val_injective.injOn).subset ?_
  rintro w ⟨-, ⟨z, hzv, hzw⟩, -⟩
  exact ⟨w.2.1, z, hzw, hzv⟩

/-- **Step 1, (8.18)**: the mesh is at most `10 diam Ω / 2^n`. -/
theorem mesh_restrictedTiling_le :
    (h.restrictedTiling hΩ hΩb n U).mesh ≤ ENNReal.ofReal (10 * Metric.diam Ω / 2 ^ n) := by
  refine iSup_le fun v => ?_
  obtain ⟨Q', hQ', hv⟩ := v.2.1
  obtain ⟨Q, hQ, hsub, hdiam⟩ := diam_of_mem_levelCubes hQ'
  have h1 := h.ediam_voronoiCell_le hΩ hQ'
  rw [hv] at h1
  have hQb := (isClosedCube_of_mem_levelCubes hQ')
  obtain ⟨b, s, hs, hbs⟩ := hQb
  have hQ'b : Bornology.IsBounded Q' := hbs ▸ isBounded_closedCube b s
  rw [← ENNReal.ofReal_toReal ((Metric.isBounded_iff_ediam_ne_top).1 hQ'b), ← ENNReal.ofReal_ofNat 10,
    ← ENNReal.ofReal_mul (by norm_num)] at h1
  change ENNReal.ofReal (Metric.diam (voronoiCell (levelCenters 𝒬 n) ((h.restrictedTiling hΩ hΩb n U).pos v))) ≤ _
  rw [Metric.diam]
  refine (ENNReal.ofReal_toReal_le).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  have h2 : Metric.diam Q ≤ Metric.diam Ω := Metric.diam_mono (h.subset hQ) hΩb
  change 10 * Metric.diam Q' ≤ _
  rw [hdiam, mul_div_assoc]
  gcongr

/-- The cells of the restricted tiling have diameter at most `2 d(v, Ωᶜ)`. -/
lemma diam_cell_restrictedTiling_le (v : (h.restrictedTiling hΩ hΩb n U).V) :
    Metric.diam ((h.restrictedTiling hΩ hΩb n U).cell v).carrier ≤
      2 * infDist ((h.restrictedTiling hΩ hΩb n U).pos v) Ωᶜ := by
  have h0 := infDist_nonneg (x := (h.restrictedTiling hΩ hΩb n U).pos v) (s := Ωᶜ)
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
  have h1 : ‖x - (h.restrictedTiling hΩ hΩb n U).pos v‖ ≤ infDist ((h.restrictedTiling hΩ hΩb n U).pos v) Ωᶜ :=
    h.norm_sub_le_infDist_center hΩ v.2.1 hx
  have h2 : ‖y - (h.restrictedTiling hΩ hΩb n U).pos v‖ ≤ infDist ((h.restrictedTiling hΩ hΩb n U).pos v) Ωᶜ :=
    h.norm_sub_le_infDist_center hΩ v.2.1 hy
  have h3 : dist x y ≤ ‖x - (h.restrictedTiling hΩ hΩb n U).pos v‖ + ‖y - (h.restrictedTiling hΩ hΩb n U).pos v‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y]
    exact dist_triangle _ _ _
  linarith

/-- **`Q_v ⊆ B̄_{4 d(v, Ωᶜ)}(v)`** (Lemma 8.8 and (8.8)). -/
lemma starCell_restrictedTiling_subset (v : (h.restrictedTiling hΩ hΩb n U).V) :
    starCell (h.restrictedTiling hΩ hΩb n U) v ⊆ closedBall ((h.restrictedTiling hΩ hΩb n U).pos v)
      (4 * infDist ((h.restrictedTiling hΩ hΩb n U).pos v) Ωᶜ) := by
  refine (starCell_subset_closedBall (h.isVoronoiTilingOf_restrictedTiling hΩ hΩb U).hasBisectorContacts v).trans ?_
  refine closedBall_subset_closedBall ?_
  have := h.diam_cell_restrictedTiling_le hΩ hΩb U v
  change 2 * Metric.diam ((h.restrictedTiling hΩ hΩb n U).cell v).carrier ≤ _
  linarith

/-- **Step 2, (8.20)–(8.21)**: the shape inequality `diam Q_v ≤ C Vol_d(Q_v)^{1/d}`, `C = 160 √d / ω_d^{1/d}`. -/
theorem ediam_starCell_le_mul_volume_rpow (hd : 1 ≤ d) (v : (h.restrictedTiling hΩ hΩb n U).V) :
    Metric.ediam (starCell (h.restrictedTiling hΩ hΩb n U) v) ≤
      ENNReal.ofReal (160 * √(d : ℝ) / (volume (ball (0 : Euc d) 1) ^ (d : ℝ)⁻¹).toReal) *
        volume (starCell (h.restrictedTiling hΩ hΩb n U) v) ^ (d : ℝ)⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdinv : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hd' : d ≠ 0 := by omega
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  -- the unit-ball constant
  have hω0 : volume (ball (0 : Euc d) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hωt : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  set W : ℝ≥0∞ := volume (ball (0 : Euc d) 1) ^ (d : ℝ)⁻¹ with hW
  have hW0 : W ≠ 0 := by simp [hW, ENNReal.rpow_eq_zero_iff, hω0, hωt, hdinv]
  have hWt : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hdinv.le hωt
  have hwpos : 0 < W.toReal := ENNReal.toReal_pos hW0 hWt
  -- the cube of `v`
  obtain ⟨Q', hQ', hv⟩ := h.restrictedTiling_pos_mem hΩ hΩb U v
  obtain ⟨b, s, hs, rfl⟩ := isClosedCube_of_mem_levelCubes hQ'
  rw [cubeCenter_closedCube hs] at hv
  -- upper bound: `diam Q_v ≤ 4 diam P_v ≤ 40 diam Q' = 40 √d s`
  have hup : Metric.ediam (starCell (h.restrictedTiling hΩ hΩb n U) v) ≤ ENNReal.ofReal (40 * √(d : ℝ) * s) := by
    refine (ediam_starCell_le (h.isVoronoiTilingOf_restrictedTiling hΩ hΩb U).hasBisectorContacts v).trans ?_
    have h1 := h.ediam_voronoiCell_le hΩ hQ'
    rw [cubeCenter_closedCube hs, ediam_closedCube hs.le, hv] at h1
    calc 4 * Metric.ediam ((h.restrictedTiling hΩ hΩb n U).cell v).carrier
        ≤ 4 * (10 * ENNReal.ofReal (√(d : ℝ) * s)) := by
          gcongr
          exact h1
      _ = ENNReal.ofReal (40 * √(d : ℝ) * s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          norm_num
  -- lower bound: `Vol(Q_v) ≥ Vol(P_v) ≥ Vol(B_{s/4}(v))`
  have hlow : ENNReal.ofReal (s / 4) * W ≤ volume (starCell (h.restrictedTiling hΩ hΩb n U) v) ^ (d : ℝ)⁻¹ := by
    have h1 : ball (centerOf b s) (s / 4) ⊆ starCell (h.restrictedTiling hΩ hΩb n U) v := by
      refine (h.ball_subset_voronoiCell hs hQ').trans ?_
      refine subset_trans ?_ (subset_union_left (t := ⋃ w ∈ (h.restrictedTiling hΩ hΩb n U).neighbors v,
        (h.restrictedTiling hΩ hΩb n U).toTilingData.dualPolytope v w))
      rw [hv]
      exact le_rfl
    have h2 := measure_mono (μ := (volume : Measure (Euc d))) h1
    rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace_fin] at h2
    have h3 := ENNReal.rpow_le_rpow h2 hdinv.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hdinv.le, ENNReal.ofReal_pow (by positivity),
      ENNReal.pow_rpow_inv_natCast hd'] at h3
    exact h3
  refine hup.trans ?_
  have hkey : 40 * √(d : ℝ) * s = 160 * √(d : ℝ) / W.toReal * (s / 4) * W.toReal := by
    field_simp
    ring
  have hC : (0 : ℝ) ≤ 160 * √(d : ℝ) / W.toReal := by positivity
  calc ENNReal.ofReal (40 * √(d : ℝ) * s)
      = ENNReal.ofReal (160 * √(d : ℝ) / W.toReal) * (ENNReal.ofReal (s / 4) * W) := by
        rw [hkey, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hWt, mul_assoc]
    _ ≤ _ := by gcongr

end IsWhitneyDecomposition

end ParameterizedWalk.Whitney
