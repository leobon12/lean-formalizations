import ParameterizedWalk.NonVacuity.SetNetCells

/-!
# Non-vacuity: tilings refining towards a compact set, with the shape condition (PW-SHAPE2)

For a net `S` refining towards a compact set `X` with empty interior (`IsSetNet`), `IsSetNet.tiling` is the clipped Voronoi
tessellation as an `OrthogonalTiling`, and:

* `IsSetNet.singularSet_tiling`: **the singular set is exactly `X`**;
* `IsSetNet.graphLocallyFinite_tiling`: finite degrees; `IsSetNet.mesh_tiling_le`: mesh at most `2h`;
* `IsSetNet.zeroPerimeterAtInfinity_tiling`: zero perimeter at `∞` (Paper Def 1.1(2)), whenever `X` has thin covers (`HasThinCovers`):
  `N` balls of radius `r/2` centred on `X`, with `N r^{d-1}` small;
* `exists_isSetNet_isSetSeparated`: nets separated at the local scale `min(h, dist(x, X))/24` exist (Zorn);
* `IsSetNet.ediam_starCell_le_mul_volume_rpow`: the shape inequality (Paper Def 1.6), with `α = 1/d` and a constant independent of `h`;
* `exists_isTilingSequenceFor_shapeCondition_singularSet_eq_of_hasThinCovers`: **for every bounded `D` and every compact `X` with
  empty interior and thin covers, a tiling sequence of `D` with the shape condition and `X_n = X`.**
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

namespace IsSetNet

variable {K : ConvexPolytope d} {X S : Set (Euc d)} {h : ℝ}

/-- The clipped Voronoi tessellation of a net, as an orthogonal tiling of `D \ X`. -/
noncomputable def tiling (hS : IsSetNet K X S h) (D : Set (Euc d)) (hD : D ⊆ K.carrier) : OrthogonalTiling d where
  V := S
  pos := Subtype.val
  pos_injective := Subtype.val_injective
  cell p := hS.voronoiPolytope p.2
  domain := D \ X
  pos_mem_interior p := hS.mem_interior_voronoiSet p.2
  interiors_pairwise_disjoint p q hpq :=
    IsRadialNet.disjoint_interior_voronoiSet p.2 q.2 fun e => hpq (Subtype.ext e)
  cells_cover_domain x hx := by
    obtain ⟨p, hp, hxp⟩ := hS.exists_mem_voronoiSet (hD hx.1) hx.2
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  locallyFinite L hL hsub := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x₀, hx₀, hmin⟩ := hL.exists_isMinOn hne (continuous_infDist_pt X).continuousOn
    have hr : 0 < infDist x₀ X := hS.infDist_pos (hsub hx₀).2
    refine ((hS.finite_far (7 / 8 * infDist x₀ X) (by positivity)).preimage Subtype.val_injective.injOn).subset ?_
    rintro p ⟨x, hxp, hxL⟩
    refine ⟨p.2, ?_⟩
    have h1 : infDist x₀ X ≤ infDist x X := hmin hxL
    have h2 := hS.le_norm p.2 hxp
    linarith
  orthogonal := by
    intro v w _ x y hx hy
    exact IsRadialNet.inner_sub_eq_zero v.2 w.2 hx hy

variable (hS : IsSetNet K X S h) {D : Set (Euc d)} (hD : D ⊆ K.carrier)

/-- **The singular set is `X`.** Away from `X` a ball meets finitely many cells; near a point of `X`, infinitely many. -/
theorem singularSet_tiling : singularSet (hS.tiling D hD) = X := by
  ext x
  constructor
  · intro hx
    by_contra hxX
    have hxn : 0 < infDist x X := hS.infDist_pos hxX
    refine hx (infDist x X / 2) (by positivity)
      (((hS.finite_far (7 / 16 * infDist x X) (by positivity)).preimage Subtype.val_injective.injOn).subset ?_)
    rintro p ⟨z, hzp, hz⟩
    refine ⟨p.2, ?_⟩
    have h1 := hS.le_norm p.2 hzp
    have h2 := infDist_le_add_norm_sub X x z
    have h3 : ‖x - z‖ < infDist x X / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_ball.1 hz
    linarith
  · intro hxX ε hε hfin
    have hmem : ∀ q (hq : q ∈ S), ‖x - q‖ < ε → (⟨q, hq⟩ : (hS.tiling D hD).V) ∈
        {v : (hS.tiling D hD).V | (((hS.tiling D hD).cell v).carrier ∩ ball x ε).Nonempty} := fun q hq hqε =>
      ⟨q, interior_subset (hS.mem_interior_voronoiSet hq), by rwa [mem_ball, dist_comm, dist_eq_norm]⟩
    obtain ⟨q₀, hq₀, hq₀ε⟩ := hS.exists_norm_sub_lt hxX hε
    obtain ⟨m, hm, hmin⟩ := hfin.exists_minimalFor (fun v : (hS.tiling D hD).V => infDist ((hS.tiling D hD).pos v) X) _
      ⟨⟨q₀, hq₀⟩, hmem q₀ hq₀ hq₀ε⟩
    have hm0 : 0 < infDist ((hS.tiling D hD).pos m) X := hS.infDist_pos_of_mem m.2
    obtain ⟨q', hq', hq'lt⟩ := hS.exists_norm_sub_lt hxX (lt_min hm0 hε)
    have hq'1 := lt_of_lt_of_le hq'lt (min_le_left _ _)
    have hq'2 := lt_of_lt_of_le hq'lt (min_le_right _ _)
    have h1 : infDist q' X ≤ ‖x - q'‖ := by
      rw [norm_sub_rev]
      exact infDist_le_norm_sub hxX q'
    have := hmin (hmem q' hq' hq'2) (h1.trans hq'1.le)
    have h2 : infDist ((hS.tiling D hD).pos m) X ≤ infDist q' X := this
    linarith

include hS in
/-- **Finite degrees.** A neighbour of `p` has a point of `S` at distance at least `(7/9) dist(p, X)` from `X`. -/
theorem graphLocallyFinite_tiling : GraphLocallyFinite (hS.tiling D hD) := by
  intro v
  have hv0 : 0 < infDist ((hS.tiling D hD).pos v) X := hS.infDist_pos_of_mem v.2
  refine ((hS.finite_far (7 / 9 * infDist ((hS.tiling D hD).pos v) X) (by positivity)).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro w ⟨-, ⟨z, hzv, hzw⟩, -⟩
  refine ⟨w.2, ?_⟩
  have h1 : infDist ((hS.tiling D hD).pos v) X ≤ 9 / 8 * infDist z X := hS.norm_le v.2 hzv
  have h2 : 7 / 8 * infDist z X ≤ infDist (w : Euc d) X := hS.le_norm w.2 hzw
  linarith

include hS in
/-- **The mesh** is at most `2h`. -/
theorem mesh_tiling_le (hh : 0 ≤ h) : (hS.tiling D hD).mesh ≤ ENNReal.ofReal (2 * h) := by
  refine iSup_le fun p => ENNReal.ofReal_le_ofReal (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_)
  have h1 : ‖x - (hS.tiling D hD).pos p‖ ≤ h := (hS.dist_le p.2 hx).2
  have h2 : ‖y - (hS.tiling D hD).pos p‖ ≤ h := (hS.dist_le p.2 hy).2
  calc dist x y ≤ dist x ((hS.tiling D hD).pos p) + dist ((hS.tiling D hD).pos p) y := dist_triangle _ _ _
    _ = ‖x - (hS.tiling D hD).pos p‖ + ‖y - (hS.tiling D hD).pos p‖ := by
      rw [dist_eq_norm, dist_comm _ y, dist_eq_norm]
    _ ≤ 2 * h := by linarith

include hS in
/-- A point of the cell of `p` is within `min(h, dist(p, X)/7)` of `p`. -/
lemma norm_sub_le_min {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) :
    ‖x - p‖ ≤ h ∧ ‖x - p‖ ≤ infDist p X / 7 := by
  have h1 := hS.dist_le hp hx
  have h2 := hS.le_norm hp hx
  exact ⟨h1.2, by linarith [h1.1]⟩

/-- The star cell of `v` lies in the ball of radius `3 min(h, dist(v, X))` around `v`. -/
lemma norm_sub_le_of_mem_starCell {v : (hS.tiling D hD).V} {x : Euc d} (hx : x ∈ starCell (hS.tiling D hD) v) :
    ‖x - (hS.tiling D hD).pos v‖ ≤ 3 * min h (infDist ((hS.tiling D hD).pos v) X) := by
  set P := (hS.tiling D hD).pos v with hP
  have hself : ∀ y ∈ ((hS.tiling D hD).cell v).carrier, ‖y - P‖ ≤ 3 * min h (infDist P X) := fun y hy => by
    obtain ⟨h1, h2⟩ := hS.norm_sub_le_min v.2 hy
    have hnv := infDist_nonneg (x := P) (s := X)
    have h1' : ‖y - P‖ ≤ h := h1
    have h2' : ‖y - P‖ ≤ infDist P X / 7 := h2
    have h0 := norm_nonneg (y - P)
    rcases le_total h (infDist P X) with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle]
      linarith
  rcases hx with hx | hx
  · exact hself x hx
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
  rcases (hS.tiling D hD).toTilingData.dualPolytope_subset_cells v w hxw with hx' | hx'
  · exact hself x hx'
  obtain ⟨z, hzv, hzw⟩ := hw.2.1
  set W := (hS.tiling D hD).pos w with hW
  obtain ⟨hzv1, hzv2⟩ : ‖z - P‖ ≤ h ∧ ‖z - P‖ ≤ infDist P X / 7 := hS.norm_sub_le_min v.2 hzv
  obtain ⟨hzw1, hzw2⟩ : ‖z - W‖ ≤ h ∧ ‖z - W‖ ≤ infDist W X / 7 := hS.norm_sub_le_min w.2 hzw
  obtain ⟨hxw1, hxw2⟩ : ‖x - W‖ ≤ h ∧ ‖x - W‖ ≤ infDist W X / 7 := hS.norm_sub_le_min w.2 hx'
  have hw1 : infDist W X ≤ 9 / 8 * infDist z X := hS.norm_le w.2 hzw
  have hz1 : 7 / 8 * infDist z X ≤ infDist P X := hS.le_norm v.2 hzv
  have htri : ‖x - P‖ ≤ ‖x - W‖ + ‖z - W‖ + ‖z - P‖ := by
    have h1 : ‖x - P‖ ≤ ‖x - z‖ + ‖z - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖x - z‖ ≤ ‖x - W‖ + ‖z - W‖ := norm_sub_le_add_norm_sub _ _ _
    linarith
  have hnv := infDist_nonneg (x := P) (s := X)
  rcases le_total h (infDist P X) with hle | hle
  · rw [min_eq_left hle]
    linarith
  · rw [min_eq_right hle]
    linarith

/-- **`diam Q_v ≤ 6 min(h, dist(v, X))`.** -/
theorem ediam_starCell_tiling_le (v : (hS.tiling D hD).V) :
    Metric.ediam (starCell (hS.tiling D hD) v) ≤
      ENNReal.ofReal (6 * min h (infDist ((hS.tiling D hD).pos v) X)) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hS.norm_sub_le_of_mem_starCell hD hx
  have h2 := hS.norm_sub_le_of_mem_starCell hD hy
  have h3 : dist x y ≤ ‖x - (hS.tiling D hD).pos v‖ + ‖y - (hS.tiling D hD).pos v‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le_add_norm_sub _ _ _
  linarith

/-- The star cells with centre in the ball of radius `r` about a point of `X` lie in the ball of radius `4r`. -/
lemma starCell_tiling_subset {c : Euc d} (hc : c ∈ X) {r : ℝ} {v : (hS.tiling D hD).V}
    (hv : (hS.tiling D hD).pos v ∈ ball c r) : starCell (hS.tiling D hD) v ⊆ closedBall c (4 * r) := by
  intro x hx
  have h1 := hS.norm_sub_le_of_mem_starCell hD hx
  have h2 : ‖(hS.tiling D hD).pos v - c‖ < r := by simpa [dist_eq_norm] using mem_ball.1 hv
  have h3 : infDist ((hS.tiling D hD).pos v) X ≤ ‖(hS.tiling D hD).pos v - c‖ := infDist_le_norm_sub hc _
  have h4 : min h (infDist ((hS.tiling D hD).pos v) X) ≤ infDist ((hS.tiling D hD).pos v) X := min_le_right _ _
  have h5 : ‖x - c‖ ≤ ‖x - (hS.tiling D hD).pos v‖ + ‖(hS.tiling D hD).pos v - c‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [mem_closedBall, dist_eq_norm]
  linarith

/-- One term of the sum in (1.10). -/
lemma volume_tilde_union_ball_le {c : Euc d} (hc : c ∈ X) {r : ℝ} (hr : 0 < r) :
    volume (tildeRegion (hS.tiling D hD) (ball c r) ∪ ball c r) ≤
      ENNReal.ofReal ((4 * r) ^ d * (volume (ball (0 : Euc d) 1)).toReal) := by
  have hVfin : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hsub : tildeRegion (hS.tiling D hD) (ball c r) ∪ ball c r ⊆ closedBall c (4 * r) := by
    refine union_subset ?_ ?_
    · exact iUnion₂_subset fun v hv => hS.starCell_tiling_subset hD hc hv
    · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  calc volume (tildeRegion (hS.tiling D hD) (ball c r) ∪ ball c r)
      ≤ volume (closedBall c (4 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((4 * r) ^ d) * ENNReal.ofReal (volume (ball (0 : Euc d) 1)).toReal := by
      rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
        ENNReal.ofReal_toReal hVfin]
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

end IsSetNet

/-- `X` has **thin covers**: for every `ε > 0`, it is covered by `N` balls of radius `r/2` centred on `X`, with `N r^d ≤ ε r`. A segment
has them for `d ≥ 3`: `N ≈ 1/r`, so `N r^{d-1} ≈ r^{d-2}`. -/
def HasThinCovers (X : Set (Euc d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (r : ℝ) (c : ℕ → Euc d), 0 < r ∧ (∀ j < N, c j ∈ X) ∧
    X ⊆ ⋃ j ∈ Finset.range N, ball (c j) (r / 2) ∧ (N : ℝ) * r ^ d ≤ ε * r

namespace IsSetNet

variable {K : ConvexPolytope d} {X S : Set (Euc d)} {h : ℝ} (hS : IsSetNet K X S h) {D : Set (Euc d)}
  (hD : D ⊆ K.carrier)

/-- **Zero perimeter at `∞`** (Paper Def 1.1(2)), from thin covers: by `IsSetNet.starCell_tiling_subset`, each term of (1.10) is at
most a constant times `r^d / r`. -/
theorem zeroPerimeterAtInfinity_tiling (hX : HasThinCovers X) : ZeroPerimeterAtInfinity (hS.tiling D hD) := by
  intro ε hε
  set V : ℝ := (volume (ball (0 : Euc d) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set A : ℝ := 4 ^ d * V + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨N, r, c, hr, hc, hcov, hN⟩ := hX (ε / A) (by positivity)
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : (r' : ℝ) = r := rfl
  refine ⟨c, fun j => if j < N then r' else 0, ?_, ?_⟩
  · rw [hS.singularSet_tiling hD]
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hcov hx)
    have hj' : j < N := Finset.mem_range.1 hj
    refine mem_iUnion.2 ⟨j, ?_⟩
    simpa only [hj', ↓reduceIte, hr'] using hxj
  · have hcoe : ((r' : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    rw [tsum_eq_sum (s := Finset.range N)]
    · have hterm : ∀ j ∈ Finset.range N,
          volume (tildeRegion (hS.tiling D hD) (ball (c j) (((if j < N then r' else 0 : ℝ≥0)) : ℝ)) ∪
              ball (c j) (((if j < N then r' else 0 : ℝ≥0)) : ℝ)) /
            (((if j < N then r' else 0 : ℝ≥0)) : ℝ≥0∞) ≤
          ENNReal.ofReal ((4 * r) ^ d * V / r) := fun j hj => by
        have hj' : j < N := Finset.mem_range.1 hj
        simp only [hj', ↓reduceIte, hr', hcoe]
        rw [ENNReal.ofReal_div_of_pos hr]
        gcongr
        exact hS.volume_tilde_union_ball_le hD (hc j hj') hr
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (N : ℝ) * ((4 * r) ^ d * V / r) = 4 ^ d * V * ((N : ℝ) * r ^ d / r) := by
        rw [mul_pow]
        ring
      have h1 : (N : ℝ) * r ^ d / r ≤ ε / A := (div_le_iff₀ hr).2 hN
      have h2 : 0 ≤ (N : ℝ) * r ^ d / r := by positivity
      rw [e]
      calc 4 ^ d * V * ((N : ℝ) * r ^ d / r) ≤ A * (ε / A) := by
            refine mul_le_mul (by rw [hA]; linarith) h1 h2 hA0.le
        _ = ε := by field_simp
    · intro j hj
      have hj' : ¬ j < N := fun hlt => hj (Finset.mem_range.2 hlt)
      simp only [hj', ↓reduceIte, NNReal.coe_zero, ball_zero]
      simp [tildeRegion, starRegion, OrthogonalTiling.interiorVertices]

end IsSetNet

/-! ## Separation at the local scale -/

/-- The local scale `min(h, dist(x, X))/24` of a net of mesh `h` refining towards `X`. -/
noncomputable def setScale (h : ℝ) (X : Set (Euc d)) (x : Euc d) : ℝ := min h (infDist x X) / 24

lemma setScale_le_left (h : ℝ) (X : Set (Euc d)) (x : Euc d) : setScale h X x ≤ h / 24 :=
  div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

lemma setScale_le_infDist (h : ℝ) (X : Set (Euc d)) (x : Euc d) : setScale h X x ≤ infDist x X / 24 :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

lemma setScale_mono (h : ℝ) (X : Set (Euc d)) {x y : Euc d} (hxy : infDist x X ≤ infDist y X) :
    setScale h X x ≤ setScale h X y :=
  div_le_div_of_nonneg_right (min_le_min_left _ hxy) (by norm_num)

lemma setScale_le_two_mul {h : ℝ} (hh : 0 ≤ h) (X : Set (Euc d)) {x y : Euc d}
    (hxy : infDist x X ≤ 2 * infDist y X) : setScale h X x ≤ 2 * setScale h X y := by
  have : min h (infDist x X) ≤ 2 * min h (infDist y X) := by
    rcases le_total h (infDist y X) with hy | hy
    · rw [min_eq_left hy]
      linarith [min_le_left h (infDist x X)]
    · rw [min_eq_right hy]
      linarith [min_le_right h (infDist x X)]
  unfold setScale
  linarith

/-- `S` is separated at the local scale: distinct points are at distance at least the scale of each of them. -/
def IsSetSeparated (h : ℝ) (X S : Set (Euc d)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → setScale h X p ≤ ‖p - q‖

/-- Maximal separated subsets exist (Zorn). -/
theorem exists_maximal_isSetSeparated (h : ℝ) (X A : Set (Euc d)) :
    ∃ S, Maximal (fun S => S ⊆ A ∧ IsSetSeparated h X S) S := by
  obtain ⟨m, hm⟩ := zorn_subset {S | S ⊆ A ∧ IsSetSeparated h X S} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩ hpq
    rcases hchain.total hs ht with hst | hts
    · exact (hc ht).2 p (hst hp) q hq hpq
    · exact (hc hs).2 p hp q (hts hq) hpq)
  exact ⟨m, hm⟩

/-- A maximal separated subset of `A` has a point within twice the scale of every point of `A` off `X`. -/
lemma exists_norm_sub_lt_of_maximal_isSetSeparated {h : ℝ} (hh : 0 < h) {X A S : Set (Euc d)}
    (hS : Maximal (fun S => S ⊆ A ∧ IsSetSeparated h X S) S) {x : Euc d} (hx : x ∈ A)
    (hxpos : 0 < setScale h X x) : ∃ p ∈ S, ‖x - p‖ < 2 * setScale h X x := by
  by_cases hxS : x ∈ S
  · refine ⟨x, hxS, ?_⟩
    rw [sub_self, norm_zero]
    positivity
  by_contra hcon
  push Not at hcon
  have hins : insert x S ⊆ A ∧ IsSetSeparated h X (insert x S) := by
    refine ⟨insert_subset hx hS.prop.1, ?_⟩
    rintro p (rfl | hp) q (rfl | hq) hpq
    · exact absurd rfl hpq
    · linarith [hcon q hq]
    · by_contra hlt
      rw [not_le] at hlt
      have h1 := infDist_le_add_norm_sub X p q
      have h2 := setScale_le_infDist h X p
      have hq0 : 0 ≤ infDist q X := infDist_nonneg
      have hp0 : 0 ≤ infDist p X := infDist_nonneg
      have h3 := setScale_le_two_mul hh.le X (x := p) (y := q) (by linarith)
      have h4 := hcon p hp
      rw [norm_sub_rev] at h4
      linarith
    · exact hS.prop.2 p hp q hq hpq
  exact hxS (hS.le_of_ge hins (subset_insert _ _) (mem_insert _ _))

/-- **Existence of quasi-uniform nets**: a maximal separated subset of `int K \ X` is a net. A point `x ∈ K \ X` is first moved inside,
towards a closest point of `X`, by the distance `setScale h X x`. -/
theorem exists_isSetNet_isSetSeparated (K : ConvexPolytope d) {X : Set (Euc d)} (hXc : IsCompact X) (hXne : X.Nonempty)
    (hXi : interior X = ∅) (hXK : X ⊆ interior K.carrier) {h : ℝ} (hh : 0 < h) :
    ∃ S, IsSetNet K X S h ∧ IsSetSeparated h X S := by
  obtain ⟨S, hS⟩ := exists_maximal_isSetSeparated h X (interior K.carrier \ X)
  have hsub := hS.prop.1
  have hsep := hS.prop.2
  refine ⟨S, ⟨hXc, hXne, hXi, hXK, fun p hp => (hsub hp).2, fun p hp => (hsub hp).1, fun r hr => ?_,
    fun x hx hxX => ?_⟩, hsep⟩
  · refine finite_of_forall_le_norm_sub (r := min h r / 24) K.compact
      (fun q hq => interior_subset (hsub hq.1).1) (div_pos (lt_min hh hr) (by norm_num)) fun p hp q hq hpq => ?_
    exact (div_le_div_of_nonneg_right (min_le_min_left _ hp.2) (by norm_num)).trans (hsep p hp.1 q hq.1 hpq)
  · have hxn : 0 < infDist x X := (hXc.isClosed.notMem_iff_infDist_pos hXne).1 hxX
    obtain ⟨c, hc, hxc⟩ := hXc.exists_infDist_eq_dist hXne x
    rw [dist_eq_norm] at hxc
    set ρ := setScale h X x with hρdef
    have hρ : 0 < ρ := div_pos (lt_min hh hxn) (by norm_num)
    have hρn : ρ ≤ infDist x X / 24 := setScale_le_infDist h X x
    have hρh : ρ ≤ h / 24 := setScale_le_left h X x
    set η : ℝ := ρ / infDist x X with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 / 24 := by
      rw [hη, div_le_iff₀ hxn]
      linarith
    have hηx : η * infDist x X = ρ := by
      rw [hη]
      field_simp
    set x' : Euc d := η • c + (1 - η) • x with hx'
    have h1η : 0 < 1 - η := by linarith
    have hx'int : x' ∈ interior K.carrier :=
      K.convex.combo_interior_self_mem_interior (hXK hc) hx hη0 h1η.le (by ring)
    have hxx' : ‖x - x'‖ = ρ := by
      have : x - x' = η • (x - c) := by
        rw [hx', smul_sub, sub_smul, one_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg hη0.le, ← hxc, hηx]
    have hx'c : ‖x' - c‖ = (1 - η) * infDist x X := by
      have : x' - c = (1 - η) • (x - c) := by
        rw [hx', smul_sub, sub_smul, sub_smul, one_smul, one_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg h1η.le, ← hxc]
    have hx'le : infDist x' X ≤ infDist x X := by
      have := infDist_le_norm_sub hc x'
      rw [hx'c] at this
      nlinarith
    have hx'ge : infDist x X - ρ ≤ infDist x' X := by
      have := infDist_le_add_norm_sub X x x'
      linarith
    have hx'pos : 0 < infDist x' X := by linarith
    have hx'X : x' ∉ X := IsSetNet.notMem_of_infDist_pos hx'pos
    obtain ⟨p, hp, hxp⟩ := exists_norm_sub_lt_of_maximal_isSetSeparated hh hS (x := x') ⟨hx'int, hx'X⟩
      (div_pos (lt_min hh hx'pos) (by norm_num))
    have hscale := setScale_mono h X hx'le
    have htri : ‖x - p‖ ≤ ‖x - x'‖ + ‖x' - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hfin : ‖x - p‖ ≤ 3 * ρ := by
      rw [← hρdef] at hscale
      linarith
    exact ⟨p, hp, by linarith, by linarith⟩

/-! ## The shape inequality -/

section Volume

variable {K : ConvexPolytope d} {X S : Set (Euc d)} {h : ℝ}

/-- The part of `K` near a mark lies in the Voronoi cell of the mark. -/
lemma mem_voronoiSet_of_norm_sub_le_setScale (hsep : IsSetSeparated h X S) {p x : Euc d} (hp : p ∈ S)
    (hxK : x ∈ K.carrier) (hx : ‖x - p‖ ≤ setScale h X p / 2) : x ∈ voronoiSet K S p := by
  refine ⟨hxK, fun q hq => ?_⟩
  by_cases hqp : q = p
  · rw [hqp]
  have h1 := hsep p hp q hq (Ne.symm hqp)
  have h2 : ‖p - q‖ ≤ ‖x - p‖ + ‖x - q‖ := by
    rw [norm_sub_rev x p, norm_sub_rev x q]
    exact norm_sub_le_add_norm_sub _ _ _
  linarith

/-- **A cell contains a small homothetic copy of `K`** centred at its mark, so its volume is at least `t^d Vol(K)`. -/
theorem volume_voronoiSet_ge_of_isSetSeparated (hsep : IsSetSeparated h X S) {B t : ℝ} (hB : ∀ y ∈ K.carrier, ‖y‖ ≤ B)
    {p : Euc d} (hp : p ∈ S) (hpK : p ∈ K.carrier) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htB : t * (2 * B) ≤ setScale h X p / 2) :
    ENNReal.ofReal (t ^ d) * volume K.carrier ≤ volume (voronoiSet K S p) := by
  have himage : AffineMap.homothety p t '' K.carrier ⊆ voronoiSet K S p := by
    rintro _ ⟨y, hy, rfl⟩
    have e : AffineMap.homothety p t y = t • (y - p) + p := by simp [AffineMap.homothety_apply]
    rw [e]
    refine mem_voronoiSet_of_norm_sub_le_setScale hsep hp ?_ ?_
    · have := K.convex hpK hy (sub_nonneg.2 ht1) ht0.le (by ring)
      have e' : (1 - t) • p + t • y = t • (y - p) + p := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rwa [e'] at this
    · rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht0.le]
      have h1 : ‖y - p‖ ≤ ‖y‖ + ‖p‖ := norm_sub_le _ _
      have h2 : ‖y - p‖ ≤ 2 * B := by linarith [hB y hy, hB p hpK]
      exact (mul_le_mul_of_nonneg_left h2 ht0.le).trans htB
  have hvol := measure_mono (μ := (volume : Measure (Euc d))) himage
  rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at hvol
  exact hvol

end Volume

namespace IsSetNet

variable {K : ConvexPolytope d} {X S : Set (Euc d)} {h : ℝ} (hS : IsSetNet K X S h) {D : Set (Euc d)}
  (hD : D ⊆ K.carrier)

/-- **The shape inequality** for a separated net (Paper Def 1.6): `diam Q_v ≤ C Vol(Q_v)^{1/d}`, where `C` depends only on `K`
(not on the mesh `h`, the net or `X`). -/
theorem ediam_starCell_le_mul_volume_rpow (hd : 1 ≤ d) (hh : 0 < h) (hsep : IsSetSeparated h X S) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ y ∈ K.carrier, ‖y‖ ≤ B) (v : (hS.tiling D hD).V) :
    Metric.ediam (starCell (hS.tiling D hD) v) ≤
      ENNReal.ofReal (576 * B / (volume K.carrier ^ (d : ℝ)⁻¹).toReal) *
        volume (starCell (hS.tiling D hD) v) ^ (d : ℝ)⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdinv : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hd' : d ≠ 0 := by omega
  -- the volume of `K`
  have hV0 : volume K.carrier ≠ 0 := volume_carrier_ne_zero K
  have hVt : volume K.carrier ≠ ⊤ := K.compact.measure_lt_top.ne
  set W : ℝ≥0∞ := volume K.carrier ^ (d : ℝ)⁻¹ with hW
  have hW0 : W ≠ 0 := by
    simp [hW, ENNReal.rpow_eq_zero_iff, hV0, hVt, hdinv]
  have hWt : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hdinv.le hVt
  have hwpos : 0 < W.toReal := ENNReal.toReal_pos hW0 hWt
  -- the data at `v`
  set p := (hS.tiling D hD).pos v with hp
  have hpS : p ∈ S := v.2
  have hpX : 0 < infDist p X := hS.infDist_pos_of_mem hpS
  set m : ℝ := min h (infDist p X) with hm
  have hm0 : 0 < m := lt_min hh hpX
  obtain ⟨c, hc⟩ := hS.nonempty
  have hmB : m ≤ 2 * B := by
    have h1 : m ≤ infDist p X := min_le_right _ _
    have h2 := infDist_le_norm_sub hc p
    have h3 : ‖p - c‖ ≤ ‖p‖ + ‖c‖ := norm_sub_le _ _
    have h4 := hB p (hS.mem_carrier hpS)
    have h5 := hB c (interior_subset (hS.subset_K hc))
    linarith
  set t : ℝ := m / (96 * B) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    linarith
  have htB : t * (2 * B) ≤ setScale h X p / 2 := by
    have : t * (2 * B) = m / 48 := by
      rw [ht]
      field_simp
      norm_num
    rw [this]
    simp only [setScale, ← hm]
    linarith
  -- the lower bound on the volume
  have hvol : ENNReal.ofReal t * W ≤ volume (starCell (hS.tiling D hD) v) ^ (d : ℝ)⁻¹ := by
    have h1 := volume_voronoiSet_ge_of_isSetSeparated (K := K) hsep hB hpS (hS.mem_carrier hpS) ht0 ht1 htB
    have h2 : volume (voronoiSet K S p) ≤ volume (starCell (hS.tiling D hD) v) :=
      measure_mono subset_union_left
    have h3 := ENNReal.rpow_le_rpow (h1.trans h2) hdinv.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hdinv.le, ENNReal.ofReal_pow ht0.le,
      ENNReal.pow_rpow_inv_natCast hd'] at h3
    exact h3
  -- conclusion
  refine (hS.ediam_starCell_tiling_le hD v).trans ?_
  have hC : (0 : ℝ) ≤ 576 * B / W.toReal := by positivity
  have hkey : 6 * m = 576 * B / W.toReal * t * W.toReal := by
    rw [ht]
    field_simp
    norm_num
  calc ENNReal.ofReal (6 * m)
      = ENNReal.ofReal (576 * B / W.toReal) * (ENNReal.ofReal t * W) := by
        rw [hkey, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hWt, mul_assoc]
    _ ≤ _ := by gcongr

end IsSetNet

/-! ## The sequence -/

section Sequence

/-- The clipped Voronoi tessellations of a sequence of nets of `K ⊇ D` towards `X`, with mesh tending to zero, form a tiling sequence,
when `X` has thin covers. -/
theorem isTilingSequenceFor_setNetTiling {K : ConvexPolytope d} {X : Set (Euc d)} {S : ℕ → Set (Euc d)} {h : ℕ → ℝ}
    (hS : ∀ n, IsSetNet K X (S n) (h n)) (hX : HasThinCovers X) (hh : ∀ n, 0 ≤ h n)
    (hlim : Tendsto h atTop (𝓝 0)) {D : Set (Euc d)} (hD : D ⊆ K.carrier) :
    IsTilingSequenceFor (fun n => (hS n).tiling D hD) D := by
  refine
    { locallyFinite := fun n => (hS n).graphLocallyFinite_tiling hD
      domain_eq := fun n => by
        rw [(hS n).singularSet_tiling hD]
        rfl
      covers := fun n => ⟨fun x hx => ?_, (hS n).zeroPerimeterAtInfinity_tiling hD hX⟩
      bounded := fun n => ?_
      mesh := ?_ }
  · rw [(hS n).singularSet_tiling hD] at hx
    exact ((hS n).tiling D hD).cells_cover_domain hx
  · exact K.compact.isBounded.subset (iUnion_subset fun p => fun x hx => hx.1)
  · have hlim' : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * h n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hlim.const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => bot_le)
      fun n => (hS n).mesh_tiling_le hD (hh n)

/-- **For every bounded `D` and every compact nonempty `X` with empty interior and thin covers there is a tiling sequence of `D` with the
shape condition (Paper Def 1.6, with `α = 1/d`) and `X_n = X`.** -/
theorem exists_isTilingSequenceFor_shapeCondition_singularSet_eq_of_hasThinCovers (hd : 1 ≤ d) {D X : Set (Euc d)}
    (hD : Bornology.IsBounded D) (hXc : IsCompact X) (hXne : X.Nonempty) (hXi : interior X = ∅)
    (hX : HasThinCovers X) :
    ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G D ∧ ShapeCondition G ∧ ∀ n, singularSet (G n) = X := by
  obtain ⟨C, hC⟩ := hD.exists_norm_le
  obtain ⟨C', hC'⟩ := hXc.isBounded.exists_norm_le
  set R : ℝ := max (max C C') 0 + 1 with hRdef
  have hR1 : max C C' ≤ R - 1 := by
    rw [hRdef]
    linarith [le_max_left (max C C') 0]
  have hR : 0 < R := by
    rw [hRdef]
    linarith [le_max_right (max C C') 0]
  have hcoord : ∀ x : Euc d, ∀ i, |x i| ≤ ‖x‖ := fun x i => by simpa using PiLp.norm_apply_le x i
  have hDK : D ⊆ (centredBox d hR).carrier := by
    intro x hx
    refine mem_centredBox.2 fun i => ?_
    have h1 := hcoord x i
    have h2 := hC x hx
    have h3 := le_max_left C C'
    exact abs_le.1 (by linarith)
  have hint : interior (centredBox d hR).carrier = {x | ∀ i, -R < x i ∧ x i < R} := interior_boxSet _ _
  have hXK : X ⊆ interior (centredBox d hR).carrier := by
    intro x hx
    rw [hint]
    intro i
    have h1 := hcoord x i
    have h2 := hC' x hx
    have h3 := le_max_right C C'
    exact abs_lt.1 (by linarith)
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose S hS hsep using fun n : ℕ => exists_isSetNet_isSetSeparated (centredBox d hR) hXc hXne hXi hXK (hpos n)
  obtain ⟨B₀, hB₀⟩ := (centredBox d hR).compact.isBounded.exists_norm_le
  set B : ℝ := max B₀ 1 with hBdef
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB : ∀ y ∈ (centredBox d hR).carrier, ‖y‖ ≤ B := fun y hy => (hB₀ y hy).trans (le_max_left _ _)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hV0 : volume (centredBox d hR).carrier ≠ 0 := volume_carrier_ne_zero _
  have hVt : volume (centredBox d hR).carrier ≠ ⊤ := (centredBox d hR).compact.measure_lt_top.ne
  have hdinv : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hW : 0 < (volume (centredBox d hR).carrier ^ (d : ℝ)⁻¹).toReal := by
    refine ENNReal.toReal_pos ?_ (ENNReal.rpow_ne_top_of_nonneg hdinv.le hVt)
    simp [ENNReal.rpow_eq_zero_iff, hV0, hVt, hdinv]
  refine ⟨fun n => (hS n).tiling D hDK, isTilingSequenceFor_setNetTiling hS hX (fun n => (hpos n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat hDK, ?_, fun n => (hS n).singularSet_tiling hDK⟩
  exact ⟨576 * B / (volume (centredBox d hR).carrier ^ (d : ℝ)⁻¹).toReal, (d : ℝ)⁻¹, by positivity, hdinv, fun n v =>
    (hS n).ediam_starCell_le_mul_volume_rpow hDK hd (hpos n) (hsep n) hB0 hB v⟩

end Sequence

end ParameterizedWalk
