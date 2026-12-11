import ParameterizedWalk.Glue.VoronoiCells
import ParameterizedWalk.NonVacuity.CubeGrid
import ParameterizedWalk.NonVacuity.Hypotheses

/-!
# Glue: an infinite tiling sequence with singular set `{0}` (PW-GLUE1, request Q60, PW-SA Details (7))

The hypotheses of Theorems 1.9, 1.14 allow genuinely infinite tilings. From a radial net of a box (`exists_isRadialNet`, by
compactness of shells, with tolerance proportional to the distance from the origin) `IsRadialNet.tiling` builds the clipped Voronoi
tessellation as an `OrthogonalTiling`:

* `IsRadialNet.singularSet_tiling`: `X = {0}`;
* `IsRadialNet.graphLocallyFinite_tiling`: finite degrees;
* `IsRadialNet.zeroPerimeterAtInfinity_tiling`: zero perimeter at `∞`, with one ball around the origin, for `2 ≤ d`;
* `IsRadialNet.mesh_tiling_le`: mesh at most `2h`;
* `exists_isTilingSequenceFor_singularSet_eq`: **a sequence with `IsTilingSequenceFor G D`, `X_n = {0}`** for every bounded `D`;
* `exists_infinite_tiling_witness`: the witness for the balls of `standingDomains_ball`, with `0 ∈ D`.

The shape condition of the audit's Details (7) is not claimed: nets from compactness are not quasi-uniform.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

namespace IsRadialNet

variable {K : ConvexPolytope d} {S : Set (Euc d)} {h : ℝ}

/-- The clipped Voronoi tessellation of a radial net, as an orthogonal tiling of `D \ {0}`. -/
noncomputable def tiling (hS : IsRadialNet K S h) (D : Set (Euc d)) (hD : D ⊆ K.carrier) : OrthogonalTiling d where
  V := S
  pos := Subtype.val
  pos_injective := Subtype.val_injective
  cell p := hS.voronoiPolytope p.2
  domain := D \ {0}
  pos_mem_interior p := hS.mem_interior_voronoiSet p.2
  interiors_pairwise_disjoint p q hpq := disjoint_interior_voronoiSet p.2 q.2 fun e => hpq (Subtype.ext e)
  cells_cover_domain x hx := by
    obtain ⟨p, hp, hxp⟩ := hS.exists_mem_voronoiSet (hD hx.1) hx.2
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  locallyFinite L hL hsub := by
    have h0 : (0 : Euc d) ∉ L := fun h0 => (hsub h0).2 rfl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hL.isClosed.isOpen_compl 0 h0
    refine ((hS.finite_far (7 / 8 * r) (by positivity)).preimage Subtype.val_injective.injOn).subset ?_
    rintro p ⟨x, hxp, hxL⟩
    refine ⟨p.2, ?_⟩
    have hxr : r ≤ ‖x‖ := by
      by_contra hlt
      exact hball (mem_ball_zero_iff.2 (not_le.1 hlt)) hxL
    have := hS.le_norm p.2 hxp
    linarith
  orthogonal := by
    intro v w _ x y hx hy
    exact inner_sub_eq_zero v.2 w.2 hx hy

variable (hS : IsRadialNet K S h) {D : Set (Euc d)} (hD : D ⊆ K.carrier)

lemma tiling_cell (p : (hS.tiling D hD).V) : ((hS.tiling D hD).cell p).carrier = voronoiSet K S ((hS.tiling D hD).pos p) := rfl

include hS in
/-- Some point of `S` is arbitrarily close to the origin. -/
lemma exists_norm_lt_of_pos {p : Euc d} (hp : p ∈ S) {ε : ℝ} (hε : 0 < ε) : ∃ q ∈ S, ‖q‖ < ε := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 (hS.ne_zero hp)
  obtain ⟨g, hg, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hS.zero_mem
  set t : ℝ := min g ε / (2 * ‖p‖) with ht
  have hm : 0 < min g ε := lt_min hg hε
  have ht0 : 0 < t := by positivity
  have hnorm : ‖t • p‖ = min g ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, ht]
    field_simp
  have hx : t • p ∈ K.carrier := by
    refine interior_subset (hball ?_)
    rw [mem_ball_zero_iff, hnorm]
    linarith [min_le_left g ε]
  obtain ⟨q, hq, hxq, -⟩ := hS.net _ hx (smul_ne_zero ht0.ne' (hS.ne_zero hp))
  refine ⟨q, hq, ?_⟩
  have h1 : ‖q‖ ≤ ‖t • p‖ + ‖t • p - q‖ := by simpa using norm_sub_le (t • p) (t • p - q)
  rw [hnorm] at h1 hxq
  linarith [min_le_right g ε]

/-- **`X = {0}`**. Away from the origin, a ball meets finitely many cells; near the origin, infinitely many. -/
theorem singularSet_tiling (hne : S.Nonempty) : singularSet (hS.tiling D hD) = {0} := by
  ext x
  rw [mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine hx (‖x‖ / 2) (by positivity)
      (((hS.finite_far (7 / 16 * ‖x‖) (by positivity)).preimage Subtype.val_injective.injOn).subset ?_)
    rintro p ⟨z, hzp, hz⟩
    refine ⟨p.2, ?_⟩
    have h1 := hS.le_norm p.2 hzp
    have h2 : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by simpa using norm_add_le z (x - z)
    have h3 : ‖x - z‖ < ‖x‖ / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_ball.1 hz
    linarith
  · rintro rfl ε hε hfin
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨q₀, hq₀, hq₀ε⟩ := hS.exists_norm_lt_of_pos hp₀ hε
    have hmem : ∀ q (hq : q ∈ S), ‖q‖ < ε → (⟨q, hq⟩ : (hS.tiling D hD).V) ∈
        {v : (hS.tiling D hD).V | (((hS.tiling D hD).cell v).carrier ∩ ball 0 ε).Nonempty} := fun q hq hqε =>
      ⟨q, interior_subset (hS.mem_interior_voronoiSet hq), mem_ball_zero_iff.2 hqε⟩
    obtain ⟨m, hm, hmin⟩ := hfin.exists_minimalFor (fun v : (hS.tiling D hD).V => ‖(hS.tiling D hD).pos v‖) _
      ⟨⟨q₀, hq₀⟩, hmem q₀ hq₀ hq₀ε⟩
    obtain ⟨q', hq', hq'lt⟩ := hS.exists_norm_lt_of_pos m.2 (lt_min (norm_pos_iff.2 (hS.ne_zero m.2)) hε)
    have hq'1 := lt_of_lt_of_le hq'lt (min_le_left _ _)
    have hq'2 := lt_of_lt_of_le hq'lt (min_le_right _ _)
    have := hmin (hmem q' hq' hq'2) hq'1.le
    exact absurd this (not_le.2 hq'1)

include hS in
/-- **Finite degrees.** A neighbour of `p` has a point of `S` of norm at least `(7/9)‖p‖`. -/
theorem graphLocallyFinite_tiling : GraphLocallyFinite (hS.tiling D hD) := by
  intro v
  have hv0 : 0 < ‖((hS.tiling D hD).pos v)‖ := norm_pos_iff.2 (hS.ne_zero v.2)
  refine ((hS.finite_far (7 / 9 * ‖((hS.tiling D hD).pos v)‖) (by positivity)).preimage Subtype.val_injective.injOn).subset ?_
  rintro w ⟨-, ⟨z, hzv, hzw⟩, -⟩
  refine ⟨w.2, ?_⟩
  have h1 : ‖((hS.tiling D hD).pos v)‖ ≤ 9 / 8 * ‖z‖ := hS.norm_le v.2 hzv
  have h2 : 7 / 8 * ‖z‖ ≤ ‖(w : Euc d)‖ := hS.le_norm w.2 hzw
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

/-- The star cells with centre in the ball of radius `r` lie in the ball of radius `4r`. -/
lemma starCell_tiling_subset {r : ℝ} {v : (hS.tiling D hD).V} (hv : ‖((hS.tiling D hD).pos v)‖ < r) :
    starCell (hS.tiling D hD) v ⊆ closedBall 0 (4 * r) := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hv
  have hcell : ∀ x ∈ ((hS.tiling D hD).cell v).carrier, ‖x‖ ≤ 8 / 7 * r := fun x hx => by
    have : 7 / 8 * ‖x‖ ≤ ‖(hS.tiling D hD).pos v‖ := hS.le_norm v.2 hx
    linarith
  rintro x (hx | hx)
  · have := hcell x hx
    exact mem_closedBall_zero_iff.2 (by linarith)
  · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    rcases (hS.tiling D hD).toTilingData.dualPolytope_subset_cells v w hxw with hx' | hx'
    · have := hcell x hx'
      exact mem_closedBall_zero_iff.2 (by linarith)
    · obtain ⟨z, hzv, hzw⟩ := hw.2.1
      have h1 := hcell z hzv
      have h2 : ‖(hS.tiling D hD).pos w‖ ≤ 9 / 8 * ‖z‖ := hS.norm_le w.2 hzw
      have h3 : 7 / 8 * ‖x‖ ≤ ‖(hS.tiling D hD).pos w‖ := hS.le_norm w.2 hx'
      exact mem_closedBall_zero_iff.2 (by linarith)

/-- The real inequality behind the zero perimeter. -/
lemma exists_radius (hd : 2 ≤ d) (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (4 * r) ^ d * c ≤ ε * r := by
  set r : ℝ := min 1 (ε / (4 ^ d * c + 1)) with hr
  have hpos : 0 < 4 ^ d * c + 1 := by positivity
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : (4 ^ d * c) * r ≤ ε := by
    calc (4 ^ d * c) * r ≤ (4 ^ d * c + 1) * (ε / (4 ^ d * c + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hr0.le hpos.le
      _ = ε := by field_simp
  refine ⟨r, hr0, ?_⟩
  have hrd : r ^ d ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1 hd
  calc (4 * r) ^ d * c = 4 ^ d * c * r ^ d := by rw [mul_pow]; ring
    _ ≤ 4 ^ d * c * r ^ 2 := mul_le_mul_of_nonneg_left hrd (by positivity)
    _ = (4 ^ d * c * r) * r := by ring
    _ ≤ ε * r := mul_le_mul_of_nonneg_right hr2 hr0.le

/-- **Zero perimeter at `∞`**: one ball `B_r(0)` covers `X`, and `Vol(B̃_r ∪ B_r)/r ≲ r^{d-1} → 0`. -/
theorem zeroPerimeterAtInfinity_tiling (hd : 2 ≤ d) (hne : S.Nonempty) :
    ZeroPerimeterAtInfinity (hS.tiling D hD) := by
  intro ε hε
  set V : ℝ≥0∞ := volume (ball (0 : Euc d) 1) with hV
  have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨r, hr, hineq⟩ := exists_radius hd V.toReal ε ENNReal.toReal_nonneg hε
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : (r' : ℝ) = r := rfl
  refine ⟨fun _ => 0, fun j => if j = 0 then r' else 0, ?_, ?_⟩
  · rw [hS.singularSet_tiling hD hne]
    rintro _ rfl
    refine mem_iUnion.2 ⟨0, ?_⟩
    simp only [ite_true, hr']
    exact mem_ball_self (by positivity)
  · rw [tsum_eq_single 0]
    · simp only [ite_true, hr']
      have hsub : tildeRegion (hS.tiling D hD) (ball 0 r) ∪ ball 0 r ⊆ closedBall 0 (4 * r) := by
        refine union_subset ?_ ?_
        · refine iUnion₂_subset fun v hv => hS.starCell_tiling_subset hD (mem_ball_zero_iff.1 hv)
        · refine (ball_subset_closedBall).trans (closedBall_subset_closedBall (by linarith))
      refine ENNReal.div_le_of_le_mul ?_
      have hcoe : ((r' : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      rw [hcoe, ← ENNReal.ofReal_mul hε.le]
      calc volume (tildeRegion (hS.tiling D hD) (ball 0 r) ∪ ball 0 r)
          ≤ volume (closedBall (0 : Euc d) (4 * r)) := measure_mono hsub
        _ = ENNReal.ofReal ((4 * r) ^ d) * ENNReal.ofReal V.toReal := by
          rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
            ENNReal.ofReal_toReal hVfin]
        _ = ENNReal.ofReal ((4 * r) ^ d * V.toReal) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (ε * r) := ENNReal.ofReal_le_ofReal hineq
    · intro j hj
      simp only [hj, ↓reduceIte, NNReal.coe_zero, ball_zero]
      simp [tildeRegion, starRegion, OrthogonalTiling.interiorVertices]

end IsRadialNet

/-! ## Existence of radial nets -/

section Net

variable {R h : ℝ}

/-- The box `[-R, R]^d`. -/
noncomputable def centredBox (d : ℕ) (hR : 0 < R) : ConvexPolytope d :=
  boxPolytope (fun _ => -R) (fun _ => R) fun _ => by linarith

lemma mem_centredBox {hR : 0 < R} {x : Euc d} : x ∈ (centredBox d hR).carrier ↔ ∀ i, -R ≤ x i ∧ x i ≤ R := Iff.rfl

/-- **Existence of a radial net of a box**: cover the part of each dyadic shell in a slightly smaller box by a finite net with
tolerance proportional to the radius of the shell (`Metric.finite_approx_of_totallyBounded`). -/
theorem exists_isRadialNet (hd : 1 ≤ d) (hR : 0 < R) (hh : 0 < h) :
    ∃ S : Set (Euc d), IsRadialNet (centredBox d hR) S h ∧ S.Nonempty := by
  obtain ⟨C, hC⟩ := (centredBox d hR).compact.isBounded.exists_norm_le
  set R₀ : ℝ := max C 1 with hR₀
  have hR₀0 : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR₀ : ∀ x ∈ (centredBox d hR).carrier, ‖x‖ ≤ R₀ := fun x hx => (hC x hx).trans (le_max_left _ _)
  set η : ℝ := min (1 / 16) (h / (2 * R₀)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 16 := min_le_left _ _
  have hηh : η * R₀ ≤ h / 2 := by
    calc η * R₀ ≤ h / (2 * R₀) * R₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) hR₀0.le
      _ = h / 2 := by field_simp
  set ρ : ℝ := (1 - η) * R with hρ
  have hρR : ρ < R := by
    rw [hρ]
    nlinarith
  let lo : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * R₀
  let hi : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * R₀
  have hlo : ∀ k, 0 < lo k := fun k => by positivity
  let A : ℕ → Set (Euc d) := fun k => boxSet (fun _ => -ρ) (fun _ => ρ) ∩ {x | lo k ≤ ‖x‖ ∧ ‖x‖ ≤ hi k}
  have hA : ∀ k, IsCompact (A k) := fun k =>
    (isCompact_boxSet _ _).inter_right ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  let tol : ℕ → ℝ := fun k => min (h / 2) (lo k / 16)
  have htol : ∀ k, 0 < tol k := fun k => lt_min (by positivity) (by have := hlo k; positivity)
  choose t htA htfin hcover using fun k =>
    Metric.finite_approx_of_totallyBounded (hA k).totallyBounded (tol k) (htol k)
  have hnet : ∀ x ∈ (centredBox d hR).carrier, x ≠ 0 →
      ∃ p ∈ ⋃ k, t k, ‖x - p‖ ≤ ‖x‖ / 8 ∧ ‖x - p‖ ≤ h := by
    intro x hx hx0
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    set x' : Euc d := (1 - η) • x with hx'
    have h1η : 0 < 1 - η := by linarith
    have hnx' : ‖x'‖ = (1 - η) * ‖x‖ := by rw [hx', norm_smul, Real.norm_of_nonneg h1η.le]
    have hx'pos : 0 < ‖x'‖ := by
      rw [hnx']
      positivity
    have hx'le : ‖x'‖ ≤ R₀ := by
      rw [hnx']
      nlinarith [hKR₀ x hx, norm_nonneg x]
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := ‖x'‖ / R₀) (y := 1 / 2) (by positivity)
      ((div_le_one hR₀0).2 hx'le) (by norm_num) (by norm_num)
    have hlok : lo k ≤ ‖x'‖ := ((lt_div_iff₀ hR₀0).1 hk1).le
    have hhik : ‖x'‖ ≤ hi k := (div_le_iff₀ hR₀0).1 hk2
    have hx'A : x' ∈ A k := by
      refine ⟨fun i => ?_, hlok, hhik⟩
      have hi' := (mem_centredBox.1 hx) i
      have hcoord : x' i = (1 - η) * x i := by simp [hx']
      show -ρ ≤ x' i ∧ x' i ≤ ρ
      rw [hcoord, hρ]
      constructor <;> nlinarith [hi'.1, hi'.2]
    obtain ⟨y, hy, hx'y⟩ := mem_iUnion₂.1 (hcover k hx'A)
    have hx'y' : ‖x' - y‖ < tol k := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hx'y
    have hxx' : ‖x - x'‖ = η * ‖x‖ := by
      have : x - x' = η • x := by
        rw [hx', sub_smul, one_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg hη0.le]
    have htri : ‖x - y‖ ≤ ‖x - x'‖ + ‖x' - y‖ := by
      simpa using norm_add_le (x - x') (x' - y)
    refine ⟨y, mem_iUnion.2 ⟨k, hy⟩, ?_, ?_⟩
    · have h2 : tol k ≤ lo k / 16 := min_le_right _ _
      have h3 : ‖x'‖ ≤ ‖x‖ := by
        rw [hnx']
        nlinarith [norm_nonneg x]
      have h4 : η * ‖x‖ ≤ 1 / 16 * ‖x‖ := mul_le_mul_of_nonneg_right hη1 hxn.le
      linarith
    · have h2 : tol k ≤ h / 2 := min_le_left _ _
      have h4 : η * ‖x‖ ≤ η * R₀ := mul_le_mul_of_nonneg_left (hKR₀ x hx) hη0.le
      linarith
  have hint : interior (centredBox d hR).carrier = {x | ∀ i, -R < x i ∧ x i < R} :=
    interior_boxSet _ _
  refine ⟨⋃ k, t k, ⟨?_, ?_, ?_, ?_, hnet⟩, ?_⟩
  · rw [hint]
    exact fun i => ⟨by simpa using hR, by simpa using hR⟩
  · intro h0
    obtain ⟨k, hk⟩ := mem_iUnion.1 h0
    have := (htA k hk).2.1
    rw [norm_zero] at this
    exact absurd this (not_le.2 (hlo k))
  · intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    rw [hint]
    intro i
    have := (htA k hk).1 i
    simp only at this
    constructor <;> linarith [this.1, this.2]
  · intro r hr
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < r / R₀ by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ((finite_lt_nat N).biUnion fun k _ => htfin k).subset ?_
    rintro q ⟨hq, hqr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hq
    refine mem_iUnion₂.2 ⟨k, ?_, hk⟩
    by_contra hkN
    have hkN' : N ≤ k := not_lt.1 hkN
    have h1 : ‖q‖ ≤ hi k := (htA k hk).2.2
    have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkN'
    have h3 : (1 / 2 : ℝ) ^ N * R₀ < r := (lt_div_iff₀ hR₀0).1 hN
    have h4 : hi k ≤ (1 / 2 : ℝ) ^ N * R₀ := mul_le_mul_of_nonneg_right h2 hR₀0.le
    linarith
  · let i₀ : Fin d := ⟨0, hd⟩
    have hx : EuclideanSpace.single i₀ R ∈ (centredBox d hR).carrier := by
      refine mem_centredBox.2 fun i => ?_
      by_cases hi : i = i₀
      · subst hi
        simp only [PiLp.single_apply, ite_true]
        constructor <;> linarith
      · simp only [PiLp.single_apply, hi, ↓reduceIte]
        constructor <;> linarith
    have hx0 : EuclideanSpace.single i₀ R ≠ (0 : Euc d) := by
      simpa using hR.ne'
    obtain ⟨p, hp, -⟩ := hnet _ hx hx0
    exact ⟨p, hp⟩

end Net

/-! ## The sequence -/

section Sequence

/-- **An infinite tiling sequence with `X_n = {0}`** (request Q60, PW-SA Details (7)): for every bounded `D`, `2 ≤ d`, the clipped Voronoi
tessellations of radial nets of a box containing `D` satisfy `IsTilingSequenceFor`, with singular set `{0}` for every `n`. -/
theorem exists_isTilingSequenceFor_singularSet_eq (hd : 2 ≤ d) {D : Set (Euc d)} (hD : Bornology.IsBounded D) :
    ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G D ∧ ∀ n, singularSet (G n) = {0} := by
  obtain ⟨C, hC⟩ := hD.exists_norm_le
  set R : ℝ := max C 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDK : D ⊆ (centredBox d hR).carrier := by
    intro x hx
    refine mem_centredBox.2 fun i => ?_
    have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    have h2 : |x i| ≤ R := h1.trans ((hC x hx).trans (le_max_left _ _))
    exact abs_le.1 h2
  have hnet : ∀ n : ℕ, ∃ S : Set (Euc d), IsRadialNet (centredBox d hR) S (1 / ((n : ℝ) + 1)) ∧ S.Nonempty :=
    fun n => exists_isRadialNet (by omega) hR (by positivity)
  choose S hS hne using hnet
  refine ⟨fun n => (hS n).tiling D hDK, ?_, fun n => (hS n).singularSet_tiling hDK (hne n)⟩
  refine
    { locallyFinite := fun n => (hS n).graphLocallyFinite_tiling hDK
      domain_eq := fun n => by
        rw [(hS n).singularSet_tiling hDK (hne n)]
        rfl
      covers := fun n => ⟨fun x hx => ?_, (hS n).zeroPerimeterAtInfinity_tiling hDK hd (hne n)⟩
      bounded := fun n => ?_
      mesh := ?_ }
  · rw [(hS n).singularSet_tiling hDK (hne n)] at hx
    exact ((hS n).tiling D hDK).cells_cover_domain hx
  · refine (centredBox d hR).compact.isBounded.subset (iUnion_subset fun p => fun x hx => ?_)
    exact hx.1
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
      simpa using ENNReal.tendsto_ofReal h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      fun n => (hS n).mesh_tiling_le hDK (by positivity)

/-- **Non-vacuity for infinite tilings** (PW-SA, SA#06): the standing domains of `standingDomains_ball` carry a tiling sequence with
`X_n = {0} ⊆ D`, totally disconnected, and infinitely many cells. -/
theorem exists_infinite_tiling_witness (hd : 2 ≤ d) :
    StandingDomains d (ball (0 : Euc d) 1) (ball (0 : Euc d) 2) ∧
      ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G (ball (0 : Euc d) 2) ∧
        ∀ n, singularSet (G n) = {0} ∧ (0 : Euc d) ∈ ball (0 : Euc d) 2 ∧
          IsTotallyDisconnected (singularSet (G n)) ∧ Infinite (G n).V := by
  refine ⟨standingDomains_ball hd, ?_⟩
  obtain ⟨G, hG, hX⟩ := exists_isTilingSequenceFor_singularSet_eq hd (isBounded_ball (x := (0 : Euc d)) (r := 2))
  refine ⟨G, hG, fun n => ⟨hX n, mem_ball_self two_pos, ?_, ?_⟩⟩
  · rw [hX n]
    exact isTotallyDisconnected_singleton
  · by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h1 := singularSet_eq_empty_of_finite (G n)
    rw [hX n] at h1
    exact singleton_ne_empty _ h1

end Sequence

end ParameterizedWalk
