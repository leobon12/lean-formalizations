import ParameterizedWalk.Glue.VoronoiTiling

/-!
# Non-vacuity: quasi-uniform radial nets and the shape condition with `X_n = {0}` (PW-SHAPE)

PW-GLUE1's clipped Voronoi tessellations (`IsRadialNet.tiling`) have singular set `{0}`. Its nets come from compactness and
need not be quasi-uniform, so `ShapeCondition` (Paper Def 1.6) was not available for them. This file proves it for nets that
are also separated at the local scale `min(h, ‖x‖)/24` (`netScale`):

* `exists_isRadialNet_isScaleSeparated`: such nets exist, as maximal separated subsets of `int K \ {0}` (Zorn);
* `volume_voronoiSet_ge`: a Voronoi cell contains a homothetic copy of `K`, centred at its mark, of ratio comparable to the
  local scale, so `Vol(P_v) ≳ min(h, ‖v‖)^d`, with a constant which depends only on `K`;
* `ediam_starCell_tiling_le`: `diam Q_v ≤ 6 min(h, ‖v‖)`;
* `ediam_starCell_le_mul_volume_rpow`: the shape inequality with `α = 1/d` and a constant independent of `h`;
* `exists_isTilingSequenceFor_shapeCondition_singularSet_eq`: **for all `d ≥ 2` and bounded `D`, a tiling sequence with the shape
  condition and `X_n = {0}`.**
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ## Separation at the local scale -/

/-- The local scale `min(h, ‖x‖)/24` of a net of mesh `h` refining towards the origin. -/
noncomputable def netScale (h : ℝ) (x : Euc d) : ℝ := min h ‖x‖ / 24

lemma netScale_pos {h : ℝ} {x : Euc d} (hh : 0 < h) (hx : x ≠ 0) : 0 < netScale h x :=
  div_pos (lt_min hh (norm_pos_iff.2 hx)) (by norm_num)

lemma netScale_le_left (h : ℝ) (x : Euc d) : netScale h x ≤ h / 24 :=
  div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

lemma netScale_le_norm (h : ℝ) (x : Euc d) : netScale h x ≤ ‖x‖ / 24 :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

lemma netScale_mono (h : ℝ) {x y : Euc d} (hxy : ‖x‖ ≤ ‖y‖) : netScale h x ≤ netScale h y :=
  div_le_div_of_nonneg_right (min_le_min_left _ hxy) (by norm_num)

lemma netScale_le_two_mul {h : ℝ} (hh : 0 ≤ h) {x y : Euc d} (hxy : ‖x‖ ≤ 2 * ‖y‖) :
    netScale h x ≤ 2 * netScale h y := by
  have : min h ‖x‖ ≤ 2 * min h ‖y‖ := by
    rcases le_total h ‖y‖ with hy | hy
    · rw [min_eq_left hy]
      linarith [min_le_left h ‖x‖]
    · rw [min_eq_right hy]
      linarith [min_le_right h ‖x‖]
  unfold netScale
  linarith

/-- `S` is separated at the local scale: distinct points are at distance at least the scale of each of them. -/
def IsScaleSeparated (h : ℝ) (S : Set (Euc d)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → netScale h p ≤ ‖p - q‖

/-- Maximal separated subsets exist (Zorn). -/
theorem exists_maximal_isScaleSeparated (h : ℝ) (A : Set (Euc d)) :
    ∃ S, Maximal (fun S => S ⊆ A ∧ IsScaleSeparated h S) S := by
  obtain ⟨m, hm⟩ := zorn_subset {S | S ⊆ A ∧ IsScaleSeparated h S} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩ hpq
    rcases hchain.total hs ht with hst | hts
    · exact (hc ht).2 p (hst hp) q hq hpq
    · exact (hc hs).2 p hp q (hts hq) hpq)
  exact ⟨m, hm⟩

/-- A maximal separated subset of `A` has a point within twice the scale of every nonzero point of `A`. -/
lemma exists_norm_sub_lt_of_maximal {h : ℝ} (hh : 0 < h) {A S : Set (Euc d)}
    (hS : Maximal (fun S => S ⊆ A ∧ IsScaleSeparated h S) S) {x : Euc d} (hx : x ∈ A) (hx0 : x ≠ 0) :
    ∃ p ∈ S, ‖x - p‖ < 2 * netScale h x := by
  have hpos := netScale_pos hh hx0
  by_cases hxS : x ∈ S
  · refine ⟨x, hxS, ?_⟩
    rw [sub_self, norm_zero]
    positivity
  by_contra hcon
  push Not at hcon
  have hins : insert x S ⊆ A ∧ IsScaleSeparated h (insert x S) := by
    refine ⟨insert_subset hx hS.prop.1, ?_⟩
    rintro p (rfl | hp) q (rfl | hq) hpq
    · exact absurd rfl hpq
    · linarith [hcon q hq]
    · by_contra hlt
      rw [not_le] at hlt
      have h1 : ‖p‖ ≤ ‖q‖ + ‖p - q‖ := by simpa using norm_add_le q (p - q)
      have h2 := netScale_le_norm h p
      have h3 := netScale_le_two_mul hh.le (x := p) (y := q) (by linarith [norm_nonneg p, norm_nonneg q])
      have h4 := hcon p hp
      rw [norm_sub_rev] at h4
      linarith
    · exact hS.prop.2 p hp q hq hpq
  exact hxS (hS.le_of_ge hins (subset_insert _ _) (mem_insert _ _))

lemma norm_sub_le_add_norm_sub (x y z : Euc d) : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
  simpa [dist_eq_norm] using dist_triangle_right x y z

lemma volume_carrier_ne_zero (K : ConvexPolytope d) : volume K.carrier ≠ 0 := fun h0 =>
  (isOpen_interior.measure_pos volume K.interior_nonempty).ne' (measure_mono_null interior_subset h0)

/-- A subset of a compact set whose points are uniformly separated is finite. -/
lemma finite_of_forall_le_norm_sub {K T : Set (Euc d)} (hK : IsCompact K) (hT : T ⊆ K) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → r ≤ ‖p - q‖) : T.Finite := by
  obtain ⟨t, -, htfin, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (r / 2) (by positivity)
  refine (htfin.biUnion fun y _ => (?_ : (T ∩ ball y (r / 2)).Finite)).subset fun p hp => ?_
  · refine Set.Subsingleton.finite fun p hp q hq => ?_
    by_contra hpq
    have h1 := hsep p hp.1 q hq.1 hpq
    have h2 : ‖p - y‖ < r / 2 := by simpa [dist_eq_norm] using mem_ball.1 hp.2
    have h3 : ‖q - y‖ < r / 2 := by simpa [dist_eq_norm] using mem_ball.1 hq.2
    have h4 : ‖p - q‖ ≤ ‖p - y‖ + ‖q - y‖ := norm_sub_le_add_norm_sub _ _ _
    linarith
  · obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hcover (hT hp))
    exact mem_iUnion₂.2 ⟨y, hy, hp, hpy⟩

/-- **Existence of quasi-uniform radial nets**: a maximal separated subset of `int K \ {0}` is a radial net. A point `x ∈ K` is
first moved inside, to `(1 - η) x` with `η ‖x‖ = netScale h x`. -/
theorem exists_isRadialNet_isScaleSeparated (K : ConvexPolytope d) (h0 : (0 : Euc d) ∈ interior K.carrier)
    {h : ℝ} (hh : 0 < h) : ∃ S, IsRadialNet K S h ∧ IsScaleSeparated h S := by
  obtain ⟨S, hS⟩ := exists_maximal_isScaleSeparated h (interior K.carrier \ {(0 : Euc d)})
  have hsub := hS.prop.1
  have hsep := hS.prop.2
  refine ⟨S, ⟨h0, fun h' => (hsub h').2 rfl, fun p hp => (hsub hp).1, fun r hr => ?_, fun x hx hx0 => ?_⟩, hsep⟩
  · refine finite_of_forall_le_norm_sub (r := min h r / 24) K.compact
      (fun q hq => interior_subset (hsub hq.1).1) (div_pos (lt_min hh hr) (by norm_num)) fun p hp q hq hpq => ?_
    exact (div_le_div_of_nonneg_right (min_le_min_left _ hp.2) (by norm_num)).trans (hsep p hp.1 q hq.1 hpq)
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hρ := netScale_pos hh hx0
    set ρ := netScale h x with hρdef
    have hρn : ρ ≤ ‖x‖ / 24 := netScale_le_norm h x
    have hρh : ρ ≤ h / 24 := netScale_le_left h x
    set η : ℝ := ρ / ‖x‖ with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 / 24 := by
      rw [hη, div_le_iff₀ hxn]
      linarith
    have hηx : η * ‖x‖ = ρ := by
      rw [hη]
      field_simp
    set x' : Euc d := (1 - η) • x with hx'
    have h1η : 0 < 1 - η := by linarith
    have hx'int : x' ∈ interior K.carrier := by
      have := K.convex.combo_interior_self_mem_interior h0 hx hη0 h1η.le (by ring)
      simpa [hx'] using this
    have hx'0 : x' ≠ 0 := smul_ne_zero h1η.ne' hx0
    have hx'n : ‖x'‖ ≤ ‖x‖ := by
      rw [hx', norm_smul, Real.norm_of_nonneg h1η.le]
      nlinarith
    obtain ⟨p, hp, hxp⟩ := exists_norm_sub_lt_of_maximal hh hS (x := x') ⟨hx'int, hx'0⟩ hx'0
    have hscale := netScale_mono h hx'n
    have hxx' : ‖x - x'‖ = ρ := by
      have : x - x' = η • x := by
        rw [hx', sub_smul, one_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg hη0.le, hηx]
    have htri : ‖x - p‖ ≤ ‖x - x'‖ + ‖x' - p‖ := by simpa using norm_add_le (x - x') (x' - p)
    have hfin : ‖x - p‖ ≤ 3 * ρ := by
      rw [← hρdef] at hscale
      linarith
    exact ⟨p, hp, by linarith, by linarith⟩

/-! ## Volume of a cell -/

section Volume

variable {K : ConvexPolytope d} {S : Set (Euc d)} {h : ℝ}

/-- The part of `K` near a mark lies in the Voronoi cell of the mark. -/
lemma mem_voronoiSet_of_norm_sub_le (hsep : IsScaleSeparated h S) {p x : Euc d} (hp : p ∈ S)
    (hxK : x ∈ K.carrier) (hx : ‖x - p‖ ≤ netScale h p / 2) : x ∈ voronoiSet K S p := by
  refine ⟨hxK, fun q hq => ?_⟩
  by_cases hqp : q = p
  · rw [hqp]
  have h1 := hsep p hp q hq (Ne.symm hqp)
  have h2 : ‖p - q‖ ≤ ‖x - p‖ + ‖x - q‖ := by
    rw [norm_sub_rev x p, norm_sub_rev x q]
    exact norm_sub_le_add_norm_sub _ _ _
  linarith

/-- **A cell contains a small homothetic copy of `K`** centred at its mark, so its volume is at least `t^d Vol(K)`. -/
theorem volume_voronoiSet_ge (hsep : IsScaleSeparated h S) {B t : ℝ} (hB : ∀ y ∈ K.carrier, ‖y‖ ≤ B) {p : Euc d}
    (hp : p ∈ S) (hpK : p ∈ K.carrier) (ht0 : 0 < t) (ht1 : t ≤ 1) (htB : t * (2 * B) ≤ netScale h p / 2) :
    ENNReal.ofReal (t ^ d) * volume K.carrier ≤ volume (voronoiSet K S p) := by
  have himage : AffineMap.homothety p t '' K.carrier ⊆ voronoiSet K S p := by
    rintro _ ⟨y, hy, rfl⟩
    have e : AffineMap.homothety p t y = t • (y - p) + p := by simp [AffineMap.homothety_apply]
    rw [e]
    refine mem_voronoiSet_of_norm_sub_le hsep hp ?_ ?_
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

/-! ## The shape inequality -/

namespace IsRadialNet

variable {K : ConvexPolytope d} {S : Set (Euc d)} {h : ℝ} (hS : IsRadialNet K S h) {D : Set (Euc d)}
  (hD : D ⊆ K.carrier)

include hS in
/-- A point of the cell of `p` is within `min(h, ‖p‖)` of `p`. -/
lemma norm_sub_le_min {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) :
    ‖x - p‖ ≤ h ∧ ‖x - p‖ ≤ ‖p‖ / 7 := by
  have h1 := hS.dist_le hp hx
  have h2 := hS.le_norm hp hx
  exact ⟨h1.2, by linarith [h1.1]⟩

/-- The star cell of `v` lies in the ball of radius `3 min(h, ‖v‖)` around `v`. -/
lemma norm_sub_le_of_mem_starCell {v : (hS.tiling D hD).V} {x : Euc d} (hx : x ∈ starCell (hS.tiling D hD) v) :
    ‖x - (hS.tiling D hD).pos v‖ ≤ 3 * min h ‖(hS.tiling D hD).pos v‖ := by
  have hself : ∀ y ∈ ((hS.tiling D hD).cell v).carrier,
      ‖y - (hS.tiling D hD).pos v‖ ≤ 3 * min h ‖(hS.tiling D hD).pos v‖ := fun y hy => by
    obtain ⟨h1, h2⟩ := hS.norm_sub_le_min v.2 hy
    have hnv := norm_nonneg ((hS.tiling D hD).pos v)
    have h1' : ‖y - (hS.tiling D hD).pos v‖ ≤ h := h1
    have h2' : ‖y - (hS.tiling D hD).pos v‖ ≤ ‖(hS.tiling D hD).pos v‖ / 7 := h2
    have h0 := norm_nonneg (y - (hS.tiling D hD).pos v)
    rcases le_total h ‖(hS.tiling D hD).pos v‖ with hle | hle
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
  obtain ⟨hzv1, hzv2⟩ : ‖z - (hS.tiling D hD).pos v‖ ≤ h ∧ ‖z - (hS.tiling D hD).pos v‖ ≤ ‖(hS.tiling D hD).pos v‖ / 7 :=
    hS.norm_sub_le_min v.2 hzv
  obtain ⟨hzw1, hzw2⟩ : ‖z - (hS.tiling D hD).pos w‖ ≤ h ∧ ‖z - (hS.tiling D hD).pos w‖ ≤ ‖(hS.tiling D hD).pos w‖ / 7 :=
    hS.norm_sub_le_min w.2 hzw
  obtain ⟨hxw1, hxw2⟩ : ‖x - (hS.tiling D hD).pos w‖ ≤ h ∧ ‖x - (hS.tiling D hD).pos w‖ ≤ ‖(hS.tiling D hD).pos w‖ / 7 :=
    hS.norm_sub_le_min w.2 hx'
  have hw1 : ‖(hS.tiling D hD).pos w‖ ≤ 9 / 8 * ‖z‖ := hS.norm_le w.2 hzw
  have hz1 : 7 / 8 * ‖z‖ ≤ ‖(hS.tiling D hD).pos v‖ := hS.le_norm v.2 hzv
  have htri : ‖x - (hS.tiling D hD).pos v‖ ≤ ‖x - (hS.tiling D hD).pos w‖ + ‖z - (hS.tiling D hD).pos w‖ +
      ‖z - (hS.tiling D hD).pos v‖ := by
    have h1 : ‖x - (hS.tiling D hD).pos v‖ ≤ ‖x - z‖ + ‖z - (hS.tiling D hD).pos v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖x - z‖ ≤ ‖x - (hS.tiling D hD).pos w‖ + ‖z - (hS.tiling D hD).pos w‖ := norm_sub_le_add_norm_sub _ _ _
    linarith
  have hnv := norm_nonneg ((hS.tiling D hD).pos v)
  rcases le_total h ‖(hS.tiling D hD).pos v‖ with hle | hle
  · rw [min_eq_left hle]
    linarith
  · rw [min_eq_right hle]
    linarith

/-- **`diam Q_v ≤ 6 min(h, ‖v‖)`.** -/
theorem ediam_starCell_tiling_le (v : (hS.tiling D hD).V) :
    Metric.ediam (starCell (hS.tiling D hD) v) ≤
      ENNReal.ofReal (6 * min h ‖(hS.tiling D hD).pos v‖) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hS.norm_sub_le_of_mem_starCell hD hx
  have h2 := hS.norm_sub_le_of_mem_starCell hD hy
  have h3 : dist x y ≤ ‖x - (hS.tiling D hD).pos v‖ + ‖y - (hS.tiling D hD).pos v‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le_add_norm_sub _ _ _
  linarith

/-- **The shape inequality** for a separated radial net: `diam Q_v ≤ C Vol(Q_v)^{1/d}`, where `C` depends only on `K`
(not on the mesh `h`, nor on the net). -/
theorem ediam_starCell_le_mul_volume_rpow (hd : 1 ≤ d) (hh : 0 < h) (hsep : IsScaleSeparated h S) {B : ℝ} (hB0 : 0 < B)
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
  have hp0 : p ≠ 0 := hS.ne_zero hpS
  set m : ℝ := min h ‖p‖ with hm
  have hm0 : 0 < m := lt_min hh (norm_pos_iff.2 hp0)
  have hmB : m ≤ B := (min_le_right _ _).trans (hB p (hS.mem_carrier hpS))
  set t : ℝ := m / (96 * B) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    linarith
  have htB : t * (2 * B) ≤ netScale h p / 2 := by
    have : t * (2 * B) = m / 48 := by
      rw [ht]
      field_simp
      norm_num
    rw [this]
    simp only [netScale, ← hm]
    linarith
  -- the lower bound on the volume
  have hvol : ENNReal.ofReal t * W ≤ volume (starCell (hS.tiling D hD) v) ^ (d : ℝ)⁻¹ := by
    have h1 := volume_voronoiSet_ge (K := K) hsep hB hpS (hS.mem_carrier hpS) ht0 ht1 htB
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

end IsRadialNet

/-! ## The sequence -/

section Sequence

/-- The clipped Voronoi tessellations of a sequence of radial nets of `K ⊇ D`, with mesh tending to zero, form a tiling sequence
(the proof of `exists_isTilingSequenceFor_singularSet_eq`, for any sequence of nets). -/
theorem isTilingSequenceFor_tiling (hd : 2 ≤ d) {K : ConvexPolytope d} {S : ℕ → Set (Euc d)} {h : ℕ → ℝ}
    (hS : ∀ n, IsRadialNet K (S n) (h n)) (hne : ∀ n, (S n).Nonempty) (hh : ∀ n, 0 ≤ h n)
    (hlim : Tendsto h atTop (𝓝 0)) {D : Set (Euc d)} (hD : D ⊆ K.carrier) :
    IsTilingSequenceFor (fun n => (hS n).tiling D hD) D := by
  refine
    { locallyFinite := fun n => (hS n).graphLocallyFinite_tiling hD
      domain_eq := fun n => by
        rw [(hS n).singularSet_tiling hD (hne n)]
        rfl
      covers := fun n => ⟨fun x hx => ?_, (hS n).zeroPerimeterAtInfinity_tiling hD hd (hne n)⟩
      bounded := fun n => ?_
      mesh := ?_ }
  · rw [(hS n).singularSet_tiling hD (hne n)] at hx
    exact ((hS n).tiling D hD).cells_cover_domain hx
  · exact K.compact.isBounded.subset (iUnion_subset fun p => fun x hx => hx.1)
  · have hlim' : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * h n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hlim.const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => bot_le)
      fun n => (hS n).mesh_tiling_le hD (hh n)

/-- A box has a separated radial net, which is nonempty. -/
theorem exists_isRadialNet_centredBox (hd : 1 ≤ d) {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    ∃ S : Set (Euc d), IsRadialNet (centredBox d hR) S h ∧ IsScaleSeparated h S ∧ S.Nonempty := by
  have hint : interior (centredBox d hR).carrier = {x | ∀ i, -R < x i ∧ x i < R} := interior_boxSet _ _
  have h0 : (0 : Euc d) ∈ interior (centredBox d hR).carrier := by
    rw [hint]
    exact fun i => ⟨by simpa using hR, by simpa using hR⟩
  obtain ⟨S, hS, hsep⟩ := exists_isRadialNet_isScaleSeparated (centredBox d hR) h0 hh
  refine ⟨S, hS, hsep, ?_⟩
  let i₀ : Fin d := ⟨0, hd⟩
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
  obtain ⟨p, hp, -⟩ := hS.net _ hx hx0
  exact ⟨p, hp⟩

/-- **The shape branches are non-vacuous with `X_n ≠ ∅`** (packet PW-SHAPE; PW-SA, SA#06): for all `d ≥ 2` and bounded `D` there
is a tiling sequence of `D` with the shape condition (Paper Def 1.6, with `α = 1/d`) and `X_n = {0}`, totally disconnected. -/
theorem exists_isTilingSequenceFor_shapeCondition_singularSet_eq (hd : 2 ≤ d) {D : Set (Euc d)}
    (hD : Bornology.IsBounded D) :
    ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G D ∧ ShapeCondition G ∧ ∀ n, singularSet (G n) = {0} := by
  obtain ⟨C, hC⟩ := hD.exists_norm_le
  set R : ℝ := max C 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDK : D ⊆ (centredBox d hR).carrier := by
    intro x hx
    refine mem_centredBox.2 fun i => ?_
    have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    have h2 : |x i| ≤ R := h1.trans ((hC x hx).trans (le_max_left _ _))
    exact abs_le.1 h2
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose S hS hsep hne using fun n : ℕ => exists_isRadialNet_centredBox (d := d) (by omega) hR (hpos n)
  obtain ⟨B₀, hB₀⟩ := (centredBox d hR).compact.isBounded.exists_norm_le
  set B : ℝ := max B₀ 1 with hBdef
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB : ∀ y ∈ (centredBox d hR).carrier, ‖y‖ ≤ B := fun y hy => (hB₀ y hy).trans (le_max_left _ _)
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hV0 : volume (centredBox d hR).carrier ≠ 0 := volume_carrier_ne_zero _
  have hVt : volume (centredBox d hR).carrier ≠ ⊤ := (centredBox d hR).compact.measure_lt_top.ne
  have hdinv : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hW : 0 < (volume (centredBox d hR).carrier ^ (d : ℝ)⁻¹).toReal := by
    refine ENNReal.toReal_pos ?_ (ENNReal.rpow_ne_top_of_nonneg hdinv.le hVt)
    simp [ENNReal.rpow_eq_zero_iff, hV0, hVt, hdinv]
  refine ⟨fun n => (hS n).tiling D hDK, isTilingSequenceFor_tiling hd hS hne (fun n => (hpos n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat hDK, ?_, fun n => (hS n).singularSet_tiling hDK (hne n)⟩
  exact ⟨576 * B / (volume (centredBox d hR).carrier ^ (d : ℝ)⁻¹).toReal, (d : ℝ)⁻¹, by positivity, hdinv, fun n v =>
    (hS n).ediam_starCell_le_mul_volume_rpow hDK hd1 (hpos n) (hsep n) hB0 hB v⟩

end Sequence

end ParameterizedWalk
