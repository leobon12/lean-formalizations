import GMCTilings.Voronoi.Retained

/-!
# Deterministic geometry behind Lemma 7.9

* `exists_net`: a finite `ε`-net of a ball with at most `(2 (R + 1) / ε)^d` points (T7's `G_j`; by Mathlib's packing numbers and comparison of
  volumes);
* `SepCover`: T7's Lemma 7.9 (a) and (b) as a deterministic hypothesis on a set of nuclei; `SepCover.subset_closedBall`,
  `SepCover.norm_sub_le_of_facet`, `SepCover.closedBall_subset`, `SepCover.mem_of_facet`: (c) and (e); `SepCover.volume_cell_ge`: the volume
  bound behind (c), (d).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The number of `ε`-separated points in a ball, by comparison of volumes. -/
lemma card_le_of_separated {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) (F : Finset (Euc d))
    (hF : (F : Set (Euc d)) ⊆ closedBall 0 R) (hsep : (F : Set (Euc d)).Pairwise fun x y => ε ≤ dist x y) :
    (F.card : ℝ) ≤ (2 * (R + 1) / ε) ^ d := by
  classical
  have hε2 : 0 < ε / 2 := by positivity
  have hV0 : volume (ball (0 : Euc d) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (F : Set (Euc d)).PairwiseDisjoint fun z => ball z (ε / 2) := by
    intro x hx y hy hxy
    refine ball_disjoint_ball ?_
    have := hsep hx hy hxy
    linarith
  have hsub : (⋃ z ∈ F, ball z (ε / 2)) ⊆ ball (0 : Euc d) (R + 1) := by
    refine iUnion₂_subset fun z hz x hx => ?_
    have h1 : dist z 0 ≤ R := mem_closedBall.1 (hF hz)
    have h2 : dist x z < ε / 2 := mem_ball.1 hx
    rw [mem_ball]
    linarith [dist_triangle x z 0]
  have hsum := measure_mono (μ := (volume : Measure (Euc d))) hsub
  rw [measure_biUnion_finset hdisj fun z _ => measurableSet_ball] at hsum
  simp_rw [Measure.addHaar_ball_of_pos volume _ hε2] at hsum
  rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < R + 1), Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_le_mul_iff_left hV0 hVt, finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hval : (2 * (R + 1) / ε) ^ d = (R + 1) ^ d / (ε / 2) ^ d := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [hval, le_div_iff₀ (by positivity)]
  exact hsum

/-- **A finite `ε`-net of a ball.** -/
theorem exists_net {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : Finset (Euc d), (T : Set (Euc d)) ⊆ closedBall 0 R ∧ (T.card : ℝ) ≤ (2 * (R + 1) / ε) ^ d ∧
      ∀ y ∈ closedBall (0 : Euc d) R, ∃ z ∈ T, dist y z ≤ ε := by
  classical
  set A : Set (Euc d) := closedBall 0 R with hA
  set ε' : ℝ≥0 := ε.toNNReal with hε'
  have hcoe : ((ε' : ℝ≥0) : ℝ) = ε := Real.coe_toNNReal _ hε.le
  have hsepdist : ∀ {C : Set (Euc d)}, IsSeparated (ε' : ℝ≥0∞) C → C.Pairwise fun x y => ε ≤ dist x y := by
    intro C hC x hx y hy hxy
    have h1 : (ε' : ℝ≥0∞) < edist x y := hC hx hy hxy
    rw [edist_nndist, ENNReal.coe_lt_coe] at h1
    have h2 : (ε' : ℝ) < nndist x y := by exact_mod_cast h1
    rw [hcoe] at h2
    exact h2.le
  set B : ℕ := ⌈(2 * (R + 1) / ε) ^ d⌉₊ with hB
  have hfinite : ∀ C : Set (Euc d), C ⊆ A → IsSeparated (ε' : ℝ≥0∞) C → C.encard ≤ B := by
    intro C hCA hC
    by_contra hcon
    rw [not_le] at hcon
    have hle : ((B + 1 : ℕ) : ℕ∞) ≤ C.encard := by
      rw [Nat.cast_succ]
      exact Order.add_one_le_of_lt hcon
    obtain ⟨t, htC, htcard⟩ := Set.exists_subset_encard_eq hle
    have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
    have hcard := card_le_of_separated hR hε hε1 htfin.toFinset (by simpa using htC.trans hCA)
      (by simpa using (hsepdist hC).mono htC)
    have hcardeq : htfin.toFinset.card = B + 1 := by
      have := htfin.encard_eq_coe_toFinset_card
      rw [htcard] at this
      exact_mod_cast this.symm
    rw [hcardeq] at hcard
    have := Nat.le_ceil ((2 * (R + 1) / ε) ^ d)
    push_cast at hcard
    linarith
  have hpack : packingNumber ε' A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top B) ?_
    exact iSup_le fun C => iSup_le fun hCA => iSup_le fun hC => hfinite C hCA hC
  set N := maximalSeparatedSet ε' A with hN
  have hNsub : N ⊆ A := maximalSeparatedSet_subset
  have hNsep : IsSeparated (ε' : ℝ≥0∞) N := isSeparated_maximalSeparatedSet
  have hNfin : N.Finite := Set.finite_of_encard_le_coe (hfinite N hNsub hNsep)
  refine ⟨hNfin.toFinset, by simpa using hNsub, card_le_of_separated hR hε hε1 _ (by simpa using hNsub)
    (by simpa using hsepdist hNsep), fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := isCover_maximalSeparatedSet hpack hy
  refine ⟨z, by simpa using hz, ?_⟩
  have h1 : edist y z ≤ ε' := hyz
  rw [edist_nndist, ENNReal.coe_le_coe] at h1
  have h2 : (nndist y z : ℝ) ≤ ε' := by exact_mod_cast h1
  rwa [hcoe] at h2

/-- T7's Lemma 7.9 (a), (b) at radius `R`, scales `s` and `c`, as a hypothesis on the nuclei. -/
structure SepCover (S : Set (Euc d)) (R s c : ℝ) : Prop where
  c_pos : 0 < c
  c_le : c ≤ 1 / 4
  s_pos : 0 < s
  s_le : s ≤ 1
  sep : ∀ v ∈ S, ∀ w ∈ S, ‖v‖ ≤ R + 3 → ‖w‖ ≤ R + 3 → v ≠ w → s ≤ ‖v - w‖
  cover : ∀ y : Euc d, ‖y‖ ≤ R + 2 → ∃ v ∈ S, ‖y - v‖ ≤ c

namespace SepCover

variable {S : Set (Euc d)} {R s c : ℝ} (h : SepCover S R s c)
include h

/-- A point of a cell in `K₂` is within `c` of its nucleus. -/
lemma norm_sub_le_cover {v y : Euc d} (hy : y ∈ voronoiCell S v) (hyR : ‖y‖ ≤ R + 2) : ‖y - v‖ ≤ c := by
  obtain ⟨u, hu, hyu⟩ := h.cover y hyR
  exact (hy u hu).trans hyu

/-- **(c)**: a cell meeting `K₁` lies in the ball of radius `c` around its nucleus. -/
theorem norm_sub_le_of_mem {v y z : Euc d} (hy : y ∈ voronoiCell S v) (hyR : ‖y‖ ≤ R + 1) (hz : z ∈ voronoiCell S v) :
    ‖z - v‖ ≤ c := by
  have hyv := h.norm_sub_le_cover hy (by linarith)
  have hc := h.c_le
  have hv : ‖v‖ ≤ R + 1 + c := by
    have : ‖v‖ ≤ ‖y‖ + ‖y - v‖ := by
      simpa using norm_sub_le y (y - v)
    linarith
  by_contra hcon
  rw [not_le] at hcon
  have hc0 := h.c_pos
  set r := min ‖z - v‖ (1 / 2) with hr
  have hrc : c < r := lt_min hcon (by linarith)
  have hzv : 0 < ‖z - v‖ := by linarith
  set t : ℝ := r / ‖z - v‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hzv).2 (min_le_left _ _)
  set z' : Euc d := v + t • (z - v) with hz'
  have hz'v : z' - v = t • (z - v) := by rw [hz', add_sub_cancel_left]
  have hnorm : ‖z' - v‖ = r := by
    rw [hz'v, norm_smul, Real.norm_of_nonneg ht0, ht]
    field_simp
  have hmem : z' ∈ voronoiCell S v := by
    have := convex_voronoiCell S v (self_mem_voronoiCell S v) hz (sub_nonneg.2 ht1) ht0 (by ring)
    have e : (1 - t) • v + t • z = z' := by
      rw [hz', smul_sub, sub_smul, one_smul]
      abel
    rwa [e] at this
  have hz'R : ‖z'‖ ≤ R + 2 := by
    have h1 : ‖z'‖ ≤ ‖v‖ + ‖z' - v‖ := by simpa using norm_add_le v (z' - v)
    have h2 : r ≤ 1 / 2 := min_le_right _ _
    linarith
  have := h.norm_sub_le_cover hmem hz'R
  linarith

/-- **(c)**: a neighbour of a cell meeting `K₁` is within `2c`. -/
theorem norm_sub_le_of_facet {v w y z : Euc d} (hw : w ∈ S) (hv : v ∈ S) (hy : y ∈ voronoiCell S v) (hyR : ‖y‖ ≤ R + 1)
    (hzv : z ∈ voronoiCell S v) (hzw : z ∈ voronoiCell S w) : ‖w - v‖ ≤ 2 * c := by
  have h1 := h.norm_sub_le_of_mem hy hyR hzv
  have h2 : ‖z - w‖ ≤ ‖z - v‖ := hzw v hv
  have h3 : ‖w - v‖ ≤ ‖z - w‖ + ‖z - v‖ := by
    rw [norm_sub_rev z w]
    simpa using norm_sub_le_norm_sub_add_norm_sub w z v
  have _ := hw
  linarith

/-- **(c)**: the ball of radius `s/2` around the nucleus lies in the cell. -/
theorem closedBall_subset {v y : Euc d} (hv : v ∈ S) (hy : y ∈ voronoiCell S v) (hyR : ‖y‖ ≤ R + 1) :
    closedBall v (s / 2) ⊆ voronoiCell S v := by
  have hyv := h.norm_sub_le_cover hy (by linarith)
  have hc := h.c_le
  have hs1 := h.s_le
  have hvn : ‖v‖ ≤ R + 1 + 1 / 4 := by
    have : ‖v‖ ≤ ‖y‖ + ‖y - v‖ := by
      simpa using norm_sub_le y (y - v)
    linarith
  refine closedBall_subset_voronoiCell fun w hw hwv => ?_
  by_contra hlt
  rw [not_le] at hlt
  have hwn : ‖w‖ ≤ R + 3 := by
    have : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by simpa using norm_add_le v (w - v)
    linarith
  have := h.sep w hw v hv hwn (by linarith) hwv
  linarith

/-- **(e)**: the facet of a cell meeting `K₀` lies in `K₁`. -/
theorem norm_le_of_facet {v y z : Euc d} (hy : y ∈ voronoiCell S v) (hyR : ‖y‖ ≤ R) (hzv : z ∈ voronoiCell S v) :
    ‖z‖ ≤ R + 1 := by
  have h1 := h.norm_sub_le_of_mem hy (by linarith) hzv
  have h2 := h.norm_sub_le_of_mem hy (by linarith) hy
  have hc := h.c_le
  have h3 : ‖z‖ ≤ ‖y‖ + ‖z - v‖ + ‖y - v‖ := by
    have e : z = y + (z - v) - (y - v) := by abel
    calc ‖z‖ = ‖y + (z - v) - (y - v)‖ := by rw [← e]
      _ ≤ ‖y + (z - v)‖ + ‖y - v‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + ‖z - v‖ + ‖y - v‖ := by gcongr; exact norm_add_le _ _
  linarith

/-- The diameter of a cell meeting `K₁`. -/
theorem ediam_le {v y : Euc d} (hy : y ∈ voronoiCell S v) (hyR : ‖y‖ ≤ R + 1) :
    ediam (voronoiCell S v) ≤ ENNReal.ofReal (2 * c) := by
  refine Metric.ediam_le fun a ha b hb => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := h.norm_sub_le_of_mem hy hyR ha
  have h2 := h.norm_sub_le_of_mem hy hyR hb
  rw [dist_eq_norm]
  have e : a - b = (a - v) - (b - v) := by abel
  rw [e]
  linarith [norm_sub_le (a - v) (b - v)]

/-- **(c)**: the volume of a cell meeting `K₁`. -/
theorem volume_cell_ge {v y : Euc d} (hv : v ∈ S) (hy : y ∈ voronoiCell S v) (hyR : ‖y‖ ≤ R + 1) :
    ENNReal.ofReal ((s / 2) ^ d) * volume (ball (0 : Euc d) 1) ≤ volume (voronoiCell S v) := by
  have hs := h.s_pos
  have h1 := measure_mono (μ := (volume : Measure (Euc d))) (ball_subset_closedBall.trans (h.closedBall_subset hv hy hyR))
  rwa [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < s / 2), finrank_euclideanSpace_fin] at h1

end SepCover

end GMCTilings.Voronoi
