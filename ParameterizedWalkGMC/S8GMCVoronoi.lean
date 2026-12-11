import GMCTilings.Voronoi.SepCover
import ParameterizedWalk.Paper.S1

/-!
# Retained Voronoi cells near `V̄` (packet PW2-G, Proposition 8.10, deterministic part)

Proposition 8.10 of the revised paper retains "the full cells that meet `V`" of the Voronoi tessellation of a point set
(the atoms of a Poisson process on `D`). This file is the deterministic geometry behind its proof ([BRG25] Proposition 1.1 and
Lemma 5.1: inner and outer radius bounds for the retained cells; Lemma 8.8: the shape condition), in the local form needed
here: the points live in `D` only, so separation and covering are assumed only near `K ⊇ V` (GMCTilings' `SepCover` is the
same hypothesis around balls centred at `0`).

* `retained S V`: the nuclei `v ∈ S` whose Voronoi cell meets `V`;
* `LocalSepCover S K ρ s c`: distinct nuclei within `3ρ` of `K` are `s`-separated, every point within `2ρ` of `K` is within
  `c ≤ ρ/4` of a nucleus;
* `LocalSepCover.norm_sub_le_of_mem`, `.ediam_le`, `.closedBall_subset`, `.volume_cell_ge`: a cell meeting `K` lies in the
  `c`-ball around its nucleus and contains the `s/2`-ball;
* `exists_retainedTilings`: along a sequence with `c_n → 0` and `c_n ≤ C₀ s_n^κ`, the retained cells form, for every `n`, a
  finite orthogonal tiling graph (a Voronoi patch, vertex set exactly the retained nuclei) covering `V`, and the sequence is a
  tiling sequence for `V` (`IsTilingSequenceFor`: zero perimeter at `∞`, bounded, mesh `→ 0`) with the shape condition.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParameterizedWalkGMC

open BouRabeeGwynne ParameterizedWalk GMCTilings GMCTilings.Voronoi

variable {d : ℕ}

/-! ### Neighbourhoods and retained nuclei -/

/-- The closed `r`-neighbourhood of `K`, as an explicit set. -/
def nbhd (K : Set (Euc d)) (r : ℝ) : Set (Euc d) := {y | ∃ k ∈ K, dist y k ≤ r}

theorem subset_nbhd {K : Set (Euc d)} {r : ℝ} (hr : 0 ≤ r) : K ⊆ nbhd K r :=
  fun y hy => ⟨y, hy, by rw [dist_self]; exact hr⟩

theorem nbhd_mono {K : Set (Euc d)} {r r' : ℝ} (h : r ≤ r') : nbhd K r ⊆ nbhd K r' :=
  fun _ ⟨k, hk, hyk⟩ => ⟨k, hk, hyk.trans h⟩

theorem mem_nbhd_of_dist_le {K : Set (Euc d)} {r r' : ℝ} {y z : Euc d} (hy : y ∈ nbhd K r) (hz : dist z y ≤ r') :
    z ∈ nbhd K (r + r') := by
  obtain ⟨k, hk, hyk⟩ := hy
  exact ⟨k, hk, (dist_triangle z y k).trans (by linarith)⟩

theorem nbhd_subset_cthickening {K : Set (Euc d)} {r : ℝ} : nbhd K r ⊆ cthickening r K :=
  fun y ⟨k, hk, hyk⟩ => mem_cthickening_of_dist_le y k r K hk hyk

theorem isBounded_nbhd {K : Set (Euc d)} (hK : Bornology.IsBounded K) (r : ℝ) : Bornology.IsBounded (nbhd K r) :=
  (hK.cthickening (δ := r)).subset nbhd_subset_cthickening

/-- **The retained nuclei**: the points `v ∈ S` whose (full) Voronoi cell meets `V`. -/
def retained (S V : Set (Euc d)) : Set (Euc d) := {v | v ∈ S ∧ (voronoiCell S v ∩ V).Nonempty}

theorem retained_subset (S V : Set (Euc d)) : retained S V ⊆ S := fun _ hv => hv.1

/-! ### Local separation and covering -/

/-- Separation and covering of the nuclei `S` near `K`: distinct nuclei within `3ρ` of `K` are at distance `≥ s`, and every
point within `2ρ` of `K` is within `c` of a nucleus (`c ≤ ρ/4`, `s ≤ ρ`). -/
structure LocalSepCover (S K : Set (Euc d)) (ρ s c : ℝ) : Prop where
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  c_le : c ≤ ρ / 4
  s_pos : 0 < s
  s_le : s ≤ ρ
  sep : ∀ v ∈ S, ∀ w ∈ S, v ∈ nbhd K (3 * ρ) → w ∈ nbhd K (3 * ρ) → v ≠ w → s ≤ ‖v - w‖
  cover : ∀ y ∈ nbhd K (2 * ρ), ∃ v ∈ S, ‖y - v‖ ≤ c

namespace LocalSepCover

variable {S K : Set (Euc d)} {ρ s c : ℝ} (h : LocalSepCover S K ρ s c)
include h

/-- A point of a cell within `2ρ` of `K` is within `c` of its nucleus. -/
theorem norm_sub_le_cover {v y : Euc d} (hy : y ∈ voronoiCell S v) (hyK : y ∈ nbhd K (2 * ρ)) : ‖y - v‖ ≤ c := by
  obtain ⟨u, hu, hyu⟩ := h.cover y hyK
  exact (hy u hu).trans hyu

/-- **A cell meeting `K` lies in the `c`-ball around its nucleus.** -/
theorem norm_sub_le_of_mem {v y z : Euc d} (hy : y ∈ voronoiCell S v) (hyK : y ∈ K) (hz : z ∈ voronoiCell S v) :
    ‖z - v‖ ≤ c := by
  have hρ := h.ρ_pos
  have hc := h.c_le
  have hc0 := h.c_pos
  have hyv := h.norm_sub_le_cover hy (subset_nbhd (by linarith) hyK)
  by_contra hcon
  rw [not_le] at hcon
  set r := min ‖z - v‖ (ρ / 2) with hr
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
  have hz'K : z' ∈ nbhd K (2 * ρ) := by
    refine ⟨y, hyK, ?_⟩
    have h1 : r ≤ ρ / 2 := min_le_right _ _
    calc dist z' y ≤ dist z' v + dist v y := dist_triangle _ _ _
      _ = ‖z' - v‖ + ‖y - v‖ := by rw [dist_eq_norm, dist_comm, dist_eq_norm]
      _ ≤ 2 * ρ := by rw [hnorm]; linarith
  have := h.norm_sub_le_cover hmem hz'K
  linarith

/-- The nucleus of a cell meeting `K` is within `c` of `K`. -/
theorem mem_nbhd {v y : Euc d} (hy : y ∈ voronoiCell S v) (hyK : y ∈ K) : v ∈ nbhd K c :=
  ⟨y, hyK, by rw [dist_comm, dist_eq_norm]; exact h.norm_sub_le_of_mem hy hyK hy⟩

/-- **The diameter of a cell meeting `K`** is at most `2c`. -/
theorem ediam_le {v y : Euc d} (hy : y ∈ voronoiCell S v) (hyK : y ∈ K) :
    ediam (voronoiCell S v) ≤ ENNReal.ofReal (2 * c) := by
  refine Metric.ediam_le fun a ha b hb => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := h.norm_sub_le_of_mem hy hyK ha
  have h2 := h.norm_sub_le_of_mem hy hyK hb
  rw [dist_eq_norm]
  have e : a - b = (a - v) - (b - v) := by abel
  rw [e]
  linarith [norm_sub_le (a - v) (b - v)]

/-- **The inner ball**: a cell meeting `K` contains the `s/2`-ball around its nucleus. -/
theorem closedBall_subset {v y : Euc d} (hv : v ∈ S) (hy : y ∈ voronoiCell S v) (hyK : y ∈ K) :
    closedBall v (s / 2) ⊆ voronoiCell S v := by
  have hρ := h.ρ_pos
  have hc := h.c_le
  have hs := h.s_le
  have hvK := h.mem_nbhd hy hyK
  refine closedBall_subset_voronoiCell fun w hw hwv => ?_
  by_cases hwK : w ∈ nbhd K (3 * ρ)
  · rw [← norm_neg, neg_sub]
    exact h.sep v hv w hw (nbhd_mono (by linarith [h.c_pos]) hvK) hwK (Ne.symm hwv)
  · obtain ⟨k, hk, hvk⟩ := hvK
    have h1 : 3 * ρ < dist w k := by
      by_contra hle
      exact hwK ⟨k, hk, not_lt.1 hle⟩
    have h2 : dist w k ≤ ‖w - v‖ + dist v k := by rw [← dist_eq_norm]; exact dist_triangle _ _ _
    linarith

/-- **The volume of a cell meeting `K`** is at least that of the `s/2`-ball. -/
theorem volume_cell_ge {v y : Euc d} (hv : v ∈ S) (hy : y ∈ voronoiCell S v) (hyK : y ∈ K) :
    ENNReal.ofReal ((s / 2) ^ d) * volume (ball (0 : Euc d) 1) ≤ volume (voronoiCell S v) := by
  have hs := h.s_pos
  have h1 := measure_mono (μ := (volume : Measure (Euc d))) (ball_subset_closedBall.trans (h.closedBall_subset hv hy hyK))
  rwa [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < s / 2), finrank_euclideanSpace_fin] at h1

/-- The nuclei are nonempty as soon as `K` is. -/
theorem nonempty (hK : K.Nonempty) : S.Nonempty := by
  obtain ⟨k, hk⟩ := hK
  obtain ⟨v, hv, -⟩ := h.cover k (subset_nbhd (by linarith [h.ρ_pos]) hk)
  exact ⟨v, hv⟩

end LocalSepCover

/-! ### The retained tilings -/

/-- **Retained cells form finite tiling graphs with the shape condition** (deterministic part of Proposition 8.10): if the
nuclei `S n` are locally finite and separated and covering near `K ⊇ V` at scales `s n`, `c n` with `c n → 0` and
`c n ≤ C₀ (s n)^κ`, then the cells of `S n` meeting `V` form, for every `n`, a finite orthogonal tiling (a Voronoi patch of
`S n` whose vertex set is exactly `retained (S n) V`), the sequence is a tiling sequence for `V` (covering `V` with zero
perimeter at `∞`, bounded, mesh `→ 0`) and satisfies the shape condition. -/
theorem exists_retainedTilings (hd : 0 < d) {K V : Set (Euc d)} (hVK : V ⊆ K) (hVne : V.Nonempty)
    (hKb : Bornology.IsBounded K) {S : ℕ → Set (Euc d)} (hloc : ∀ n, LocFin (S n)) {ρ : ℝ} {s c : ℕ → ℝ}
    (hsc : ∀ n, LocalSepCover (S n) K ρ (s n) (c n)) (hc0 : Tendsto c atTop (𝓝 0)) {C₀ κ : ℝ} (hC₀ : 0 < C₀)
    (hκ : 0 < κ) (hcs : ∀ n, c n ≤ C₀ * s n ^ κ) :
    ∃ G : ℕ → OrthogonalTiling d, (∀ n, IsVoronoiPatch (S n) (G n) ∧ range (G n).pos = retained (S n) V) ∧
      IsTilingSequenceFor G V ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G := by
  classical
  obtain ⟨R₁, hR₁⟩ := hKb.subset_closedBall (0 : Euc d)
  -- each retained cell meets `K` at a point of `V`
  have hmeet : ∀ n, ∀ v ∈ retained (S n) V, ∃ y ∈ voronoiCell (S n) v, y ∈ K := fun n v hv => by
    obtain ⟨y, hy, hyV⟩ := hv.2
    exact ⟨y, hy, hVK hyV⟩
  have hfinV : ∀ n, (retained (S n) V).Finite := fun n => by
    refine (hloc n (R₁ + c n)).subset fun v hv => ⟨hv.1, ?_⟩
    obtain ⟨y, hy, hyK⟩ := hmeet n v hv
    obtain ⟨k, hk, hvk⟩ := (hsc n).mem_nbhd hy hyK
    have hk' := hR₁ hk
    rw [mem_closedBall, dist_zero_right] at hk' ⊢
    have := norm_le_of_mem_closedBall (show v ∈ closedBall k (c n) from hvk)
    have h3 : ‖v‖ ≤ ‖k‖ + dist v k := by
      rw [dist_eq_norm]
      simpa using norm_add_le k (v - k)
    linarith
  have hdiam : ∀ n, ∀ v ∈ retained (S n) V, ediam (voronoiCell (S n) v) ≤ ENNReal.ofReal (2 * c n) := fun n v hv => by
    obtain ⟨y, hy, hyK⟩ := hmeet n v hv
    exact (hsc n).ediam_le hy hyK
  have hb : ∀ n, ∀ v ∈ retained (S n) V, Bornology.IsBounded (voronoiCell (S n) v) := fun n v hv =>
    isBounded_iff_ediam_ne_top.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n v hv))
  have hcov : ∀ n, V ⊆ ⋃ v ∈ retained (S n) V, voronoiCell (S n) v := fun n x hx => by
    have hne : (S n).Nonempty := (hsc n).nonempty (hVne.mono hVK)
    obtain ⟨v, hv, hxv⟩ := exists_mem_voronoiCell (hloc n) hne x
    exact mem_iUnion₂.2 ⟨v, ⟨hv, x, hxv, hx⟩, hxv⟩
  let G : ℕ → OrthogonalTiling d := fun n =>
    patchTiling (hloc n) (retained_subset (S n) V) (hfinV n) (hb n) (hcov n)
  have hGfin : ∀ n, Finite (G n).V := fun n => hfinV n
  have hGpos : ∀ n (i : (G n).V), (G n).pos i ∈ retained (S n) V := fun n i => i.2
  have hsing : ∀ n, singularSet (G n) = ∅ := fun n => by
    have := hGfin n
    exact singularSet_eq_empty_of_finite (G n)
  have hdiamG : ∀ n (i : (G n).V), ediam ((G n).cell i).carrier ≤ ENNReal.ofReal (2 * c n) := fun n i =>
    hdiam n _ (hGpos n i)
  refine ⟨G, fun n => ⟨isVoronoiPatch_patchTiling _ _ _ _ _, Subtype.range_coe⟩, ?_, hGfin, ?_⟩
  · -- the tiling sequence
    refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
    · have := hGfin n
      intro v
      exact Set.toFinite ((G n).neighbors v)
    · rw [hsing, sdiff_empty]
      rfl
    · refine ⟨fun x hx => ?_, zeroPerimeterAtInfinity_of_singularSet_eq_empty _ (hsing n)⟩
      rw [hsing, sdiff_empty] at hx
      exact (G n).cells_cover_domain hx
    · have := hGfin n
      exact Bornology.isBounded_iUnion.2 fun i => hb n _ (hGpos n i)
    · have hlim : Tendsto (fun n => ENNReal.ofReal (2 * c n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => 2 * c n) atTop (𝓝 0) := by simpa using hc0.const_mul 2
        simpa using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
      refine iSup_le fun i => ?_
      have hbd : ediam ((G n).cell i).carrier ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiamG n i)
      show ENNReal.ofReal (diam ((G n).cell i).carrier) ≤ _
      rw [diam, ENNReal.ofReal_toReal hbd]
      exact hdiamG n i
  · -- the shape condition
    have hneigh : ∀ n (v : (G n).V), ∀ w ∈ (G n).neighbors v,
        (((G n).cell v).carrier ∩ ((G n).cell w).carrier).Nonempty := fun n v w hw => hw.2.1
    have hV0 : volume (ball (0 : Euc d) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
    have hVt : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
    set Vr : ℝ := (volume (ball (0 : Euc d) 1)).toReal with hVr
    have hVr0 : 0 < Vr := ENNReal.toReal_pos hV0 hVt
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    set α : ℝ := κ / d with hα
    have hα0 : 0 < α := by positivity
    set C : ℝ := 8 * C₀ * 2 ^ κ / Vr ^ α with hC
    refine ⟨C, α, by positivity, hα0, fun n v => ?_⟩
    obtain ⟨y, hy, hyK⟩ := hmeet n _ (hGpos n v)
    have hsn := (hsc n).s_pos
    have hcn := (hsc n).c_pos
    -- the diameter of the star cell
    have hstar : ediam (starCell (G n) v) ≤ ENNReal.ofReal (8 * c n) := by
      refine ediam_le fun x hx z hz => ?_
      have h1 := edist_le_of_mem_starCell (G n) (hneigh n) (hdiamG n) v hx
      have h2 := edist_le_of_mem_starCell (G n) (hneigh n) (hdiamG n) v hz
      calc edist x z ≤ edist x ((G n).pos v) + edist z ((G n).pos v) := edist_triangle_right _ _ _
        _ ≤ 2 * ENNReal.ofReal (2 * c n) + 2 * ENNReal.ofReal (2 * c n) := add_le_add h1 h2
        _ = ENNReal.ofReal (8 * c n) := by
          rw [← add_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
    -- the volume of the star cell
    have hvol : ENNReal.ofReal ((s n / 2) ^ d * Vr) ≤ volume (starCell (G n) v) := by
      have h1 := (hsc n).volume_cell_ge (hGpos n v).1 hy hyK
      have e : ENNReal.ofReal ((s n / 2) ^ d) * volume (ball (0 : Euc d) 1) = ENNReal.ofReal ((s n / 2) ^ d * Vr) := by
        rw [ENNReal.ofReal_mul (by positivity), hVr, ENNReal.ofReal_toReal hVt]
      rw [← e]
      refine h1.trans (measure_mono ?_)
      exact (subset_union_left : ((G n).cell v).carrier ⊆ _)
    refine hstar.trans ?_
    have hpow := ENNReal.rpow_le_rpow hvol hα0.le
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow
    refine le_trans ?_ (mul_le_mul' le_rfl hpow)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `8 c ≤ 8 C₀ s^κ = C ((s/2)^d Vr)^α`
    have hsκ : ((s n / 2) ^ d * Vr) ^ α = s n ^ κ / 2 ^ κ * Vr ^ α := by
      rw [Real.mul_rpow (by positivity) hVr0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hα,
        mul_div_cancel₀ _ hd0.ne', Real.div_rpow hsn.le (by norm_num)]
    rw [hsκ, hC]
    have h2κ : 0 < (2 : ℝ) ^ κ := by positivity
    have hVα : 0 < Vr ^ α := by positivity
    calc 8 * c n ≤ 8 * (C₀ * s n ^ κ) := by linarith [hcs n]
      _ = 8 * C₀ * 2 ^ κ / Vr ^ α * (s n ^ κ / 2 ^ κ * Vr ^ α) := by field_simp

end ParameterizedWalkGMC
