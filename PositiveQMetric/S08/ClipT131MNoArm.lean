import PositiveQMetric.S08.ClipT131MOffFace

/-!
# Armless clips and the eventual form, white-noise model (PR-SV-08, round 5)

* `s08_t131mBufCore_eq_zero_of_disjoint`: a buffered clipped core is `0` when the buffered region misses
  the buffered hole (no arm, supremum over an empty family); any metric;
* `s08_bufRegion_disjoint_hole_far`, `s08_bufRegion_disjoint_hole_inner`: this happens when the clip's
  outer cube stays away from the hole (`4R + 1 + 2δ < |z|_∞`) or its inner cube swallows the buffered
  hole (`|z|_∞ + 1 + 2δ < R/4`);
* `s08_t131mBufCore_eventually_zero`: so for `4R + 1 < |z|_∞` or `|z|_∞ + 1 < R/4` the core is
  eventually `0` in the buffer level `j`, for every metric;
* **`s08_t131mBufCore_eventually_moments`**: in the shape of round 5's target (eventually in `j`), for
  every clip with `8R ≥ 63` except the **near-face clips**

  - `4R - 11/4 < |z|_∞ ≤ 4R + 1` (outer face within `11/4` of the origin, cube still reaching the hole), or
  - `R/4 - 1 ≤ |z|_∞ < R/4 + 11/4` and `|z|_∞ + R/4 > 247/4` (inner face within `11/4` of the origin,
    inner cube reaching past the last template band),

  one measurable `Ŷ_N` with all moments bounded uniformly in `N` dominates `t131mBufCore(D_N) / B_N`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- The cubical radius moves by at most the Euclidean distance. -/
theorem s08_cubicalRadius_sub_le (x y z : Space d) :
    cubicalRadius (y - z) ≤ cubicalRadius (x - z) + dist x y := by
  have h0 : 0 ≤ cubicalRadius (x - z) + dist x y := add_nonneg (norm_nonneg _) dist_nonneg
  show ‖fun i : Fin d => (y - z) i‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
  rw [Real.norm_eq_abs, PiLp.sub_apply]
  have h1 := s08_abs_sub_le_dist x y i
  have h2 := s08_abs_le_cubicalRadius (x - z) i
  rw [PiLp.sub_apply] at h2
  have h3 := abs_sub_le (y i) (x i) (z i)
  rw [abs_sub_comm (y i) (x i)] at h3
  linarith

/-- The triangle inequality for the cubical radius. -/
theorem s08_cubicalRadius_sub_le_add (x z : Space d) :
    cubicalRadius (x - z) ≤ cubicalRadius x + cubicalRadius z := by
  unfold cubicalRadius
  have he : (fun i : Fin d => (x - z) i) = (fun i : Fin d => x i) - fun i : Fin d => z i := by
    funext i
    simp [PiLp.sub_apply]
  rw [he]
  exact norm_sub_le _ _

/-- A point of a closed thickening has points of the set within `δ + e`. -/
theorem s08_exists_near_of_mem_cthickening {δ e : ℝ} (hδ : 0 ≤ δ) (he : 0 < e)
    {S : Set (Space d)} {x : Space d} (hx : x ∈ cthickening δ S) : ∃ y ∈ S, dist x y < δ + e := by
  rw [mem_cthickening_iff] at hx
  have hlt : infEDist x S < ENNReal.ofReal (δ + e) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.mp hlt
  rw [edist_dist] at hxy
  exact ⟨y, hy, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hxy⟩

/-- Points of the buffered unit cube have cubical radius at most `1 + δ`. -/
theorem s08_cubicalRadius_le_of_mem_cthickening_cbox {δ : ℝ} (hδ : 0 ≤ δ) {x : Space d}
    (hx : x ∈ cthickening δ (cbox (0 : Space d) 1)) : cubicalRadius x ≤ 1 + δ := by
  have h := cthickening_cbox_subset hδ hx
  show ‖fun i : Fin d => x i‖ ≤ 1 + δ
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have := h i
  simpa using this

/-- **No arm, no core.** -/
theorem s08_t131mBufCore_eq_zero_of_disjoint (E : ExtMetric (Space d))
    {K hole outer : Set (Space d)} (ε : ℝ) (j : ℕ)
    (h : Disjoint (cthickening (t131mBuf j) K) (cthickening (t131mBuf j) hole)) :
    t131mBufCore E K hole outer ε j = 0 := by
  unfold t131mBufCore localCoreExcess
  refine le_antisymm (iSup₂_le fun x hx => ?_) bot_le
  exact (Set.disjoint_left.mp h (hx.1.1 code0) hx.1.2.1).elim

/-- The buffered clip misses the buffered hole when its outer cube stays away from it. -/
theorem s08_bufRegion_disjoint_hole_far {z : Space d} {R δ : ℝ} (hδ : 0 ≤ δ)
    (h : 4 * R + 1 + 2 * δ < cubicalRadius z) :
    Disjoint (cthickening δ (t21r4UnitRegion z R)) (cthickening δ (cbox (0 : Space d) 1)) := by
  rw [Set.disjoint_left]
  intro x hxK hxH
  have hx1 := s08_cubicalRadius_le_of_mem_cthickening_cbox hδ hxH
  set e := (cubicalRadius z - (4 * R + 1 + 2 * δ)) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  obtain ⟨y, hy, hxy⟩ := s08_exists_near_of_mem_cthickening hδ he0 hxK
  have hyz : cubicalRadius (y - z) ≤ 4 * R := hy.2.2
  have h1 := s08_cubicalRadius_sub_ge x z
  have h2 := s08_cubicalRadius_sub_le y x z
  rw [dist_comm] at h2
  linarith

/-- The buffered clip misses the buffered hole when its inner cube swallows it. -/
theorem s08_bufRegion_disjoint_hole_inner {z : Space d} {R δ : ℝ} (hδ : 0 ≤ δ)
    (h : cubicalRadius z + 1 + 2 * δ < R / 4) :
    Disjoint (cthickening δ (t21r4UnitRegion z R)) (cthickening δ (cbox (0 : Space d) 1)) := by
  rw [Set.disjoint_left]
  intro x hxK hxH
  have hx1 := s08_cubicalRadius_le_of_mem_cthickening_cbox hδ hxH
  set e := (R / 4 - (cubicalRadius z + 1 + 2 * δ)) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  obtain ⟨y, hy, hxy⟩ := s08_exists_near_of_mem_cthickening hδ he0 hxK
  have hyz : R / 4 ≤ cubicalRadius (y - z) := hy.2.1
  have h1 := s08_cubicalRadius_sub_le x y z
  have h2 := s08_cubicalRadius_sub_le_add x z
  linarith

/-- The buffer `1/(j+1)` is eventually below any positive gap. -/
theorem s08_eventually_buf_lt {g : ℝ} (hg : 0 < g) : ∀ᶠ j in atTop, t131mBuf j < g := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hg
  exact eventually_atTop.mpr ⟨n, fun j hj => (t131mBuf_anti hj).trans_lt hn⟩

/-- **Armless clips: the buffered core is eventually `0`**, for every metric. -/
theorem s08_t131mBufCore_eventually_zero {z : Space d} {R : ℝ}
    (h : 4 * R + 1 < cubicalRadius z ∨ cubicalRadius z + 1 < R / 4) (ε : ℝ) :
    ∀ᶠ j in atTop, ∀ E : ExtMetric (Space d),
      t131mBufCore E (t21r4UnitRegion z R) (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j = 0 := by
  rcases h with h | h
  · filter_upwards [s08_eventually_buf_lt (g := (cubicalRadius z - (4 * R + 1)) / 2)
      (by linarith)] with j hj E
    exact s08_t131mBufCore_eq_zero_of_disjoint E ε j
      (s08_bufRegion_disjoint_hole_far (t131mBuf_pos j).le (by linarith))
  · filter_upwards [s08_eventually_buf_lt (g := (R / 4 - (cubicalRadius z + 1)) / 2)
      (by linarith)] with j hj E
    exact s08_t131mBufCore_eq_zero_of_disjoint E ε j
      (s08_bufRegion_disjoint_hole_inner (t131mBuf_pos j).le (by linarith))

/-- **Round 5's target in the white-noise model, off the near-face clips** (eventually in `j`, uniformly
in the clip and the cutoff, given a bounded record ratio). -/
theorem s08_t131mBufCore_eventually_moments [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ε : ℝ} (hε : 0 < ε) {KR : ℝ}
    (hRR : ∀ N, recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N ≤ KR) :
    ∃ Yh : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂P ≤ Mq) ∧
      ∀ (z : Space d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ¬ (4 * Rc - 11 / 4 < cubicalRadius z ∧ cubicalRadius z ≤ 4 * Rc + 1) →
        ¬ (Rc / 4 - 1 ≤ cubicalRadius z ∧ cubicalRadius z < Rc / 4 + 11 / 4 ∧
            247 / 4 < cubicalRadius z + Rc / 4) →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Yh N ω := by
  obtain ⟨Yh, hYm, hmom, hY⟩ :=
    s08_t131mBufCore_offFace_moments hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀
      hp₁ hθ1 hθ hpSmall hsmall hε hRR
  refine ⟨Yh, hYm, hmom, fun z Rc h8 hnout hnin => ?_⟩
  set r := cubicalRadius z with hrdef
  -- armless clips
  by_cases hfar : 4 * Rc + 1 < r
  · filter_upwards [s08_t131mBufCore_eventually_zero (Or.inl hfar) ε] with j hj N ω
    rw [hj]
    exact zero_le
  by_cases hinner : r + 1 < Rc / 4
  · filter_upwards [s08_t131mBufCore_eventually_zero (Or.inr hinner) ε] with j hj N ω
    rw [hj]
    exact zero_le
  -- off the near-face sets
  have hout : r + 11 / 4 ≤ 4 * Rc := by
    by_contra hc
    exact hnout ⟨by linarith, by linarith⟩
  have hin : r < Rc / 4 + 11 / 4 → r + Rc / 4 ≤ 247 / 4 := fun h1 => by
    by_contra hc
    exact hnin ⟨by linarith, h1, by linarith⟩
  exact Eventually.of_forall fun j N ω => hY z Rc h8 hout hin j N ω

end PositiveQMetric

#print axioms PositiveQMetric.s08_t131mBufCore_eq_zero_of_disjoint
#print axioms PositiveQMetric.s08_bufRegion_disjoint_hole_far
#print axioms PositiveQMetric.s08_bufRegion_disjoint_hole_inner
#print axioms PositiveQMetric.s08_t131mBufCore_eventually_zero
#print axioms PositiveQMetric.s08_t131mBufCore_eventually_moments
