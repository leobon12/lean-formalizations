import PositiveQMetric.S08.ClipRegion

/-!
# T13-1M's buffered clipped core for centred clips, white-noise model (PR-SV-08, round 5)

Round 5's target `T131MPrelimitCoreMoments p` is BLOCKED (report). This file settles its §8 content
for the clips whose capped annulus contains a centred band template, in the white-noise model of
§§2–8 (prelimit metric `s08PrelimitMetric`, integer cutoffs), with the record-ratio dependence
explicit:

* `s08BandK_subset_unitRegion`: the closed enlarged band `s08BandK r₀ r₁ η` lies in T21-R4's clipped
  unit annulus `t21r4UnitRegion z R` when `1 ≤ r₀ - η`, `r₁ + η ≤ 64`, `|z|_∞ + R/4 ≤ r₀ - η` and
  `r₁ + η + |z|_∞ ≤ 4R`;
* `cthickening_cbox_subset`, `obox_subset_compl_cthickening`: the `δ`-buffered hole lies in
  `cbox 0 (1+δ)`, and `obox 0 r₁` avoids the `δ`-buffered outer complement when `r₁ + δ < 64`;
* **`s08_t131mBufCore_centred_actual`**: for every such clip and every buffer `δ = 1/(j+1)` with
  `1 + δ ≤ r₀` and `r₁ + δ < 64`, T13-1M's buffered core `t131mBufCore` of `D_N(ω)` is at most
  `B_N Y_{N,L}(ω)` whenever `2 C R_N 2^{-cL} ≤ ε`, with one `L₀ C c Y` for all these clips and buffers.

What is NOT covered (and why the target stays blocked): clips whose capped annulus cuts every centred
band (they need chained orthant or face templates), the pinned field law `normLGFLaw` and real cutoffs
`s` (law bridge), and the normalization by `a p s` together with the record-ratio bound (§10's
Theorem 10.3 / 11.1, conditional on `S10B2VanishingInputs`).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

theorem s08_abs_le_cubicalRadius (z : Space d) (i : Fin d) : |z i| ≤ cubicalRadius z := by
  have h := norm_le_pi_norm (fun j : Fin d => z j) i
  rw [Real.norm_eq_abs] at h
  exact h

/-- A centred band inside the clipped unit annulus. -/
theorem s08BandK_subset_unitRegion {r₀ r₁ η : ℝ} (h1 : 1 ≤ r₀ - η) (h64 : r₁ + η ≤ 64)
    {z : Space d} {R : ℝ} (hin : cubicalRadius z + R / 4 ≤ r₀ - η)
    (hout : r₁ + η + cubicalRadius z ≤ 4 * R) :
    s08BandK r₀ r₁ η ⊆ t21r4UnitRegion z R := by
  rintro x ⟨hx1, hx2⟩
  have hxi : ∀ i, |x i| ≤ r₁ + η := fun i => by simpa using hx1 i
  simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, not_forall, not_lt] at hx2
  obtain ⟨i, hi⟩ := hx2
  simp only [PiLp.zero_apply, sub_zero] at hi
  have hz0 : 0 ≤ cubicalRadius z := (abs_nonneg (z i)).trans (s08_abs_le_cubicalRadius z i)
  refine ⟨⟨fun l => by simpa using (hxi l).trans h64, fun h => ?_⟩, ?_, ?_⟩
  · have := h i
    simp only [PiLp.zero_apply, sub_zero] at this
    linarith
  · -- lower bound of the capped constraint
    have hzi := s08_abs_le_cubicalRadius z i
    have hxz : r₀ - η - cubicalRadius z ≤ |(x - z) i| := by
      rw [PiLp.sub_apply]
      have := abs_sub_abs_le_abs_sub (x i) (z i)
      linarith
    have := s08_abs_le_cubicalRadius (x - z) i
    linarith
  · -- upper bound
    unfold cubicalRadius
    refine (pi_norm_le_iff_of_nonneg (by linarith [hxi i, hi, hz0])).mpr fun l => ?_
    rw [Real.norm_eq_abs]
    have := abs_sub (x l) (z l)
    have hzl := s08_abs_le_cubicalRadius z l
    change |(x - z) l| ≤ 4 * R
    rw [PiLp.sub_apply]
    linarith [hxi l]

/-- Coordinates of a point within Euclidean distance `r` of `y` are within `r` of `y`'s. -/
theorem s08_abs_sub_le_dist (x y : Space d) (i : Fin d) : |x i - y i| ≤ dist x y := by
  have h := PiLp.norm_apply_le (x - y) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h
  rw [dist_eq_norm]
  exact h

/-- The `δ`-buffered unit cube lies in the cube of radius `1 + δ`. -/
theorem cthickening_cbox_subset {δ : ℝ} (hδ : 0 ≤ δ) :
    cthickening δ (cbox (0 : Space d) 1) ⊆ cbox (0 : Space d) (1 + δ) := by
  intro x hx i
  rw [mem_cthickening_iff] at hx
  simp only [PiLp.zero_apply, sub_zero]
  refine le_of_forall_pos_lt_add fun e he => ?_
  have hlt : infEDist x (cbox (0 : Space d) 1) < ENNReal.ofReal (δ + e) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.mp hlt
  rw [edist_dist] at hxy
  have hd : dist x y < δ + e := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hxy
  have h1 := s08_abs_sub_le_dist x y i
  have h2 := hy i
  simp only [PiLp.zero_apply, sub_zero] at h2
  have := abs_sub_abs_le_abs_sub (x i) (y i)
  linarith

/-- `obox 0 r₁` avoids the `δ`-buffered complement of `obox 0 64` when `r₁ + δ < 64`. -/
theorem obox_subset_compl_cthickening {δ r₁ : ℝ} (hδ : 0 ≤ δ) (hr : r₁ + δ < 64) :
    obox (0 : Space d) r₁ ⊆ (cthickening δ (obox (0 : Space d) 64)ᶜ)ᶜ := by
  intro x hx hcx
  rw [mem_cthickening_iff] at hcx
  have hlt : infEDist x (obox (0 : Space d) 64)ᶜ < ENNReal.ofReal (64 - r₁) := by
    exact lt_of_le_of_lt hcx ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.mp hlt
  rw [edist_dist] at hxy
  have hd : dist x y < 64 - r₁ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hxy
  simp only [mem_compl_iff, HigherDimLFPP.DGZ.obox, mem_ofPred_eq, not_forall, not_lt] at hy
  obtain ⟨i, hi⟩ := hy
  have h1 := s08_abs_sub_le_dist x y i
  have h2 := hx i
  simp only [PiLp.zero_apply, sub_zero] at hi h2
  have := abs_sub_abs_le_abs_sub (y i) (x i)
  rw [abs_sub_comm] at h1
  linarith

/-- **T13-1M's buffered clipped core for centred clips, white-noise model.** For the actual fields and
a centred band template `(r₀, r₁, η)` inside the unit annulus, there are `L₀ C c` and a measurable `Y`
with all moments `≤ e^{C_q L}` such that, for every clip `(z, R)` whose capped annulus contains the
template's enlarged band and every buffer level `j` with `1 + 1/(j+1) ≤ r₀` and `r₁ + 1/(j+1) < 64`,
T13-1M's buffered core of `D_N(ω)` is at most `B_N Y_{N,L}(ω)` whenever `2 C R_N 2^{-cL} ≤ ε`. -/
theorem s08_t131mBufCore_centred_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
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
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    (h1 : 1 ≤ r₀ - η) (h64 : r₁ + η ≤ 64) {ε : ℝ} :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (z : Space d) (Rc : ℝ), cubicalRadius z + Rc / 4 ≤ r₀ - η →
        r₁ + η + cubicalRadius z ≤ 4 * Rc → ∀ j : ℕ, 1 + t131mBuf j ≤ r₀ →
        r₁ + t131mBuf j < 64 → ∀ (N L : ℕ) (ω : Ω), L₀ ≤ L →
        2 * (C * recordRatio (s08SrcA P ξ p ρ Fd)
          (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
            Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
            (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hreg⟩ :=
    s08_regionCoreExcess_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1
      hθ hpSmall hsmall hr₀ hr hη hηr (ε := ε)
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom,
    fun z Rc hin hout j hj1 hj64 N L ω hL hcoef => ?_⟩
  have hδ := (t131mBuf_pos j).le
  unfold t131mBufCore
  refine hreg _ _ _ ?_ ?_ ?_ N L ω hL hcoef
  · exact (s08BandK_subset_unitRegion h1 h64 hin hout).trans (self_subset_cthickening _)
  · exact (cthickening_cbox_subset hδ).trans fun x hx i => (hx i).trans hj1
  · exact obox_subset_compl_cthickening hδ hj64

end PositiveQMetric

#print axioms PositiveQMetric.s08BandK_subset_unitRegion
#print axioms PositiveQMetric.cthickening_cbox_subset
#print axioms PositiveQMetric.obox_subset_compl_cthickening
#print axioms PositiveQMetric.s08_t131mBufCore_centred_actual
