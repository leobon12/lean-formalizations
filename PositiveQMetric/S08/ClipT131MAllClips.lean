import PositiveQMetric.S08.ClipT131MS10

/-!
# All clips from the near-face input, white-noise model (PR-SV-08, round 5)

Round 5 proves T13-1M's clipped-core moments in the white-noise model for every clip except the near-face clips
(`s08_t131mBufCore_eventually_moments`). This file isolates §8's remaining geometric case as one named input
and assembles the full clip range from it.

* `s08NearFaceClip z R`: the near-face clips (O) `4R - 11/4 < |z|_∞ ≤ 4R + 1` or (I)
  `R/4 - 1 ≤ |z|_∞ < R/4 + 11/4 ∧ |z|_∞ + R/4 > 247/4`;
* `S08NearFaceCoreInput P ξ ρ Fd B ε`: the same moment bound restricted to the near-face clips (its proof
  needs shifted-apex orthant forms of Proposition 8.2);
* `s08_sum_moments`: uniform moments of a sum of two families;
* **`s08_t131mBufCore_allClips_moments`** and **`…_allClips_moments_s10`**: with the near-face input, the
  bound holds for **every** clip with `8R ≥ 63`, eventually in `j`, for every cutoff `N`. The first version
  takes a record-ratio bound, the second §10's named inputs.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- The near-face clips: a face of the clip passes within `11/4` of the origin. -/
def s08NearFaceClip (z : Space d) (R : ℝ) : Prop :=
  (4 * R - 11 / 4 < cubicalRadius z ∧ cubicalRadius z ≤ 4 * R + 1) ∨
    (R / 4 - 1 ≤ cubicalRadius z ∧ cubicalRadius z < R / 4 + 11 / 4 ∧
      247 / 4 < cubicalRadius z + R / 4)

/-- **§8's remaining input for round 5's target (white-noise model):** uniform moments of the buffered
clipped cores over the near-face clips, in units `B`. -/
def S08NearFaceCoreInput {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ) (ρ : Mollifier d)
    (Fd : Ω → Distribution d) (B : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ Y : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Y N)) ∧
    (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Y N ω ^ q ∂P ≤ Mq) ∧
    ∀ (z : Space d) (R : ℝ), 63 ≤ 8 * R → s08NearFaceClip z R →
      ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : Ω),
        t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z R)
            (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤ ENNReal.ofReal (B N) * Y N ω

/-- Uniform moments of a sum of two families with uniform moments. -/
theorem s08_sum_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y₁ Y₂ : ℕ → Ω → ℝ≥0∞} (h₁m : ∀ N, Measurable (Y₁ N)) (h₂m : ∀ N, Measurable (Y₂ N))
    (h₁ : ∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Y₁ N ω ^ q ∂P ≤ Mq)
    (h₂ : ∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Y₂ N ω ^ q ∂P ≤ Mq) :
    ∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, (Y₁ N ω + Y₂ N ω) ^ q ∂P ≤ Mq := by
  intro q hq
  set q' := max q 1 with hq'
  have hq'1 : 1 ≤ q' := le_max_right _ _
  have hq'0 : 0 < q' := lt_of_lt_of_le one_pos hq'1
  obtain ⟨M₁, hM₁, hb₁⟩ := h₁ q' hq'0
  obtain ⟨M₂, hM₂, hb₂⟩ := h₂ q' hq'0
  refine ⟨1 + 2 ^ (q' - 1) * (M₁ + M₂), ?_, fun N => ?_⟩
  · refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ?_
      (ENNReal.add_lt_top.mpr ⟨hM₁, hM₂⟩)⟩
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)
  · calc ∫⁻ ω, (Y₁ N ω + Y₂ N ω) ^ q ∂P
        ≤ ∫⁻ ω, (1 + 2 ^ (q' - 1) * (Y₁ N ω ^ q' + Y₂ N ω ^ q')) ∂P :=
          lintegral_mono fun ω => (s08_rpow_le_one_add_rpow hq.le (le_max_left _ _)).trans
            (add_le_add le_rfl (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq'1))
      _ = 1 + 2 ^ (q' - 1) * (∫⁻ ω, Y₁ N ω ^ q' ∂P + ∫⁻ ω, Y₂ N ω ^ q' ∂P) := by
          have hm : Measurable fun ω => Y₁ N ω ^ q' + Y₂ N ω ^ q' :=
            ((h₁m N).pow_const q').add ((h₂m N).pow_const q')
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hm, lintegral_add_left ((h₁m N).pow_const _)]
      _ ≤ 1 + 2 ^ (q' - 1) * (M₁ + M₂) := by
          gcongr
          · exact hb₁ N
          · exact hb₂ N

/-- Assembly: off-face bound plus near-face input gives every clip. -/
theorem s08_allClips_of_parts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℝ} {ρ : Mollifier d} {Fd : Ω → Distribution d} {B : ℕ → ℝ}
    {ε : ℝ}
    (hoff : ∃ Yh : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂P ≤ Mq) ∧
      ∀ (z : Space d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ¬ (4 * Rc - 11 / 4 < cubicalRadius z ∧ cubicalRadius z ≤ 4 * Rc + 1) →
        ¬ (Rc / 4 - 1 ≤ cubicalRadius z ∧ cubicalRadius z < Rc / 4 + 11 / 4 ∧
            247 / 4 < cubicalRadius z + Rc / 4) →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (B N) * Yh N ω)
    (hface : S08NearFaceCoreInput P ξ ρ Fd B ε) :
    ∃ Yh : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂P ≤ Mq) ∧
      ∀ (z : Space d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (B N) * Yh N ω := by
  obtain ⟨Y₁, h₁m, h₁, hY₁⟩ := hoff
  obtain ⟨Y₂, h₂m, h₂, hY₂⟩ := hface
  refine ⟨fun N ω => Y₁ N ω + Y₂ N ω, fun N => (h₁m N).add (h₂m N),
    s08_sum_moments h₁m h₂m h₁ h₂, fun z Rc h8 => ?_⟩
  by_cases hn : s08NearFaceClip z Rc
  · filter_upwards [hY₂ z Rc h8 hn] with j hj N ω
    exact (hj N ω).trans (mul_le_mul' le_rfl le_add_self)
  · rcases not_or.mp hn with ⟨hO, hI⟩
    filter_upwards [hY₁ z Rc h8 hO hI] with j hj N ω
    exact (hj N ω).trans (mul_le_mul' le_rfl le_self_add)

/-- **Every clip, white-noise model, from a record-ratio bound and the near-face input.** -/
theorem s08_t131mBufCore_allClips_moments [NeZero d] (hd : 3 ≤ d) {Ω : Type}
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
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N ≤ KR)
    (hface : S08NearFaceCoreInput P ξ ρ Fd (combinedEnvelope (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)) ε) :
    ∃ Yh : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂P ≤ Mq) ∧
      ∀ (z : Space d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Yh N ω :=
  s08_allClips_of_parts
    (s08_t131mBufCore_eventually_moments hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀
      hp₁ hθ1 hθ hpSmall hsmall hε hRR) hface

/-- **Every clip, white-noise model, from §10's named inputs and the near-face input.** -/
theorem s08_t131mBufCore_allClips_moments_s10 [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8)
    (hQ : 0 < annularQ K ξ) (hpQ : 8 * p * ξ < annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1 - ξ * annularQ K ξ)
      (ENNReal.ofReal p₀))
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ (annularQ K ξ))
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p (annularQ K ξ))
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ)
      (obox (0 : Space d) (3 / 2)) 0 (HigherDimLFPP.e₁ d))
    (hvanish : S10B2VanishingInput P ρ Fd ξ p (annularQ K ξ) η₇ R p₀)
    {ε : ℝ} (hε : 0 < ε)
    (hface : S08NearFaceCoreInput P ξ ρ Fd (combinedEnvelope (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)) ε) :
    ∃ Yh : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂P ≤ Mq) ∧
      ∀ (z : Space d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Yh N ω :=
  s08_allClips_of_parts
    (s08_t131mBufCore_eventually_moments_s10 hd P hW K hF ρ hH hK hRK hRρ hρ hErase hξ hp hp8 hQ
      hpQ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall hRate hRaw hMoment hSharp hvanish hε) hface

end PositiveQMetric

#print axioms PositiveQMetric.s08_sum_moments
#print axioms PositiveQMetric.s08_allClips_of_parts
#print axioms PositiveQMetric.s08_t131mBufCore_allClips_moments
#print axioms PositiveQMetric.s08_t131mBufCore_allClips_moments_s10
