import PositiveQMetric.S08.ClipT131MNoArm
import PositiveQMetric.S10.B2_Theorem103

/-!
# Round 5's white-noise form with §10's Theorem 10.3 (PR-SV-08, round 5)

The record-ratio hypothesis `R_N ≤ K_R` of `s08_t131mBufCore_eventually_moments` is §10's Theorem 10.3.
§10's sources are §8's: `s10b2A = s08SrcA` and `s10b2C = s08SrcC` (both use `srcX = sourceStationary`),
so `s10b2_theorem_10_3_source` discharges it under its named inputs.

* **`s08_t131mBufCore_eventually_moments_s10`**: the eventual clipped-core moments off the near-face clips,
  white-noise model, with §10's named inputs (`S04WeightedErasureInput`, the §4/§6 rate, raw-core and
  moment inputs, and SV-10.6's `S10B2VanishingInput`) in place of a record-ratio bound; the paper's
  `Q` is `annularQ K ξ` and its standing hypothesis `0 < Q` is explicit.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- **Round 5's white-noise form under §10's inputs** (eventually in the buffer level, uniformly in the
clip off the near-face sets and in the cutoff). -/
theorem s08_t131mBufCore_eventually_moments_s10 [NeZero d] (hd : 3 ≤ d) {Ω : Type}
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
    {ε : ℝ} (hε : 0 < ε) :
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
  obtain ⟨⟨KR, -, hKR⟩, -, -⟩ :=
    s10b2_theorem_10_3_source hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hQ hη₇ hp hp8 hpQ hR hp₀ hp₁
      hθ1 hpSmall hθ hRate hRaw hMoment hSharp hvanish (q := 1 / 2) (by norm_num) (by norm_num)
  have hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ := by nlinarith
  exact s08_t131mBufCore_eventually_moments hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇
    hp₀ hp₁ hθ1 hθ hpSmall hsmall hε (KR := KR) hKR

end PositiveQMetric

#print axioms PositiveQMetric.s08_t131mBufCore_eventually_moments_s10
