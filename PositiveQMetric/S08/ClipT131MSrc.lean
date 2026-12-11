import PositiveQMetric.S08.ClipT131MPinnedUnits
import PositiveQMetric.S08.ClipCrossUpper

/-!
# Round 5's clipped cores in pinned units, source model, one unit input left (PR-SV-08, round 5)

`s08_clip_srcModel_pinnedUnits` with its crossing hypothesis discharged by `s08_cross_upper`.

* **`s08_clip_srcModel_pinnedUnits'`**: on T08-VX's source model, from `0 < Q p`, `UniformEstimates p` and
  (7.4) in pinned units (`s08SrcA_n ≤ K_A a_n`, the `p`-th moment of the fine point distance), the buffered
  clipped cores of every clip with `8R ≥ 63` off the near-face clips satisfy, eventually in `j`,
  `t131mBufCore(D_N) ≤ a_{2^{-N}} Ŷ_N` with one measurable `Ŷ` whose moments are bounded uniformly in `N`.
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces HigherDimLQGMetric S15

variable {p : Parameters}

/-- **Round 5's clipped cores in pinned units on the source model**, with only (7.4) in pinned units as
a unit input. -/
theorem s08_clip_srcModel_pinnedUnits' (hQ : 0 < Q p) (est : UniformEstimates p)
    {pm : ℝ} (hpm : 0 < pm) (hpm8 : pm < 1 / 8) (hpmQ : 2 * pm * p.ξ.1 < Q p)
    (hA : ∃ KA : ℝ, ∀ n : ℕ,
      s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit) n ≤ KA * i07cNormalizer p n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Yh : ℕ → SrcΩ → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂srcP ≤ Mq) ∧
      ∀ (z : Space p.d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ¬ (4 * Rc - 11 / 4 < cubicalRadius z ∧ cubicalRadius z ≤ 4 * Rc + 1) →
        ¬ (Rc / 4 - 1 ≤ cubicalRadius z ∧ cubicalRadius z < Rc / 4 + 11 / 4 ∧
            247 / 4 < cubicalRadius z + Rc / 4) →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : SrcΩ),
          t131mBufCore (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (t21r4UnitRegion z Rc) (cbox (0 : Space p.d) 1) (obox (0 : Space p.d) 64) ε j ≤
            ENNReal.ofReal (i07cNormalizer p N) * Yh N ω :=
  s08_clip_srcModel_pinnedUnits hQ est hpm hpm8 hpmQ hA
    (fun _ hp0 hp1 => s08_cross_upper est hp0 hp1) hε

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s08_clip_srcModel_pinnedUnits'
