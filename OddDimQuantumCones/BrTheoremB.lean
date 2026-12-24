import GMCTilings.Frozen.ConeRadialLawIsProbability
import LBMHigherDim.Cone.TheoremD
import LBMHigherDim.Cone.RadialTwo
import LBMHigherDim.Frozen.Subcritical

/-!
# Proof of Theorem B

The limit in total variation of the radial process recentred at its first passage to `-b`, `b → ∞`. The limit law is
`GMCTilings.coneRadialLaw`; the convergence is `LBMHigherDim.isFirstPassageLimit_coneRadialLaw`, whose proof goes through Palm
measures and not through the comparison estimate (2.13). Neither the oddness of `d` nor the range of `γ` is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace OddDimQuantumCones.Br

open HigherDimLQGMetric

/-- The limit law is `coneRadialLaw`. -/
theorem theoremB_limit_part (d : ℕ) (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ ∧ GMCTilings.IsFirstPassageLimit d κ μ ∧ ∀ᵐ S ∂μ, S 0 = 0 := by
  have hR := (LBMHigherDim.radialInput_lgfRadialLaw' (d := d) (by omega)).recordLaw hκ
  refine ⟨GMCTilings.coneRadialLaw d κ, GMCTilings.coneRadialLaw_isProbability hd hκ,
    LBMHigherDim.isFirstPassageLimit_coneRadialLaw (by omega) hκ, ?_⟩
  rw [GMCTilings.Cone.coneRadialLaw_eq_palmLaw]
  exact GMCTilings.Cone.RecordLaw.ae_zero_palmLaw hR

/-- **Theorem B**: every first passage is attained, almost surely, and the recentred process has a limit in total variation on
every half-line `[T, ∞)`. -/
theorem theoremB (d : ℕ) (_hodd : Odd d) (hd : 2 < d) {γ : ℝ} (_hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    (∀ᵐ S ∂(GMCTilings.lgfRadialLaw d), ∀ b : ℝ, 0 < b →
      S (GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b) -
          (GMCTilings.coupling d γ - β) * GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b = -b ∧
        ∀ t < GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b,
          -b < S t - (GMCTilings.coupling d γ - β) * t) ∧
    ∃ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ ∧
      GMCTilings.IsFirstPassageLimit d (GMCTilings.coupling d γ - β) μ ∧ ∀ᵐ S ∂μ, S 0 = 0 := by
  have hκ : 0 < GMCTilings.coupling d γ - β := sub_pos.2 hβ
  refine ⟨?_, theoremB_limit_part d hd hκ⟩
  filter_upwards [(LBMHigherDim.radialInput_lgfRadialLaw' (d := d) (by omega)).sublinear] with S hS b _
  exact ⟨GMCTilings.Cone.drift_firstPassage hκ hS b, fun t ht => GMCTilings.Cone.drift_gt_of_lt_firstPassage hκ hS ht⟩

end OddDimQuantumCones.Br
