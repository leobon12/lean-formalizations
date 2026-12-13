import CriticalCase.MK.Crit.Tree
import CriticalCase.MK.Crit.GreenPlug
import CriticalCase.MK.Params.Boundary
import CriticalCase.Chaos.Version

/-!
# KTH-1, unconditional

The KTH-1 plan headline (`planning/PACKETS-MK.md`, block KTH-1; (6.6) at infinite depth for every subdivision factor
`m ≥ 2`), obtained from the conditional `lintegral_treeHtInfM_rpow_le_of` (P-MK-KTH-1) by supplying the three landed
predecessor headlines: GS `tsum_lintegral_killed_le` (PLUG-2), PAR `exists_boundary_params_crit`, and CH-VER
`ae_bandField_wnScale` (taken at `Ω : Type`, the universe of the headline).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric

variable {d : ℕ}

/-- KTH-1 headline: (6.6) uniformly in the depth, at infinite depth, for every subdivision factor `m ≥ 2` (A8). -/
theorem lintegral_treeHtInfM_rpow_le [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m) :
    ∃ q K : ℝ, γ / ξ < q ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))) :=
  lintegral_treeHtInfM_rpow_le_of hd hγ hγd hξ hD hm (tsum_lintegral_killed_le (d := d))
    (exists_boundary_params_crit (d := d)) CriticalCase.Chaos.ae_bandField_wnScale

end CriticalCase.MK.Crit
