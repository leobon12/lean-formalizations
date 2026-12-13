import HigherDimLFPP.Frozen.E1
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Select.GeodRel
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.LiminfLimsup
import SmallParameterAllDim.Frozen.G.Defs.IsSubseqLawLimit
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import SmallParameterAllDim.Frozen.Provider.G.SharedConstantsGamma

/-!
# Frozen anchor `SmallParameterAllDim.STG.shared_constants_gamma_of_split` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, p. 4 l. 176-177 with (1.7), (1.9), (1.10) (one pair c_d, C_d; gamma form).

State DRAFT_SORRY (author approval by delegation, ruling D16 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/FREEZE-FG/proofs/SharedConstantsGamma.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: new per AUD-G3 MINOR 2 (generated from ST-G-R gen.py strings by FREEZE-FG/mk_gamma_twin.py). The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.G.shared_constants_gamma_of_split` in the provider module
`SmallParameterAllDim.Frozen.Provider.G.SharedConstantsGamma` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.G.shared_constants_gamma_of_split`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Shared constants, γ-parameterization**: the per-file constants of the γ forms of (1.7), (1.9), (1.10) can be taken
equal, as G prints them. -/
theorem shared_constants_gamma_of_split
    (h_small_height_gamma :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ,
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ ξγ : ℝ → ℝ,
        (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
      ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
        P {ω | maxDev d (η (ξγ γ) ω) ≤ a * γ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1)))
    (h_upper_tail_gamma_limsup :
      ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ ξγ : ℝ → ℝ,
        (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ A : ℝ, 1 ≤ A →
        limsup (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)) ≤
          ENNReal.ofReal (C * Real.exp (-c * A ^ 3)))
    (h_upper_tail_gamma_liminf :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ ξγ : ℝ → ℝ,
        (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ A : ℝ, 1 ≤ A →
        ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
          liminf (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)))
    (h_limit_laws_gamma_upper :
      ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ ξγ : ℝ → ℝ,
        (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
        IsSubseqLawLimit P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ν →
        ∀ A : ℝ, 1 ≤ A → ν (Ioi A) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)))
    (h_limit_laws_gamma_lower :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ ξγ : ℝ → ℝ,
        (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
        IsSubseqLawLimit P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ν →
        (∀ a ∈ Ioc (0 : ℝ) 1, ν (Iic a) ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
        ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ ν (Ioi A)) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
      P {ω | maxDev d (η (ξγ γ) ω) ≤ a * γ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      (∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
        liminf (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)) ∧
      limsup (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) ∧
      (∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      IsSubseqLawLimit P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ν →
      (∀ a ∈ Ioc (0 : ℝ) 1, ν (Iic a) ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A →
        ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ ν (Ioi A) ∧
        ν (Ioi A) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.G.shared_constants_gamma_of_split
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim.STG
-- FROZEN_ANCHOR_SUFFIX_END
