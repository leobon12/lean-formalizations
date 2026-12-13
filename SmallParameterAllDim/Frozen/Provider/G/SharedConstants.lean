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
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath

/-!
# Provider of `SmallParameterAllDim.STG.shared_constants_of_split` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.SharedConstants` (`SmallParameterAllDim/Frozen/G/SharedConstants.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.shared_constants_of_split`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.shared_constants_of_split` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit hypothesis binder(s) `h_small_height`, `h_upper_tail_limsup`, `h_upper_tail_liminf`, `h_limit_laws_upper`, `h_limit_laws_lower`, `h_path_limit_laws_upper`, `h_path_limit_laws_lower` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-SharedConstants.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- **Shared constants**: the per-file constants of (1.7), (1.9), (1.10), (1.14) can be taken equal, as G prints them. -/
theorem _root_.SmallParameterAllDim.Provider.G.shared_constants_of_split
    (h_small_height :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ,
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
        P {ω | maxDev d (η ξ ω) ≤ a * ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1)) := by assumption)
    (h_upper_tail_limsup :
      ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ A : ℝ, 1 ≤ A →
        limsup (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) ≤
          ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by assumption)
    (h_upper_tail_liminf :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ A : ℝ, 1 ≤ A →
        ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
          liminf (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) := by assumption)
    (h_limit_laws_upper :
      ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
        IsSubseqLawLimit P (fun ξ ω => maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ν →
        ∀ A : ℝ, 1 ≤ A → ν (Ioi A) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by assumption)
    (h_limit_laws_lower :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
        IsSubseqLawLimit P (fun ξ ω => maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ν →
        (∀ a ∈ Ioc (0 : ℝ) 1, ν (Iic a) ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
        ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ ν (Ioi A) := by assumption)
    (h_path_limit_laws_upper :
      ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
        IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
        (∀ᵐ x ∂μ, x 0 = 0 ∧ x 1 = 0 ∧ ∀ t : unitInterval, inner ℝ (x t) (e₁ d) = 0) ∧
        ∀ A : ℝ, 1 ≤ A → μ {x | A < ‖x‖} ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by assumption)
    (h_path_limit_laws_lower :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
        IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
        (∀ a ∈ Ioc (0 : ℝ) 1, μ {x | ‖x‖ ≤ a} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
        ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ μ {x | A < ‖x‖} := by assumption) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
      P {ω | maxDev d (η ξ ω) ≤ a * ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      (∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
        liminf (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) ∧
      limsup (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) ∧
      (∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      IsSubseqLawLimit P (fun ξ ω => maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ν →
      (∀ a ∈ Ioc (0 : ℝ) 1, ν (Iic a) ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A →
        ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ ν (Ioi A) ∧
        ν (Ioi A) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) ∧
      (∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ᵐ x ∂μ, x 0 = 0 ∧ x 1 = 0 ∧ ∀ t : unitInterval, inner ℝ (x t) (e₁ d) = 0) ∧
      (∀ a ∈ Ioc (0 : ℝ) 1, μ {x | ‖x‖ ≤ a} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A →
        ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ μ {x | A < ‖x‖} ∧
        μ {x | A < ‖x‖} ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) := by
  intro d hd
  have pow_le : ∀ {C C' a : ℝ}, C ≤ C' → 0 ≤ a →
      ENNReal.ofReal (C * a ^ ((d : ℝ) - 1)) ≤ ENNReal.ofReal (C' * a ^ ((d : ℝ) - 1)) :=
    fun hC ha => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ha _))
  have low_le : ∀ {C C' A : ℝ}, C ≤ C' → 0 ≤ A →
      ENNReal.ofReal (1 / 4 * Real.exp (-C' * A ^ 3)) ≤ ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) := by
    intro C C' A hC hA
    apply ENNReal.ofReal_le_ofReal
    have h3 := pow_nonneg hA 3
    have : -C' * A ^ 3 ≤ -C * A ^ 3 := by nlinarith
    have := Real.exp_le_exp.2 this
    linarith
  have up_le : ∀ {c c' C C' A : ℝ}, c' ≤ c → C ≤ C' → 0 ≤ C' → 0 ≤ A →
      ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) ≤ ENNReal.ofReal (C' * Real.exp (-c' * A ^ 3)) := by
    intro c c' C C' A hc hC hC' hA
    apply ENNReal.ofReal_le_ofReal
    have h3 := pow_nonneg hA 3
    have h1 : -c * A ^ 3 ≤ -c' * A ^ 3 := by nlinarith
    have h2 := Real.exp_le_exp.2 h1
    calc C * Real.exp (-c * A ^ 3) ≤ C' * Real.exp (-c * A ^ 3) :=
          mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _ ≤ C' * Real.exp (-c' * A ^ 3) := mul_le_mul_of_nonneg_left h2 hC'
  obtain ⟨C1, h1⟩ := h_small_height d hd
  obtain ⟨c2, C2, hc2, hC2, h2⟩ := h_upper_tail_limsup d hd
  obtain ⟨C3, hC3, h3⟩ := h_upper_tail_liminf d hd
  obtain ⟨c4, C4, hc4, hC4, h4⟩ := h_limit_laws_upper d hd
  obtain ⟨C5, hC5, h5⟩ := h_limit_laws_lower d hd
  obtain ⟨c6, C6, hc6, hC6, h6⟩ := h_path_limit_laws_upper d hd
  obtain ⟨C7, hC7, h7⟩ := h_path_limit_laws_lower d hd
  set C := max C1 (max C2 (max C3 (max C4 (max C5 (max C6 C7))))) with hCdef
  set c := min c2 (min c4 c6) with hcdef
  have k1 : C1 ≤ C := le_max_left _ _
  have k2 : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : C3 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k4 : C4 ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k5 : C5 ≤ C := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
  have k6 : C6 ≤ C := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k7 : C7 ≤ C := (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC : 0 < C := hC2.trans_le k2
  have j2 : c ≤ c2 := min_le_left _ _
  have j4 : c ≤ c4 := (min_le_right _ _).trans (min_le_left _ _)
  have j6 : c ≤ c6 := (min_le_right _ _).trans (min_le_right _ _)
  have hc : 0 < c := lt_min hc2 (lt_min hc4 hc6)
  refine ⟨c, C, hc, hC, ?_, ?_, ?_, ?_⟩
  · intro ξ₀ hξ₀ D hD
    obtain ⟨ξ₁, hξ₁, H⟩ := h1 ξ₀ hξ₀ D hD
    refine ⟨ξ₁, hξ₁, ?_⟩
    intro Ω _ P _ h hh η hη ξ hξ a ha
    exact (H P h hh η hη ξ hξ a ha).trans (pow_le k1 ha.1.le)
  · intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη A hA
    have hA0 : (0 : ℝ) ≤ A := by linarith
    exact ⟨(low_le k3 hA0).trans (h3 ξ₀ hξ₀ D hD P h hh η hη A hA),
      (h2 ξ₀ hξ₀ D hD P h hh η hη A hA).trans (up_le j2 k2 hC.le hA0)⟩
  · intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη ν hν hl
    obtain ⟨hs, hlow⟩ := h5 ξ₀ hξ₀ D hD P h hh η hη ν hν hl
    refine ⟨fun a ha => (hs a ha).trans (pow_le k5 ha.1.le), fun A hA => ?_⟩
    have hA0 : (0 : ℝ) ≤ A := by linarith
    exact ⟨(low_le k5 hA0).trans (hlow A hA),
      (h4 ξ₀ hξ₀ D hD P h hh η hη ν hν hl A hA).trans (up_le j4 k4 hC.le hA0)⟩
  · intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη μ hμ hl
    obtain ⟨h0, hup⟩ := h6 ξ₀ hξ₀ D hD P h hh η hη μ hμ hl
    obtain ⟨hs, hlow⟩ := h7 ξ₀ hξ₀ D hD P h hh η hη μ hμ hl
    refine ⟨h0, fun a ha => (hs a ha).trans (pow_le k7 ha.1.le), fun A hA => ?_⟩
    have hA0 : (0 : ℝ) ≤ A := by linarith
    exact ⟨(low_le k7 hA0).trans (hlow A hA), (hup A hA).trans (up_le j6 k6 hC.le hA0)⟩

end SmallParameterAllDim.STG
