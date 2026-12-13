import CriticalCase.CD.Radial.Stationary
import CriticalCase.CD.Radial.MarkovPlug

/-!
# R2d, unconditional (PLUG-9)

Every conditional theorem of `CriticalCase/CD/Radial/Stationary.lean` (P-CD-R2d) with R2c's landed headline
`CriticalCase.CD.Radial.map_yProc_shift_critLaw` (`CriticalCase/CD/Radial/MarkovPlug.lean`) supplied for the binder
`H2c` (plug-in term `@map_yProc_shift_critLaw`, checked in `planning/reports/P-CD-R2d.md`). Each theorem is named as its
`_of` original minus `_of`, with the same statement minus `H2c`.

The R2d headline `map_uShift_critLaw` is the card's statement verbatim (PACKETS-CD.md, card R2d). The card text has
no `[NeZero d]`; the ProbeR context adds one, and the form here without it is stronger and implies that one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace Stationary

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

/-- Stationarity of the continuous path `yPath` under `P_*`, every shift `c ∈ ℝ` (from R2c). -/
theorem map_shiftC_yPath
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (c : ℝ) :
    ((critLaw d ξ μG).map (yPath ξ)).map (shiftC c) = (critLaw d ξ μG).map (yPath ξ) :=
  map_shiftC_yPath_of @map_yProc_shift_critLaw hξ hG c

/-- The path of `Ψ_c ω` has the law of the path of `ω` under `P_*`, every `c ∈ ℝ` (CD-R R2.11, step 3). -/
theorem map_uShiftC_fst
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (c : ℝ) :
    (critLaw d ξ μG).map (fun ω => (uShiftC ξ c ω).1) = (critLaw d ξ μG).map Prod.fst :=
  map_uShiftC_fst_of @map_yProc_shift_critLaw hξ hG c

/-- `Ψ_u`-invariance of `P_*` for the measurable version `uShiftC`. -/
theorem map_uShiftC_critLaw
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    (critLaw d ξ μG).map (uShiftC ξ u) = critLaw d ξ μG :=
  map_uShiftC_critLaw_of @map_yProc_shift_critLaw hξ hG u

/-- Two-sided stationarity of `Y` for every `c ∈ ℝ`. -/
theorem map_yProc_shift
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (c : ℝ) :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) :=
  map_yProc_shift_of @map_yProc_shift_critLaw hξ hG c

/-- The invariant law `π₀ = Exp(2)`: `Y_u ∼ π₀` under `P_*` for every `u ∈ ℝ`. -/
theorem map_yProc_critLaw
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    (critLaw d ξ μG).map (fun ω => yProc ξ 0 ω u) = expMeasure 2 :=
  map_yProc_critLaw_of @map_yProc_shift_critLaw hξ hG u

/-- `Ψ_u` preserves `P_*` (measurable version `uShiftC`; R2.12 (a)). -/
theorem measurePreserving_uShiftC
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    MeasurePreserving (uShiftC ξ u) (critLaw d ξ μG) (critLaw d ξ μG) :=
  measurePreserving_uShiftC_of @map_yProc_shift_critLaw hξ hG u

/-- Every measurable functional of the environment is stationary under the deterministic `u`-shifts. -/
theorem map_comp_uShift
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) {β : Type*}
    [MeasurableSpace β] {Φ : envSpace d → β} (hΦ : Measurable Φ) :
    (critLaw d ξ μG).map (fun ω => Φ (uShift ξ 0 u ω)) = (critLaw d ξ μG).map Φ :=
  map_comp_uShift_of @map_yProc_shift_critLaw hξ hG u hΦ

/-- **Fresh start at deterministic `u`-times** (R2.12 (b)): after the shift `Ψ_{u₀}`, the forward path is a
standard Brownian motion independent of the past, which carries `Y₀(Ψ_{u₀}ω) = Y_{u₀}`. -/
theorem lintegral_uShift_fwd
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u₀ : ℝ)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) {F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) *
        F (yProc ξ 0 (uShift ξ 0 u₀ ω) 0, fwdPath (uShift ξ 0 u₀ ω).1) ∂(critLaw d ξ μG) =
      ∫⁻ ω, X (pastMap ω) * ∫⁻ V, F (yProc ξ 0 ω 0, V) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) :=
  lintegral_uShift_fwd_of @map_yProc_shift_critLaw hξ hG u₀ hX hF

end Stationary

open Stationary

universe uβ

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **R2d headline** (PACKETS-CD.md, card R2d, verbatim; CD-R Theorem R2.11; replaces CD l. 1136–1138),
unconditional: `P_*` is invariant under every deterministic `u`-shift `Ψ_u = θ_{t(u)}`. Closes no graph node. -/
theorem map_uShift_critLaw
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG :=
  map_uShift_critLaw_of @map_yProc_shift_critLaw hξ hG u

/-- **Node `cd.prop.3.2#stationary-diffusion`** (contract `cd.prop.3.2#stationary-diffusion@crit-1`, read
through GCR-C1; CD Prop 3.2, l. 390–406, proof l. 418–422), unconditional: under `P_*` the `u`-time process `Y` at
`a = 0` is stationary for every shift, has invariant law `Exp(2)` at every time, is reversible, and almost surely is
continuous and positive, with the clock `t(u) = ξ⁻¹ ∫_0^u dv/Y_v` a strictly increasing bijection, `t(0) = 0`,
`t'(u) = (ξY_u)⁻¹`. -/
theorem stationaryDiffusion
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    (∀ c : ℝ, (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u)) ∧
    (∀ u : ℝ, (critLaw d ξ μG).map (fun ω => yProc ξ 0 ω u) = expMeasure 2) ∧
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (-u)) =
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), Continuous (yProc ξ 0 ω) ∧ (∀ u, 0 < yProc ξ 0 ω u) ∧
        StrictMono (tClock ξ 0 ω) ∧ Function.Bijective (tClock ξ 0 ω) ∧ tClock ξ 0 ω 0 = 0 ∧
        (∀ u, HasDerivAt (tClock ξ 0 ω) (ξ * yProc ξ 0 ω u)⁻¹ u) ∧
        ∀ u, ∫ v in (0 : ℝ)..u, (ξ * yProc ξ 0 ω v)⁻¹ = tClock ξ 0 ω u) :=
  stationaryDiffusion_of @map_yProc_shift_critLaw hξ hG

/-- **Node `cd.prop.3.2#physical-time-change`** (contract `cd.prop.3.2#physical-time-change@crit-1`, read
through GCR-C1; CD Prop 3.2, l. 400–417, proof l. 423–429), unconditional: (3.6), (3.7), the properties of `J`, the
fresh-start description of the physical arrival times, independence of the forward Brownian path from the past, and
the same from every deterministic `u`-origin `u₀`. -/
theorem physicalTimeChange
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ u : ℝ,
        ξ ^ 2 * yProc ξ 0 ω u = Real.exp (ξ * ω.1 (tClock ξ 0 ω u)) / jInt ξ ω (tClock ξ 0 ω u) ∧
        jInt ξ ω (tClock ξ 0 ω u) = Real.exp (ξ * u) / (ξ ^ 2 * yProc ξ 0 ω 0) ∧
        ω.1 (tClock ξ 0 ω u) = u + ξ⁻¹ * Real.log (yProc ξ 0 ω u / yProc ξ 0 ω 0)) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), (∀ t, HasDerivAt (jInt ξ ω) (Real.exp (ξ * ω.1 t)) t) ∧
        StrictMono (jInt ξ ω) ∧ Tendsto (jInt ξ ω) atBot (𝓝 0)) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), yProc ξ 0 ω 0 = qProc ξ (pastMap ω) 0 / ξ ^ 2 ∧ ∀ ℓ : ℝ, 0 ≤ ℓ →
        HitsLevel ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ ∧
        tClock ξ 0 ω ℓ = fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ ∧
        yProc ξ 0 ω ℓ = fwdY ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ) ∧
    (∀ y : ℝ, 0 < y → ∀ ℓ : ℝ, IsStoppingTime LBMHigherDim.DMS.realFilt (fwdTauE ξ y ℓ)) ∧
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, pastMap ω)) =
        BouRabeeGwynne.realWienerLaw.prod ((critLaw d ξ μG).map pastMap) ∧
    (∀ (u₀ : ℝ) {X : envSpace d → ℝ≥0∞}, Measurable X → ∀ {F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞}, Measurable F →
        ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) *
            F (yProc ξ 0 (uShift ξ 0 u₀ ω) 0, fwdPath (uShift ξ 0 u₀ ω).1) ∂(critLaw d ξ μG) =
          ∫⁻ ω, X (pastMap ω) * ∫⁻ V, F (yProc ξ 0 ω 0, V) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG)) :=
  physicalTimeChange_of @map_yProc_shift_critLaw hξ hG

/-- **Node `cd.prop.3.2#shift-stationarity`** (contract `cd.prop.3.2#shift-stationarity@crit-1`; CD Prop 3.2,
l. 411–413, proof l. 430–436), unconditional: (a) the pathwise shift identities of `Ψ_{u₀}` (incl. the field identity
(3.8) and the cocycle), and (b) `P_*` is `Ψ_{u₀}`-invariant, so `Φ ∘ Ψ_{u₀}` has the law of `Φ` for measurable `Φ`. -/
theorem shiftStationarity [NeZero d]
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u₀ : ℝ) :
    (∀ᵐ ω ∂(critLaw d ξ μG),
        uShift ξ 0 u₀ ω ∈ critGood d ξ ∧
        uShift ξ 0 u₀ ω = envFlow (tClock ξ 0 ω u₀) ω ∧
        (∀ v, tClock ξ 0 (uShift ξ 0 u₀ ω) v = tClock ξ 0 ω (u₀ + v) - tClock ξ 0 ω u₀) ∧
        (∀ t, (uShift ξ 0 u₀ ω).1 t = ω.1 (tClock ξ 0 ω u₀ + t) - ω.1 (tClock ξ 0 ω u₀)) ∧
        (∀ t, (uShift ξ 0 u₀ ω).1 t = recon ξ (shiftC u₀ (yPath ξ ω)) t) ∧
        (∀ v, yProc ξ 0 (uShift ξ 0 u₀ ω) v = yProc ξ 0 ω (u₀ + v)) ∧
        ω.1 (tClock ξ 0 ω u₀) - u₀ = ξ⁻¹ * Real.log (yProc ξ 0 ω u₀ / yProc ξ 0 ω 0) ∧
        (uShift ξ 0 u₀ ω).2 =
          (distDilate (tClock ξ 0 ω u₀) ω.2.1, ω.2.2 - ((tClock ξ 0 ω u₀ : ℝ) : UnitAddCircle)) ∧
        (∀ Q : ℝ, Field.envF 0 Q ξ (uShift ξ 0 u₀ ω) =
          addConst (distDilate (tClock ξ 0 ω u₀) (Field.envF 0 Q ξ ω)) (Q * tClock ξ 0 ω u₀ - u₀)) ∧
        (∀ u : ℝ, uShift ξ 0 (u + u₀) ω = uShift ξ 0 u (uShift ξ 0 u₀ ω))) ∧
    (critLaw d ξ μG).map (uShift ξ 0 u₀) = critLaw d ξ μG ∧
    (∀ {β : Type uβ} [MeasurableSpace β] {Φ : envSpace d → β}, Measurable Φ →
        (critLaw d ξ μG).map (fun ω => Φ (uShift ξ 0 u₀ ω)) = (critLaw d ξ μG).map Φ) :=
  shiftStationarity_of @map_yProc_shift_critLaw hξ hG u₀

end CriticalCase.CD.Radial
