import CriticalCase.CD.BallMass.Prop62
import CriticalCase.CD.BallMass.GridBoundV

/-!
# Proposition 6.2 at criticality, unconditional (PLUG-16)

GB's landed headline `CriticalCase.CD.BallMass.ae_gridBoundV` (`CriticalCase/CD/BallMass/GridBoundV.lean`) is plugged into
the binder `hGB` of the conditional theorems of `CriticalCase/CD/BallMass/Prop62.lean`. The binder is GB's headline with
`BallMass.GridBoundV` unfolded, so the only bridge is `BallMass.ae_gridBoundV_unfolded` (definitional unfolding, one
`fun`). Each theorem here is the `_of` original minus `_of`, with the same statement minus `hGB`. The headline
`BallMass.prop62_crit` is the P62 card's statement (planning/PACKETS-CD.md) verbatim, at `Ω : Type` (ruling CR17).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric
open ConformalDimension.BallMass (sc bmGrid)

namespace CriticalCase.CD

variable {d : ℕ}

namespace BallMass

variable [NeZero d]

set_option linter.unusedVariables false in
/-- GB's headline `BallMass.ae_gridBoundV` with `BallMass.GridBoundV` unfolded: verbatim the binder `hGB` of the
conditional theorems of `Prop62.lean` (bridge, definitional unfolding). -/
theorem ae_gridBoundV_unfolded :
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) :=
  @fun _ _ _ _ _ hd _ hξ _ hD hW _ hMm hM _ hϑ hϑξ _ hR => ae_gridBoundV hd hξ hD hW hMm hM hϑ hϑξ hR

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Proposition 6.2 at criticality** (P62 plan headline, verbatim from the P62 card, at `Ω : Type` per ruling CR17;
CD l. 951–1018), unconditional: `prop62_crit_of` with GB plugged in. -/
theorem prop62_crit [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r} :=
  prop62_crit_of ae_gridBoundV_unfolded hd hξ hD hW hMm hM hq₀

/-- The diameter claim, almost-sure form (`ae_internal_le_of` with GB plugged in; CD l. 984–1004). -/
theorem ae_internal_le [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) (R₀ : ℝ) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧ ∃ ρ₀ > 0, ∀ c ∈ closedBall (0 : Rd d) R₀, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ x ∈ ball c ρ, (D (ConformalDimension.Chaos.hbar P W ω)).internal (ball c ρ) c x ≤
        ENNReal.ofReal (B * (M ω (ball c ρ)).toReal ^ ϑ) :=
  ae_internal_le_of ae_gridBoundV_unfolded hd hξ hD hW hMm hM hϑ hϑξ R₀

/-- **Node `cd.prop.6.2#ball-mass-X`** (contract `cd.prop.6.2#ball-mass-X@crit-1`; CD l. 1005–1016), unconditional. -/
theorem ballMassX [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r} :=
  ballMassX_of ae_gridBoundV_unfolded hd hξ hD hW hMm hM hq₀

/-- **Node `cd.prop.6.2#weyl-transfer`** (contract `cd.prop.6.2#weyl-transfer@crit-1`; CD l. 1016–1018),
unconditional. -/
theorem weylTransfer [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ),
      CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
          (fun t x => CriticalCase.Chaos.bandPathFun P W ω t x + f x)
          ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y))) ∧
        ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
          ENNReal.ofReal (c * r ^ q₀) ≤ ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y)))
            {y | (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)).1 (x, y) < r} :=
  weylTransfer_of ae_gridBoundV_unfolded hd hξ hD hW hMm hM hq₀

/-- **Node `cd.prop.6.2`** (contract `cd.prop.6.2@crit-1`; CD l. 951–954, proof l. 958–1018), unconditional. -/
theorem prop62_node [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) (K : Set (Rd d)) (hK : IsCompact K) :
    ∀ᵐ ω ∂P, (∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r}) ∧
      ∀ f : C(Rd d, ℝ),
        CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
            (fun t x => CriticalCase.Chaos.bandPathFun P W ω t x + f x)
            ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y))) ∧
          ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
            ENNReal.ofReal (c * r ^ q₀) ≤
              ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y)))
                {y | (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)).1 (x, y) < r} :=
  prop62_node_of ae_gridBoundV_unfolded hd hξ hD hW hMm hM hq₀ K hK

/-- **Node `cd.prop.6.2#internal-diameter`** (contract `cd.prop.6.2#internal-diameter@crit-1`; CD l. 984–1004),
unconditional. -/
theorem internalDiam [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) (R₀ : ℝ) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧ ∃ ρ₀ > 0, ∀ c ∈ closedBall (0 : Rd d) R₀, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ x ∈ ball c ρ, ∀ y ∈ ball c ρ, (D (ConformalDimension.Chaos.hbar P W ω)).internal (ball c ρ) x y ≤
        ENNReal.ofReal (B * (M ω (ball c ρ)).toReal ^ ϑ) :=
  internalDiam_of ae_gridBoundV_unfolded hd hξ hD hW hMm hM hϑ hϑξ R₀

/-- **Node `cd.prop.6.2#pathwise-choice`** (contract `cd.prop.6.2#pathwise-choice@crit-1`; CD l. 995–1004),
unconditional. -/
theorem pathwiseChoice [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ < η / (2 * Real.sqrt (2 * d)) → ∀ C₀ : ℝ, 0 < C₀ →
      ∀ᵐ ω ∂P, (∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω))) ∧
        ∀ᶠ m : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
          ∑' n : ℕ, ⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1), ⨆ y ∈ closedBall x (C₀ * Real.exp (-(m + n : ℕ))),
            ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω)) ≤ ENNReal.ofReal ((m : ℝ) ^ (-θ)) :=
  pathwiseChoice_of ae_gridBoundV_unfolded hd hξ hD hW hMm hM hϑ hϑξ hR

end BallMass

end CriticalCase.CD
