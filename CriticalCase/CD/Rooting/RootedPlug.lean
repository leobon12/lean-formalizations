import CriticalCase.CD.Rooting.FieldRooting
import CriticalCase.CD.Rooting.RootedTransfer
import CriticalCase.CD.Rooting.RootedWeyl

/-!
# TR and RLW, unconditional (PLAN-CD-ENDGAME steps TR, RLW)

`ae_ae_rooted_of_ae` (probe STEP TR) and `ae_ae_rootedField_isLocalWeylModel` (probe STEP RLW), from the conditional theorems of
P-CD-E-TR / P-CD-E-RLW with FS's landed `fs_fieldRootingStatement` (P-CD-E-FS). A new file: `FieldRooting` imports both
`RootedTransfer` and `RootedWeyl`, so the plugs cannot live in those files (import cycle).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- STEP TR: transfer of almost sure properties of `(band, h̄)` to the rooted field. -/
theorem ae_ae_rooted_of_ae [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {L : ℝ} (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    {E : Rd d → (ℝ × Rd d → ℝ) → DistRd d → Prop}
    (hE : MeasurableSet {p : Rd d × (ℝ × Rd d → ℝ) × DistRd d | E p.1 p.2.1 p.2.2})
    (hEP : ∀ᵐ ω ∂P, ∀ x, E x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
      (ConformalDimension.Chaos.hbar P W ω)) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), E x (rootedBand P W x q) (rootedField P W x q) :=
  ae_ae_rooted_of_ae_of fs_fieldRootingStatement hd hW hL hQ hE hEP

/-- STEP RLW: the local Weyl model at the rooted field. -/
theorem ae_ae_rootedField_isLocalWeylModel {ξ : ℝ} {D : DistRd d → ContMetric d} [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W)
    {L : ℝ} (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
      (D (rootedField P W x q)).IsLength ∧ ProperSpace (D (rootedField P W x q)).Space ∧
      ConformalDimension.Rooting.IsLocalWeylModel ξ
        (CriticalCase.CD.Rooting.rootFieldDens x (rootPath P W x q)) x
        (D (ConformalDimension.Chaos.hbar P W q.1)) (D (rootedField P W x q)) :=
  ae_ae_rootedField_isLocalWeylModel_of_fieldRooting fs_fieldRootingStatement hd hξ hD hW hL hQ

end CriticalCase.CD.Rooting
