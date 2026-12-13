import CriticalCase.CD.Radial.CritLaw
import ConformalDimension.Radial.Interfaces

/-!
# R12a: interface twins of the radial chain at `a = 0` (packet P-CD-R12a)

The statements of CD Lemma 4.3, Proposition 4.4 and Proposition 4.6 at the critical law `P_* = critLaw`, `a = 0`, as
consumed by R8b, R9, R10 and R11 (CD-R R14: the subcritical `palmLaw`/`envLaw₀` interfaces of
`ConformalDimension.Radial.Interfaces` with `critLaw` in their place). The texts are **verbatim** from
`planning/drafts/PLAN-CD/ProbeR.lean` (owner R12a), so that the local copies in `ThinBand.lean` / `Envelope.lean`
(namespace `…ThinBand.Local` etc.) can be replaced by this import.

**Caveat (GCR-R12a-1, report `planning/reports/P-CD-R12a.md`).** `MarksBufferedStatementCrit`, `IsCellMarkMetricCrit`
and `EnvelopeStatementCrit` read the subcritical mark `Marks.envMark L 0 γ ξ t ω` at the critical environment `ω`
itself. Under `critLaw` the field of `ω` (radial part `P(w)`, `w(−s) → −∞`) is not of the form LGF + continuous, so no
clause of `IsCovariantVersion` constrains the covariant version `L` there: these texts are kept verbatim here, but the plan's
headline `marksBuffered_crit` is not provable from them as stated. The repaired mark process `critMark` (locality
functionals of `L` on the mark annuli; `CriticalCase/CD/Radial/EnvField.lean`) is the proposed replacement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ}

/-! #### Interface twins (CD-R R14: `palmLaw`/`envLaw₀` → `critLaw`, `a = 0`) -/

def MarksBufferedStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
      ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
        (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
        U ≤ C₂ * ∑ i ∈ S, A i →
        critLaw d ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)))

open Classical in
def EnvelopeCountStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
    ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ℓ)) < envR L 0 γ ξ ω (v₀ + j * ℓ)).card} ≤
        ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))

structure IsCellMarkMetricCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d)
    (D' : envSpace d → ContMetric d) : Prop where
  mark_eq : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
    Marks.envMark L 0 γ ξ t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)
  isLength : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (D' ω).IsLength
  proper : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (D' ω).Space

def EnvelopeGeometryStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∃ cE : ℝ, 0 ≤ cE ∧ ∀ D' : envSpace d → ContMetric d, IsCellMarkMetricCrit d ξ γ L D' →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envR L 0 γ ξ ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envR L 0 γ ξ ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ)

def EnvelopeStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  EnvelopeCountStatementCrit d ξ γ L ∧ EnvelopeGeometryStatementCrit d ξ γ L

structure IsEnvMetricFamilyCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d)
    (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d) : Prop
    extends IsCellMarkMetricCrit d ξ γ L D' where
  weyl : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ x y : Rd d,
      jInt ξ ω 0 * (Dm ω f).1 (x, y) ≤ Real.exp (ξ * c) * (D' ω).1 (x, y) ∧
        (D' ω).1 (x, y) ≤ Real.exp (ξ * c) * (jInt ξ ω 0 * (Dm ω f).1 (x, y))
  isLength_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (Dm ω f).IsLength
  proper_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (Dm ω f).Space

open Classical in
def ThinBandStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d),
    IsEnvMetricFamilyCrit d ξ γ L D' Dm →
    ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
          critLaw d ξ (Field.residualLaw d)
              {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
                IsThinBand (Dm ω f) α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card} ≤
            ENNReal.ofReal (C * α ^ (B * n))

end CriticalCase.CD.Radial
