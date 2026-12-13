import CriticalCase.CD.Radial.EnvField
import CriticalCase.CD.Radial.Interfaces
import ConformalDimension.Radial.PB10Main

/-!
# The a = 0 interfaces restated for an abstract mark process (ruling CR21; PLAN-CD-ENDGAME (c))

Definitions only, verbatim from `planning/drafts/PLAN-CD-ENDGAME/Probe.lean` (l. 43–132). The landed twins of
`Interfaces.lean` read `Marks.envMark L 0 γ ξ`, which evaluates the covariant version `L` off its almost-sure class (GAP in
CD-R R12.3, rulings CR21/CR26); here the mark process `mk` is a parameter, instantiated with R12a's `critMark`. At
`mk = Marks.envMark L 0 γ ξ` the restated interfaces are the landed twins, by `rfl` (checked below).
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

/-- The envelope of a mark process `mk` (CD (4.6)): `R(u) = ξ ∫_{−∞}^u e^{−ξ(u−w)} mk(t(w)) dw`. For
`mk = Marks.envMark L 0 γ ξ` this is `envR L 0 γ ξ` by `rfl` (`PB10.envR_eq_envRg`). -/
def envRM (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞) (ω : envSpace d) (u : ℝ) : ℝ≥0∞ :=
  PB10.envRg ξ (fun w => mk (tClock ξ 0 ω w) ω) u

/-- Lemma 4.3 at `a = 0` for the mark process `mk`. -/
def MarksBufferedStatementM (d : ℕ) [NeZero d] (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞) : Prop :=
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
              ENNReal.ofReal (Real.exp (v * A i)) < mk (tClock ξ 0 ω u) ω} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)))

open Classical in
/-- Proposition 4.4 (a) at `a = 0` for the mark process `mk`. -/
def EnvelopeCountStatementM (d : ℕ) [NeZero d] (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞) : Prop :=
  ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
    ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ℓ)) < envRM ξ mk ω (v₀ + j * ℓ)).card} ≤
        ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))

/-- A metric whose cell marks are the marks `mk` (the (M3) link), a.s. under `P_*`. -/
structure IsCellMarkMetricM (d : ℕ) [NeZero d] (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞)
    (D' : envSpace d → ContMetric d) : Prop where
  mark_eq : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
    mk t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)
  isLength : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (D' ω).IsLength
  proper : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (D' ω).Space

/-- Proposition 4.4 (b) at `a = 0` for the mark process `mk`. -/
def EnvelopeGeometryStatementM (d : ℕ) [NeZero d] (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞) : Prop :=
  ∃ cE : ℝ, 0 ≤ cE ∧ ∀ D' : envSpace d → ContMetric d, IsCellMarkMetricM d ξ mk D' →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envRM ξ mk ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envRM ξ mk ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ)

/-- Proposition 4.4 at `a = 0` for the mark process `mk`. -/
def EnvelopeStatementM (d : ℕ) [NeZero d] (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞) : Prop :=
  EnvelopeCountStatementM d ξ mk ∧ EnvelopeGeometryStatementM d ξ mk

/-- A metric family `Dm` (perturbations `f`) around a cell-mark metric `D'` for the marks `mk`. -/
structure IsEnvMetricFamilyM (d : ℕ) [NeZero d] (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞)
    (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d) : Prop
    extends IsCellMarkMetricM d ξ mk D' where
  weyl : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ x y : Rd d,
      jInt ξ ω 0 * (Dm ω f).1 (x, y) ≤ Real.exp (ξ * c) * (D' ω).1 (x, y) ∧
        (D' ω).1 (x, y) ≤ Real.exp (ξ * c) * (jInt ξ ω 0 * (Dm ω f).1 (x, y))
  isLength_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (Dm ω f).IsLength
  proper_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (Dm ω f).Space

open Classical in
/-- Proposition 4.6 at `a = 0` for the mark process `mk`. -/
def ThinBandStatementM (d : ℕ) [NeZero d] (ξ : ℝ) (mk : ℝ → envSpace d → ℝ≥0∞) : Prop :=
  ∀ (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d),
    IsEnvMetricFamilyM d ξ mk D' Dm →
    ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
          critLaw d ξ (Field.residualLaw d)
              {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
                IsThinBand (Dm ω f) α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card} ≤
            ENNReal.ofReal (C * α ^ (B * n))

/-! Sanity: at `mk = envMark` the restated interfaces are the landed twins, by `rfl`. -/

example [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) :
    MarksBufferedStatementCrit d ξ γ L = MarksBufferedStatementM d ξ (Marks.envMark L 0 γ ξ) := rfl

-- (The count twin's `rfl` check of the probe needs the probe's import context; it is not part of the plan's statements.)

/-- The cell-mark metric of the critical family: `D'(ω) = J₀(ω) · envMetricCrit(ω, 0)` (forced by the `weyl` field at
`f = 0`, report P-CD-R11 §1; the `dite` only guards the junk environments with `J₀ ≤ 0`, a `P_*`-null set). -/
def envMetricCritJ [NeZero d] (D : DistRd d → ContMetric d) (ξ : ℝ) (ω : envSpace d) : ContMetric d :=
  if h : 0 < jInt ξ ω 0 then (envMetricCrit D (Real.sqrt (2 * d)) ξ ω 0).smul (jInt ξ ω 0) h
  else envMetricCrit D (Real.sqrt (2 * d)) ξ ω 0

end CriticalCase.CD.Radial
