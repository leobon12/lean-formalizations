import PositiveQMetric.S21.CompletionCanonical
import PositiveQMetric.S21.ChainWindow
import PositiveQMetric.S21.ChainGauss
import PositiveQMetric.S21.UnitWindow
import PositiveQMetric.S21.ChainMoments
import PositiveQMetric.S21.ChainVersions
import PositiveQMetric.S21.ChainLocalField

/-!
# Theorem 1.2 with SV-21.3's chain reduced to Lemma 13.14's inputs

`s21_theorem12_actual_components` with the component density
`S21CoreEnvComponents` produced from

* the drift component: S15-type canonical-field inputs `S21ChainDriftInputs`
  (local σ-algebras, colouring with Hölder decoupling, measurability, uniform
  moments of the core-chain envelopes and of the unit ratios), together with the
  rate condition of `s21_coreEnvComponents_of_drift`;
* the window component: the Gaussian terminal bound (proved,
  `s21_terminal_window`, under its rate condition), a.s. finiteness of the chain
  cores, and the Gaussian unit-ratio window `S21UnitRatioWindow` at a ratio `Λ`
  with `Λ (1 + cap/(C-α+ε)) ≤ AH` for the explicit drift cap
  (`s21_coreEnvComponents_actual`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Theorem 1.2 for the actual metrics, with SV-21.3's chain density reduced
to the drift inputs (uniform in `ρ`), the finiteness of the cores and the
unit-ratio window.** -/
theorem s21_theorem12_actual_drift (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH κV b Λ : ℝ) (ℓ : ℕ) (M : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- Lemma 13.14's drift inputs for the canonical field, constants uniform in `ρ`
          0 < δ₀ ∧ 0 < ℓ ∧ 0 < pH ∧ M < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainDriftInputs (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
            (s21Unit p) C (C / 2) κc δ₀ ρ ℓ pH κV M) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (κV + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- a.s. finiteness of the chain cores
          (∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
            ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
              s21ChainCore (Ecan g).toExtMetric (cappedConstraint (0 : Space p.d) R) c
                (ρ * R / 128) κc C (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤) ∧
          -- the Gaussian unit-ratio window
          S21UnitRatioWindow p Λ ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_components p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, κV, b, Λ, ℓ, M, haH, hAH2, hpStar, hκc, hlabel,
        hδ₀, hℓ, hpH, hM, hb, hcapb, hin, hrate, hβ, hAH, hfin, hunit, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, haH, hAH2, hpStar, hκc.le, hlabel,
        s21_coreEnvComponents_actual p Ecan hC (by linarith : C / 2 < C) hκc hδ₀ hℓ hpH hM hb
          hcapb hrate hβ hAH hin hfin hunit, htc⟩)

/-- **Theorem 1.2 for the actual metrics, with SV-21.3 reduced to Lemma 13.14's core
drift inputs** (`S21ChainDriftCoreInputs`; the Gaussian unit-ratio moment clause and
the measurability of the unit ratios are proved, with `κV = s21GaussKappa p pH ℓ`),
the finiteness of the cores and the unit-ratio window. -/
theorem s21_theorem12_actual_drift_core (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ : ℝ) (ℓ : ℕ) (M : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- Lemma 13.14's core drift inputs (the Gaussian clauses are proved), uniform in `ρ`
          0 < δ₀ ∧ 0 < ℓ ∧ 0 < pH ∧ M < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainDriftCoreInputs p Ecan C (C / 2) κc δ₀ ρ ℓ pH M) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- a.s. finiteness of the chain cores
          (∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
            ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
              s21ChainCore (Ecan g).toExtMetric (cappedConstraint (0 : Space p.d) R) c
                (ρ * R / 128) κc C (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤) ∧
          -- the Gaussian unit-ratio window
          S21UnitRatioWindow p Λ ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_drift p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, ℓ, M, haH, hAH2, hpStar, hκc, hlabel,
        hδ₀, hℓ, hpH, hM, hb, hcapb, hin, hrate, hβ, hAH, hfin, hunit, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, s21GaussKappa p pH ℓ, b, Λ, ℓ, M, haH, hAH2, hpStar, hκc,
        hlabel, hδ₀, hℓ, hpH, hM, hb, hcapb,
        fun ρ hρ => s21_chainDriftInputs_of_core p Ecan hρ hpH hℓ (hin ρ hρ),
        hrate, hβ, hAH, hfin, hunit, htc⟩)

/-- **Theorem 1.2 for the actual metrics, with SV-21.3 reduced to Lemma 13.14's core
drift inputs, the finiteness of the cores, and decoupling of the unit-ratio failures
across levels** (the Gaussian unit-ratio window is proved from it,
`s21_unitRatioWindow_of_lambda`). -/
theorem s21_theorem12_actual_drift_dec (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- Lemma 13.14's core drift inputs (the Gaussian clauses are proved), uniform in `ρ`
          0 < δ₀ ∧ 0 < ℓ ∧ 0 < pH ∧ M < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainDriftCoreInputs p Ecan C (C / 2) κc δ₀ ρ ℓ pH M) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- a.s. finiteness of the chain cores
          (∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
            ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
              s21ChainCore (Ecan g).toExtMetric (cappedConstraint (0 : Space p.d) R) c
                (ρ * R / 128) κc C (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤) ∧
          -- decoupling of the unit-ratio failures across levels, `Λ` beyond the threshold
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_drift_core p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M, haH, hAH2, hpStar, hκc, hlabel,
        hδ₀, hℓ, hpH, hM, hb, hcapb, hin, hrate, hβ, hAH, hfin, hℓu, hpu, hΛ, hdec, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, ℓ, M, haH, hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH,
        hM, hb, hcapb, hin, hrate, hβ, hAH, hfin,
        s21_unitRatioWindow_of_lambda p hQ.le hℓu hpu hΛ hdec, htc⟩)

/-- **Theorem 1.2 for the actual metrics, with SV-21.3 reduced to two canonical-field
inputs of S15's type**: Lemma 13.14's core inputs on the extended cores
(`S21ChainCoreMomentInputs`: local σ-algebras with the colored block inequality,
measurability of the cores, locality, uniform core moment; the a.s. finiteness of
the cores follows) and decoupling of the unit-ratio failures across levels
(`S21UnitWindowDecoupling`), with the rate conditions on the constants. -/
theorem s21_theorem12_actual_moments (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- Lemma 13.14's core inputs on the extended cores (Gaussian clauses, finiteness proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 0 < pH ∧ M < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMomentInputs p Ecan C (C / 2) κc δ₀ ρ ℓ pH M) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- decoupling of the unit-ratio failures across levels, `Λ` beyond the threshold
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_drift_dec p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M, haH, hAH2, hpStar, hκc, hlabel,
        hδ₀, hℓ, hpH, hM, hb, hcapb, hin, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M, haH, hAH2, hpStar, hκc, hlabel, hδ₀,
        hℓ, hpH, hM, hb, hcapb,
        fun ρ hρ => (s21_chainDriftCoreInputs_of_moments p Ecan hρ hδ₀.le hpH hM (hin ρ hρ)).1,
        hrate, hβ, hAH,
        fun ρ hρ R hR c => (s21_chainDriftCoreInputs_of_moments p Ecan hρ hδ₀.le hpH hM
          (hin ρ hρ)).2 R hR c,
        hℓu, hpu, hΛ, hdec, htc⟩)

/-- **Theorem 1.2 for the actual metrics, with SV-21.3 reduced to two canonical-field
inputs in S15's intrinsic form**: Lemma 13.14's core inputs with locally measurable
versions of the cores (`S21ChainCoreVersionInputs`, no Borel measurability of the
cores themselves) and decoupling of the unit-ratio failures across levels
(`S21UnitWindowDecoupling`), with the rate conditions on the constants. -/
theorem s21_theorem12_actual_versions (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- Lemma 13.14's core inputs with measurable core versions (S15's intrinsic form)
          0 < δ₀ ∧ 0 < ℓ ∧ 0 < pH ∧ M < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreVersionInputs p Ecan C κc δ₀ ρ ℓ pH M) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- decoupling of the unit-ratio failures across levels, `Λ` beyond the threshold
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_components p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M, haH, hAH2, hpStar, hκc, hlabel,
        hδ₀, hℓ, hpH, hM, hb, hcapb, hin, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, haH, hAH2, hpStar, hκc.le, hlabel,
        s21_coreEnvComponents_versions p Ecan (by linarith : C / 2 < C) hκc hδ₀ hℓ hpH hM hb
          hcapb hrate hβ hAH hin (s21_unitRatioWindow_of_lambda p hQ.le hℓu hpu hΛ hdec), htc⟩)

/-- **Theorem 1.2 for the actual metrics with SV-21.3's inputs in S15's literal form**:
`S21ChainLocalFieldInputs` (the hypotheses of `S15.capped_envelope_chain_density_intrinsic`
at the chain annuli) and the unit-window decoupling, with the rate conditions. -/
theorem s21_theorem12_actual_localField (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞) (S : Type)
          (_ : TopologicalSpace S) (_ : PolishSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
          (ev : S → Space p.d → Space p.d → ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- S15's intrinsic hypotheses at the chain annuli (local field, locality, retained cores)
          0 < δ₀ ∧ 0 < ℓ ∧ 0 < pH ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainLocalFieldInputs p Ecan C κc δ₀ ρ ℓ pH M' S ev) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- decoupling of the unit-ratio failures across levels, `Λ` beyond the threshold
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_versions p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
        hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu, hpu, hΛ,
        hdec, htc⟩ := hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, s21RetainedMomentBound p pH ℓ M', haH,
        hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH, s21RetainedMomentBound_lt_top p pH ℓ hM', hb,
        hcapb, fun ρ hρ => s21_versionInputs_of_localFieldInputs p Ecan hρ hpH ev hev (hin ρ hρ),
        hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩)

end PositiveQMetric

#print axioms PositiveQMetric.s21_theorem12_actual_drift
#print axioms PositiveQMetric.s21_theorem12_actual_drift_core
#print axioms PositiveQMetric.s21_theorem12_actual_drift_dec
#print axioms PositiveQMetric.s21_theorem12_actual_moments
#print axioms PositiveQMetric.s21_theorem12_actual_versions
#print axioms PositiveQMetric.s21_theorem12_actual_localField
