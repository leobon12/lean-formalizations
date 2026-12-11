import PositiveQMetric.Interfaces.I15Close
import PositiveQMetric.Interfaces.I15Dense
import PositiveQMetric.S21.LscCode
import PositiveQMetric.S21.LocalTemplates

/-!
# I15 from PR-SV-21's landed chain (Theorem 13.46 for the actual assignments)

PR-SV-21 proves Theorem 1.2 (`Assembly.Theorem12Statement`) from the other interfaces and, for I15,
from per-template data. Its completion theorems `s21_theorem12_actual_*` (S21/LscCode.lean,
UnitDecouple.lean, UnitLocal.lean, ChainAnnular.lean, CompletionDrift.lean, CompletionCanonical.lean)
each conclude the whole of Theorem 1.2, so they cannot be used for the field `strongRigidity` alone.
This file isolates the I15 part.

* `I15S21Sublevel`, `I15S21SublevelD3`, …, `I15S21Components`: the per-template data of PR-SV-21's
  completions, **verbatim** (generated from the hypotheses `hparts` of `s21_theorem12_actual_sublevel`,
  `…_sublevel_d3`, `…_annularMetric_d3`, `…_annularMetric`, `…_annular`, `…_localField`, `…_versions`,
  `…_components`).
* `i15S21_*_of_*`: PR-SV-21's level-to-level reductions, verbatim. The lemmas are
  `s21_chainAnnularMetricLocality_of_sublevel`, `s21_unitWindowDecoupling_d3`,
  `s21_chainAnnularLocality_of_metric`, `s21_localFieldInputs_of_annular`,
  `s21_versionInputs_of_localFieldInputs`, `s21_coreEnvComponents_versions` and
  `s21_unitRatioWindow_of_lambda`; at the bottom, `s21_suppressionData_actual_canonical` gives
  SV-21.18's suppression data.
* `i15_pair_s21`: Theorem 13.46 for one pair. It takes the field-local templates of SV-21.8
  (`s21LocalTemplateEvent`, localization `s21_local_template_localization`) and the suppression data
  above, through `s21_competitor_eq_const_mul`.
* `i15_holds_s21`, `i15_holds_s21_sublevel`, `i15_holds_s21_sublevel_d3`: interface I15 with the canonical
  inputs of `I15Close.lean` and the §21 data at the chosen level.

Every label input here is E-24's dense form (ruling Q26).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level Sublevel: all `d`: `S21LocalSublevelInput` (canonical, separate) with retained core moments `S21ChainCoreMoments` and the unit-window decoupling `S21UnitWindowDecoupling`. Verbatim the per-template conclusion of `s21_theorem12_actual_sublevel`'s hypothesis `hparts`. -/
def I15S21Sublevel (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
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
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level SublevelD3: `d ≤ 3`: as `I15S21Sublevel`, with the unit-window decoupling replaced by the colour-separation constraint (decoupling proved for `d ≤ 3`). Verbatim the per-template conclusion of `s21_theorem12_actual_sublevel_d3`'s hypothesis `hparts`. -/
def I15S21SublevelD3 (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- unit-ratio window: colour separation `s21UnitL` (decoupling proved for `d ≤ 3`)
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level AnnularMetricD3: `d ≤ 3`, SV-21.3 through `S21ChainAnnularMetricLocality`. Verbatim the per-template conclusion of `s21_theorem12_actual_annularMetric_d3`'s hypothesis `hparts`. -/
def I15S21AnnularMetricD3 (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞) (S : Type)
          (_ : TopologicalSpace S) (_ : PolishSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
          (ev : S → Space p.d → Space p.d → ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainAnnularMetricLocality p Ecan C κc δ₀ ρ ℓ pH M' S ev) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- unit-ratio window: colour separation `s21UnitL` (decoupling proved for `d ≤ 3`)
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level AnnularMetric: SV-21.3 through `S21ChainAnnularMetricLocality` and the unit-window decoupling. Verbatim the per-template conclusion of `s21_theorem12_actual_annularMetric`'s hypothesis `hparts`. -/
def I15S21AnnularMetric (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞) (S : Type)
          (_ : TopologicalSpace S) (_ : PolishSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
          (ev : S → Space p.d → Space p.d → ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainAnnularMetricLocality p Ecan C κc δ₀ ρ ℓ pH M' S ev) ∧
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
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level Annular: SV-21.3 through `S21ChainAnnularLocality`. Verbatim the per-template conclusion of `s21_theorem12_actual_annular`'s hypothesis `hparts`. -/
def I15S21Annular (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞) (S : Type)
          (_ : TopologicalSpace S) (_ : PolishSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
          (ev : S → Space p.d → Space p.d → ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores and unit ratios, retained cores (block inequality: Lemma 2.3)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainAnnularLocality p Ecan C κc δ₀ ρ ℓ pH M' S ev) ∧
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
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level LocalField: SV-21.3 through `S21ChainLocalFieldInputs` (S15's intrinsic hypotheses). Verbatim the per-template conclusion of `s21_theorem12_actual_localField`'s hypothesis `hparts`. -/
def I15S21LocalField (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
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
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level Versions: SV-21.3 through measurable core versions `S21ChainCoreVersionInputs`. Verbatim the per-template conclusion of `s21_theorem12_actual_versions`'s hypothesis `hparts`. -/
def I15S21Versions (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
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
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- PR-SV-21's data for one positive-probability field-local template at an optimal constant `C`,
level Components: SV-21.3 through `S21CoreEnvComponents`. Verbatim the per-template conclusion of `s21_theorem12_actual_components`'s hypothesis `hparts`. -/
def I15S21Components (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ aH AH pStar κc : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 ≤ κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          S21CoreEnvComponents (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
            (fun R g => s21Unit p R 0 g) C (C / 2) κc AH ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-! ### PR-SV-21's level-to-level reductions -/

theorem i15S21_annularMetric_of_sublevel {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ}
    (hsub : S21LocalSublevelInput p Ecan) (h : I15S21Sublevel p Ecan Dcomp C) :
    I15S21AnnularMetric p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S21LscCode, inferInstance,
    inferInstance, inferInstance, inferInstance, fun s x y => s21LscEval s (x, y), haH, hAH2,
    hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, s21_lscCode_ev_lsc p.d,
    fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ),
    hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩

theorem i15S21_annularMetricD3_of_sublevelD3 {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ}
    (hsub : S21LocalSublevelInput p Ecan) (h : I15S21SublevelD3 p Ecan Dcomp C) :
    I15S21AnnularMetricD3 p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S21LscCode, inferInstance,
    inferInstance, inferInstance, inferInstance, fun s x y => s21LscEval s (x, y), haH, hAH2,
    hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, s21_lscCode_ev_lsc p.d,
    fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ),
    hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, htc⟩

theorem i15S21_annularMetric_of_d3 {p : Parameters} (hd3 : p.d ≤ 3) {Ecan Dcomp : Rule p} {C : ℝ}
    (h : I15S21AnnularMetricD3 p Ecan Dcomp C) : I15S21AnnularMetric p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
    hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu,
    hpu, hLu, hΛ, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH,
    hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin,
    hrate, hβ, hAH, hℓu, by linarith, hΛ,
    s21_unitWindowDecoupling_d3 p hd3 ((s21UnitLambda_pos p ℓu pu).trans_le hΛ) hpu ℓu hℓu hLu,
    htc⟩

theorem i15S21_annular_of_annularMetric {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ}
    (h : I15S21AnnularMetric p Ecan Dcomp C) : I15S21Annular p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
    hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu,
    hpu, hΛ, hdec, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH,
    hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev,
    fun ρ hρ => s21_chainAnnularLocality_of_metric p Ecan hρ ev (hin ρ hρ),
    hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩

theorem i15S21_localField_of_annular {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ}
    (h : I15S21Annular p Ecan Dcomp C) : I15S21LocalField p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
    hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu,
    hpu, hΛ, hdec, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH,
    hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, by linarith, hM', hb, hcapb, hev,
    fun ρ hρ => s21_localFieldInputs_of_annular p Ecan hpH hℓ hLℓ hρ ev (hin ρ hρ),
    hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩

theorem i15S21_versions_of_localField {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ}
    (h : I15S21LocalField p Ecan Dcomp C) : I15S21Versions p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
    hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu, hpu, hΛ,
    hdec, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, s21RetainedMomentBound p pH ℓ M', haH,
    hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH, s21RetainedMomentBound_lt_top p pH ℓ hM', hb,
    hcapb, fun ρ hρ => s21_versionInputs_of_localFieldInputs p Ecan hρ hpH ev hev (hin ρ hρ),
    hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩

theorem i15S21_components_of_versions {p : Parameters} (hQ : 0 ≤ Q p) {Ecan Dcomp : Rule p}
    {C : ℝ} (hC : 0 < C) (h : I15S21Versions p Ecan Dcomp C) :
    I15S21Components p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M, haH, hAH2, hpStar, hκc, hlabel,
    hδ₀, hℓ, hpH, hM, hb, hcapb, hin, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, haH, hAH2, hpStar, hκc.le, hlabel,
    s21_coreEnvComponents_versions p Ecan (by linarith : C / 2 < C) hκc hδ₀ hℓ hpH hM hb
      hcapb hrate hβ hAH hin (s21_unitRatioWindow_of_lambda p hQ hℓu hpu hΛ hdec), htc⟩

/-- **SV-21.18's suppression data from the components-level data** (PR-SV-21's
`s21_theorem12_actual_components` step: SV-21.3's site and canonical densities from the core
environment, then `s21_suppressionData_actual_canonical`). -/
theorem i15S21_suppressionData_of_components (p : Parameters) {Ecan Dcomp : Rule p}
    (hEs : Strong p Ecan) (hDs : Strong p Dcomp) {C : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hopt : ∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
      {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) < (Ecan g).toExtMetric (x, y)})
    (h : I15S21Components p Ecan Dcomp C) :
    S21SuppressionData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C := by
  obtain ⟨aH, AH, pStar, κc, haH, hAH2, hpStar, hκc, hlabel, hcomps, htc⟩ := h
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  have hsite := s21_siteChainDensity_of_coreEnv (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
    (s21Unit p) (fun R g => s21Unit p R 0 g) hC (by linarith : C / 2 < C) hκc
    (s21_ae_continuous_val p Ecan hEs) (fun r hr z g => s21Unit_pos p hr z g)
    (s21_coreEnvDensity_of_components _ _ _ _ hcomps)
  exact s21_suppressionData_actual_canonical p Dcomp Ecan hDs hEs hC haH hAH2 hpStar hκc
    (by norm_num : (1 : ℝ) < 64) hcomp hopt hlabel (s21_canonical_density_of_sites _ _ _ _ hsite)
    htc

/-- The components-level data from the sharpest data, all `d` (given the canonical sublevel input). -/
theorem i15S21_components_of_sublevel {p : Parameters} (hQ : 0 ≤ Q p) {Ecan Dcomp : Rule p}
    {C : ℝ} (hC : 0 < C) (hsub : S21LocalSublevelInput p Ecan)
    (h : I15S21Sublevel p Ecan Dcomp C) : I15S21Components p Ecan Dcomp C :=
  i15S21_components_of_versions hQ hC (i15S21_versions_of_localField (i15S21_localField_of_annular
    (i15S21_annular_of_annularMetric (i15S21_annularMetric_of_sublevel hsub h))))

/-- The components-level data from the sharpest data for `d ≤ 3` (no unit-window decoupling). -/
theorem i15S21_components_of_sublevelD3 {p : Parameters} (hQ : 0 ≤ Q p) (hd3 : p.d ≤ 3)
    {Ecan Dcomp : Rule p} {C : ℝ} (hC : 0 < C) (hsub : S21LocalSublevelInput p Ecan)
    (h : I15S21SublevelD3 p Ecan Dcomp C) : I15S21Components p Ecan Dcomp C :=
  i15S21_components_of_versions hQ hC (i15S21_versions_of_localField (i15S21_localField_of_annular
    (i15S21_annular_of_annularMetric
      (i15S21_annularMetric_of_d3 hd3 (i15S21_annularMetricD3_of_sublevelD3 hsub h)))))

/-! ### Theorem 13.46 from PR-SV-21's data -/

/-- The field-local templates of SV-21.8 (PR-SV-21's `s21LocalTemplateEvent`). -/
abbrev i15S21Template (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) :=
  s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
    (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C

/-- **Theorem 13.46 for one pair from PR-SV-21's components-level data.** -/
theorem i15_pair_s21 (p : Parameters) (Ecan Dcomp : Rule p) (hCan : Canonical p Ecan)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) (hcan : I15CanonicalInputs p Ecan)
    (hdata : ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        I15S21Components p Ecan Dcomp C) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᵐ g ∂i15Law p, ∀ x y, Dcomp g (x, y) = ENNReal.ofReal c * Ecan g (x, y)) ∧
      WeylEquivalent Dcomp Ecan c := by
  obtain ⟨⟨cE, U, K₁, K₂, hcE, hU, hK₁, hK₂, hQuant, hDense⟩, hrat⟩ := hcan
  have hupper := s21_upperComparison_of_S14 p Ecan Dcomp hCan hE hD cE hcE U K₁ K₂
    hU hK₁ hK₂ hQuant hDense
  exact s21_competitor_eq_const_mul p Ecan Dcomp hE.2.1 hD.2.1 hupper
    (fun C τ => i15S21Template p Ecan Dcomp C τ)
    (fun C hC _ _ => s21_local_template_localization p Dcomp Ecan hD hE hrat hC)
    (fun C hC hcomp hopt τ hτ => i15S21_suppressionData_of_components p hE hD hC hcomp hopt
      (hdata C ⟨hC, hcomp, hopt⟩ τ hτ))

/-- The per-canonical-rule inputs of `i15_holds_s21`: Corollary 13.9's density comparison at the
power profile (the only canonical input of `I15Close.lean` left) and, against every strong
competitor, PR-SV-21's components-level data for every positive-probability field-local template at
every optimal constant. -/
def I15S21Inputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          I15S21Components p Ecan Dcomp C

/-- `I15S21Inputs` at PR-SV-21's sharpest level, all `d`: SV-21.3 through the canonical sublevel
measurability and the retained core moments, plus the unit-window decoupling. -/
def I15S21SublevelInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          I15S21Sublevel p Ecan Dcomp C

/-- `I15S21Inputs` at PR-SV-21's sharpest level for `d ≤ 3` (unit-window decoupling proved). -/
def I15S21SublevelD3Inputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          I15S21SublevelD3 p Ecan Dcomp C

/-- **Interface I15 (Theorem 13.46) from PR-SV-21's results**, with any provider `hrat` of
Proposition 12.7's rational density for canonical rules. Inputs: I13 (unique median), `hrat`, and
`I15S21Inputs`. The crossing quantiles of Corollary 13.9 are proved
(`i15_crossingQuantiles_power`). -/
theorem i15_holds_s21_of (p : Parameters) (hI13 : ReferenceLawStatement p)
    (hrat : ∀ Ecan : Rule p, Canonical p Ecan → I15RationalDensityInput p Ecan)
    (hin : I15S21Inputs p) : StrongRigidityStatement p := by
  intro Ecan hCan hE hNE Dcomp hD
  obtain ⟨hdense, hdata⟩ := hin Ecan hCan hE hNE
  obtain ⟨U, K₁, K₂, hU, hK₁, hK₂, hquant⟩ := i15_crossingQuantiles_power p Ecan hE
  have hcan : I15CanonicalInputs p Ecan :=
    ⟨⟨i15PowerProfile p, U, K₁, K₂, fun r hr => i15PowerProfile_pos p hr, hU, hK₁, hK₂, hquant,
      hdense⟩, hrat Ecan hCan⟩
  obtain ⟨c, hc, hbase, hweyl⟩ := i15_pair_s21 p Ecan Dcomp hCan hE hD hcan (hdata Dcomp hD)
  refine ⟨⟨c, hc, hweyl⟩, fun hND => ?_⟩
  have hlaw := hI13 Ecan hCan hE.2.1 hE.2.2
  have h1 := s21_scalar_eq_one_of_normalized p Ecan Dcomp hlaw hNE hND hc hbase
  subst h1
  intro Ω _ P _ h hh
  exact hweyl P h hh

/-- **Interface I15 from PR-SV-21's results**, SV-11.16 from IF-09's enhanced limit. -/
theorem i15_holds_s21 (p : Parameters) (hI13 : ReferenceLawStatement p)
    (hEnh : I09EnhancedLimitInput p) (hin : I15S21Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_of p hI13 (fun _ hCan => i15_rationalDensity_of_enhanced p hEnh hCan) hin

/-- `I15S21Inputs` from the sharpest data, all `d`. -/
theorem i15S21Inputs_of_sublevel {p : Parameters} (hin : I15S21SublevelInputs p) :
    I15S21Inputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := hin Ecan hCan hE hNE
  exact ⟨hdense, fun Dcomp hD C hopt τ hτ =>
    i15S21_components_of_sublevel hE.1.le hopt.1 hsub (hdata Dcomp hD C hopt τ hτ)⟩

/-- `I15S21Inputs` from the sharpest data, `d ≤ 3`. -/
theorem i15S21Inputs_of_sublevelD3 {p : Parameters} (hd3 : p.d ≤ 3)
    (hin : I15S21SublevelD3Inputs p) : I15S21Inputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := hin Ecan hCan hE hNE
  exact ⟨hdense, fun Dcomp hD C hopt τ hτ =>
    i15S21_components_of_sublevelD3 hE.1.le hd3 hopt.1 hsub (hdata Dcomp hD C hopt τ hτ)⟩

/-- **Interface I15 from PR-SV-21's sharpest data, all `d`.** -/
theorem i15_holds_s21_sublevel (p : Parameters) (hI13 : ReferenceLawStatement p)
    (hEnh : I09EnhancedLimitInput p) (hin : I15S21SublevelInputs p) :
    StrongRigidityStatement p :=
  i15_holds_s21 p hI13 hEnh (i15S21Inputs_of_sublevel hin)

/-- **Interface I15 from PR-SV-21's sharpest data, `d ≤ 3`.** -/
theorem i15_holds_s21_sublevel_d3 (p : Parameters) (hd3 : p.d ≤ 3)
    (hI13 : ReferenceLawStatement p) (hEnh : I09EnhancedLimitInput p)
    (hin : I15S21SublevelD3Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21 p hI13 hEnh (i15S21Inputs_of_sublevelD3 hd3 hin)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15S21_suppressionData_of_components
#print axioms PositiveQMetric.Interfaces.i15S21_components_of_sublevel
#print axioms PositiveQMetric.Interfaces.i15S21_components_of_sublevelD3
#print axioms PositiveQMetric.Interfaces.i15_pair_s21
#print axioms PositiveQMetric.Interfaces.i15_holds_s21_of
#print axioms PositiveQMetric.Interfaces.i15_holds_s21
#print axioms PositiveQMetric.Interfaces.i15_holds_s21_sublevel
#print axioms PositiveQMetric.Interfaces.i15_holds_s21_sublevel_d3
