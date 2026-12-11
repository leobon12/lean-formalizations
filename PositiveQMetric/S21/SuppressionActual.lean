import PositiveQMetric.S21.WitnessScale
import PositiveQMetric.S21.Completion

/-!
# SV-21.18/.20 with Lemma 13.44 proved for the actual unit

`S21SuppressionData` (SV-21.18's data) splits into Lemma 13.44's uniform
capped-witness probability (SV-21.5) and the transfer/count part
(SV-21.6/.9/.13/.17), here `S21TransferCountData`. The first part is now
proved (`s21_uniform_capped_witness_actual`) for the competitor and canonical
assignment under the canonical law, at the centre `0`, radius `1` and actual
unit `s_1(0)`, from

* SV-18's named input `E24DenseLabelConcentrationInput` (Lemma 2.9 applied to
  the local labels), and
* SV-21.3's good-time span envelope `S21GoodTimeSpanEnvelope`.

`s21_theorem12_actual` is the Theorem 1.2 assembly with these inputs and the
transfer/count part per positive-probability local template.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- SV-21.18's data without Lemma 13.44: the SV-21.6/.9 transfer of the
near-maximal witness event to the output event, menu and bin cardinalities,
and the SV-21.13/.17 weighted count and moment (same clauses as
`S21SuppressionData`). -/
def S21TransferCountData {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric (Space d)) (C : ℝ) (z : Space d) (R AH pStar : ℝ) (s : Ω → ℝ) :
    Prop :=
  ∃ (ι β : Type) (menu : ℝ → Finset ι)
    (bins : ℝ → Finset β) (event bad : ℝ → Set Ω) (A : ℝ → ι → β → ℕ → Ω → ℝ)
    (q : ℝ → β → ℝ) (r k a : ℕ) (εMax γ v₀ cCount CM CB Cmoment Ecost : ℝ),
    0 < εMax ∧ 0 ≤ γ ∧ 0 < v₀ ∧ 0 < cCount ∧ 0 ≤ CM ∧ 0 ≤ CB ∧ 0 ≤ Cmoment ∧
    Ecost < γ * (r : ℝ) ∧
    (∀ ε ∈ Ioo 0 εMax, ((menu ε).card : ℝ) ≤ CM * ε ^ (-Ecost)) ∧
    (∀ ε ∈ Ioo 0 εMax, ((bins ε).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ a) ∧
    (∀ ε ∈ Ioo 0 εMax, ∀ b ∈ bins ε, 0 ≤ q ε b) ∧
    (∀ ε ∈ Ioo 0 εMax, ∀ e ∈ menu ε, ∀ b ∈ bins ε,
      ∀ m ∈ Finset.Icc r k, ∀ ω, 0 ≤ A ε e b m ω) ∧
    (∀ ε ∈ Ioo 0 εMax, ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧
      {ω | CappedWitness (D ω) (E ω) z R u (s ω) AH} ⊆ bad ε ∪ event ε) ∧
    (∀ ε ∈ Ioo 0 εMax, P.real (bad ε) ≤ pStar / 4) ∧
    (∀ ε ∈ Ioo 0 εMax, S21WeightedOutputCount (event ε) (menu ε) (bins ε)
      (A ε) (q ε) r k cCount (v₀ / (Real.log ε⁻¹) ^ 2)) ∧
    (∀ ε ∈ Ioo 0 εMax,
      S21OutputMoment P (menu ε) (bins ε) (A ε) (q ε) r k Cmoment ε γ)

theorem s21_suppressionData_of_parts {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} {z : Space d} {R AH pStar : ℝ} {s : Ω → ℝ}
    (hp : 0 < pStar)
    (huni : ∀ c : ℝ, C / 2 ≤ c → c < C → ENNReal.ofReal pStar ≤
      P {ω | CappedWitness (D ω) (E ω) z R c (s ω) AH})
    (htc : S21TransferCountData P D E C z R AH pStar s) :
    S21SuppressionData P D E C := by
  obtain ⟨ι, β, menu, bins, event, bad, A, q, r, k, a, εMax, γ, v₀, cCount, CM, CB, Cmoment,
    Ecost, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := htc
  exact ⟨z, R, AH, pStar, s, ι, β, menu, bins, event, bad, A, q, r, k, a, εMax, γ, v₀, cCount,
    CM, CB, Cmoment, Ecost, hp, huni, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16⟩

/-- **SV-21.18's data for the actual assignments**, with SV-21.5 proved. -/
theorem s21_suppressionData_actual (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) {C aH AH pStar : ℝ} (hC : 0 < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hpStar : 0 < pStar)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hopt : ∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
      {g | ∃ x y, ENNReal.ofReal c * (D g).toExtMetric (x, y) < (E g).toExtMetric (x, y)})
    (hlabel : E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) (s21Unit p) C aH AH pStar)
    (hspanI : S21GoodTimeSpanEnvelope (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) (s21Unit p) C AH)
    (htc : S21TransferCountData (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    S21SuppressionData (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) C :=
  s21_suppressionData_of_parts _ _ _ hpStar
    (s21_uniform_capped_witness_actual p D E hD hE hC haH hAH2 hcomp hopt hlabel hspanI) htc

/-- **SV-21.20 (Theorem 1.2) with SV-21.5 proved**: as
`s21_theorem12_of_local_templates`, with `hsupp` replaced by its remaining
parts — SV-18's label input, SV-21.3's envelope and the SV-21.6/.9/.13/.17
transfer/count data — for each positive-probability field-local template. -/
theorem s21_theorem12_actual (p : Parameters) (hQ : 0 < Q p)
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
        ∃ aH AH pStar : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          S21GoodTimeSpanEnvelope (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C AH ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_of_local_templates p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, haH, hAH2, hpStar, hlabel, hspanI, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact s21_suppressionData_actual p Dcomp Ecan hDs hEs hC haH hAH2 hpStar hcomp hopt
        hlabel hspanI htc)

end PositiveQMetric

#print axioms PositiveQMetric.s21_suppressionData_of_parts
#print axioms PositiveQMetric.s21_suppressionData_actual
#print axioms PositiveQMetric.s21_theorem12_actual
