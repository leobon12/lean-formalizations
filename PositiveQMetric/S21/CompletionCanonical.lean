import PositiveQMetric.S21.SuppressionActual
import PositiveQMetric.S21.CentralWitness
import PositiveQMetric.S21.CanonicalGrid
import PositiveQMetric.S21.CoreChain
import PositiveQMetric.S12.WeightedTopology
import PositiveQMetric.S13.Lemma13_1

/-!
# SV-21.18/.20 with SV-21.3 reduced to the canonical slack density

As `SuppressionActual.lean`, with Lemma 13.44 supplied by
`s21_uniform_capped_witness_actual_canonical`: the competitor-dependent span
envelope `S21GoodTimeSpanEnvelope` is replaced by the canonical density
`S21CanonicalSlackDensity` (the drift statement of Lemma 13.14 at the coefficient
`q = κ/(C/2 + κ)` for the canonical connector cores, a property of the canonical
metric alone; SV-21.3's competitor adaptation is proved in `GoodTimeSlack.lean`,
`CanonicalEnvelope.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **SV-21.18's data for the actual assignments**, SV-21.3 via the canonical density. -/
theorem s21_suppressionData_actual_canonical (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) {C aH AH pStar κc outerRatio : ℝ} (hC : 0 < C) (haH : 0 < aH)
    (hAH2 : 2 * aH ≤ AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hopt : ∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
      {g | ∃ x y, ENNReal.ofReal c * (D g).toExtMetric (x, y) < (E g).toExtMetric (x, y)})
    (hlabel : E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) (s21Unit p) C aH AH pStar)
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (E g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C (C / 2) κc outerRatio AH)
    (htc : S21TransferCountData (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    S21SuppressionData (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) C :=
  s21_suppressionData_of_parts _ _ _ hpStar
    (fun c hc1 hc2 => s21_uniform_capped_witness_actual_canonical p D E hD hE hC haH hAH2 hκc
      hratio hcomp hopt hlabel hcan c hc1 hc2 1 one_pos) htc

/-- **SV-21.20 (Theorem 1.2)** with SV-21.5 proved and SV-21.3 reduced to the
canonical slack density: per positive-probability field-local template, the
remaining hypotheses are SV-18's label input, the canonical density and the
SV-21.6/.9/.13/.17 transfer/count data. -/
theorem s21_theorem12_actual_canonical (p : Parameters) (hQ : 0 < Q p)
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
        ∃ aH AH pStar κc outerRatio : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 ≤ κc ∧
          1 < outerRatio ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
            (fun R g => s21Unit p R 0 g) C (C / 2) κc outerRatio AH ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_of_local_templates p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, outerRatio, haH, hAH2, hpStar, hκc, hratio, hlabel, hcanD, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact s21_suppressionData_actual_canonical p Dcomp Ecan hDs hEs hC haH hAH2 hpStar hκc
        hratio hcomp hopt hlabel hcanD htc)

/-- **SV-21.20 (Theorem 1.2)**, SV-21.3 reduced to the **per-centre** canonical
density `S21SiteChainDensity` (single-chain drift of Lemma 13.14), via the
finite-grid union bound `s21_canonical_density_of_sites`: per positive-probability field-local template, the
remaining hypotheses are SV-18's label input, the canonical density and the
SV-21.6/.9/.13/.17 transfer/count data. -/
theorem s21_theorem12_actual_sites (p : Parameters) (hQ : 0 < Q p)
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
        ∃ aH AH pStar κc outerRatio : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 ≤ κc ∧
          1 < outerRatio ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          S21SiteChainDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
            (fun R g => s21Unit p R 0 g) C (C / 2) κc outerRatio AH ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_of_local_templates p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, outerRatio, haH, hAH2, hpStar, hκc, hratio, hlabel, hcanD, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact s21_suppressionData_actual_canonical p Dcomp Ecan hDs hEs hC haH hAH2 hpStar hκc
        hratio hcomp hopt hlabel (s21_canonical_density_of_sites _ _ _ _ hcanD) htc)

/-- Almost surely the canonical (strong) metric's identity map to Euclidean space is
continuous (Lemma 13.1's bounded metric sets, `sv12_continuous_val`). -/
theorem s21_ae_continuous_val (p : Parameters) (E : Rule p) (hE : Strong p E) :
    ∀ᵐ g ∂normLGFLaw p.d, Continuous (E g).toExtMetric.val := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hgeom := (S13.lemma13_1 p E hE.2.1 hE.1 hE.2.2 (normLGFLaw p.d) id hnorm).1
  filter_upwards [hgeom] with g hg
  apply sv12_continuous_val
  intro x R hR
  apply hg.2.1
  refine ⟨R + R, ENNReal.add_lt_top.mpr ⟨hR, hR⟩, fun y hy y' hy' => ?_⟩
  have hy1 : (E g).toExtMetric (x, y) ≤ R := hy
  have hy2 : (E g).toExtMetric (x, y') ≤ R := hy'
  change (E g).toExtMetric (y, y') ≤ R + R
  calc (E g).toExtMetric (y, y') ≤ (E g).toExtMetric (y, x) + (E g).toExtMetric (x, y') :=
        (E g).toExtMetric.triangle y x y'
    _ = (E g).toExtMetric (x, y) + (E g).toExtMetric (x, y') := by
        rw [(E g).toExtMetric.comm y x]
    _ ≤ R + R := add_le_add hy1 hy2

theorem s21Unit_pos (p : Parameters) {R : ℝ} (hR : 0 < R) (z : Space p.d) (h : Distribution p.d) :
    0 < s21Unit p R z h :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hR.ne') _) (Real.exp_pos _)

/-- **SV-21.20 (Theorem 1.2)** with SV-21.3 reduced to the two numerical component
densities of the 64-adic core chain (`S21CoreEnvComponents`: S15's drift density
of the core envelope, the outputs of `s21_coreEnv_drift_density`, and the window
density of finiteness/terminal/unit-ratio conditions); all other SV-21.3 steps —
competitor adaptation, S15 core bridge, site and grid unions, chain counting —
are proved. -/
theorem s21_theorem12_actual_components (p : Parameters) (hQ : 0 < Q p)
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
        ∃ aH AH pStar κc : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 ≤ κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          S21CoreEnvComponents (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
            (fun R g => s21Unit p R 0 g) C (C / 2) κc AH ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_of_local_templates p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, haH, hAH2, hpStar, hκc, hlabel, hcomps, htc⟩ :=
        hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
      have := (s21_normLGFLaw_isLGFPlusCont hd2).1
      have hsite := s21_siteChainDensity_of_coreEnv (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
        (s21Unit p) (fun R g => s21Unit p R 0 g) hC (by linarith : C / 2 < C) hκc
        (s21_ae_continuous_val p Ecan hEs) (fun r hr z g => s21Unit_pos p hr z g)
        (s21_coreEnvDensity_of_components _ _ _ _ hcomps)
      exact s21_suppressionData_actual_canonical p Dcomp Ecan hDs hEs hC haH hAH2 hpStar hκc
        (by norm_num : (1 : ℝ) < 64) hcomp hopt hlabel (s21_canonical_density_of_sites _ _ _ _ hsite)
        htc)

end PositiveQMetric

#print axioms PositiveQMetric.s21_suppressionData_actual_canonical
#print axioms PositiveQMetric.s21_theorem12_actual_canonical
#print axioms PositiveQMetric.s21_theorem12_actual_sites
#print axioms PositiveQMetric.s21_ae_continuous_val
#print axioms PositiveQMetric.s21_theorem12_actual_components
