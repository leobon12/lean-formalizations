import PositiveQMetric.S21.ChainBlock
import PositiveQMetric.S21.CompletionDrift

/-!
# SV-21.3: S15's intrinsic hypotheses at the annular chain from locality alone

`S21ChainLocalFieldInputs` asks for local σ-algebras with the colored Hölder block
inequality. With the annular chain cores, the σ-algebras can be taken to be the restriction
σ-algebras (field modulo constants) of the Euclidean annuli
`s21ChainNbhd c r₀ k = ann c (r_k/128) (128 d r_k)`, `r_k = r₀ 64^{-k}` — an open
neighbourhood of the core annulus `cbox(64 r_k) \ obox(r_k)` that also contains the two
spheres of radii `r_k`, `r_k/64` of the unit ratio — with the residue colouring mod `ℓ`, and
the block inequality is Lemma 2.3 (`s21_colored_block_of_annuli`) once `ℓ ≥ s21AnnularL d pH`.
What remains is locality only:

* `S21ChainAnnularLocality`: a Polish local-field representation of the normalized internal
  metric of the core annulus measurable for the field on `s21ChainNbhd` modulo constants
  (locality and Weyl scaling of the canonical metric), the same for the unit ratio (a
  Gaussian statement: difference of two sphere averages), and retained cores with a uniform
  moment;
* `s21_localFieldInputs_of_annular`: these give `S21ChainLocalFieldInputs`;
* `s21_theorem12_actual_annular`: Theorem 1.2 with `S21ChainAnnularLocality` in place of
  `S21ChainLocalFieldInputs` (and `pH > 1`, `ℓ ≥ s21AnnularL d pH`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- The open Euclidean annulus `ann c (r_k/128) (128 d r_k)` around the `k`-th core annulus. -/
def s21ChainNbhd {d : ℕ} (c : Space d) (r₀ : ℝ) (k : ℕ) : Set (Space d) :=
  HigherDimLQGMetric.ann c ((1 / 128 : ℝ) * (r₀ * 64⁻¹ ^ k)) ((128 * d : ℝ) * (r₀ * 64⁻¹ ^ k))

/-- The colour separation that Lemma 2.3 needs for the annuli `s21ChainNbhd` and exponent `pH`. -/
def s21AnnularL (d : ℕ) (pH : ℝ) : ℕ :=
  if h : 2 ≤ d ∧ 1 < pH then
    Classical.choose (s21_colored_block_of_annuli h.1 (a := (1 / 128 : ℝ)) (b := (128 * d : ℝ))
      (by norm_num) (by
        have : (2 : ℝ) ≤ d := by exact_mod_cast h.1
        linarith) h.2)
  else 0

theorem s21AnnularL_spec {d : ℕ} (hd : 2 ≤ d) {pH : ℝ} (hpH : 1 < pH) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hL : s21AnnularL d pH ≤ ℓ) (c : Space d) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (I : Finset ℕ) (cl : Fin ℓ) (G : ℕ → Distribution d → ℝ≥0∞)
    (hG : ∀ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl),
      Measurable[restrictionSigma (id : Distribution d → Distribution d) (s21ChainNbhd c r₀ i)]
        (G i)) :
    (∫⁻ ω, ∏ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl), G i ω ∂normLGFLaw d) ≤
      ∏ i ∈ I.filter (fun i => s21ModColor ℓ hℓ i = cl),
        (∫⁻ ω, (G i ω) ^ pH ∂normLGFLaw d) ^ (1 / pH) := by
  have h : 2 ≤ d ∧ 1 < pH := ⟨hd, hpH⟩
  have hspec := Classical.choose_spec (s21_colored_block_of_annuli h.1 (a := (1 / 128 : ℝ))
    (b := (128 * d : ℝ)) (by norm_num) (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast h.1
      linarith) h.2)
  have hL' : Classical.choose (s21_colored_block_of_annuli h.1 (a := (1 / 128 : ℝ))
      (b := (128 * d : ℝ)) (by norm_num) (by
        have : (2 : ℝ) ≤ d := by exact_mod_cast h.1
        linarith) h.2) ≤ ℓ := by
    have := hL
    unfold s21AnnularL at this
    rwa [dif_pos h] at this
  exact hspec ℓ hℓ hL' c r₀ hr₀ (fun k => s21ChainNbhd c r₀ k) (fun k => subset_rfl) I cl G hG

/-- **SV-21.3's chain inputs reduced to locality** (annular chain): the local field of the
normalized internal metric of the core annulus and the unit ratio are measurable for the
field on `s21ChainNbhd` modulo constants; retained cores dominate the cores with a uniform
moment of order `2(3pℓ+1)`. -/
def S21ChainAnnularLocality (p : Parameters) (E : Rule p) (C ε δ₀ ρ : ℝ) (ℓ : ℕ) (pH : ℝ)
    (M' : ℝ≥0∞) (S : Type) [TopologicalSpace S] [MeasurableSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
  ∃ (F : ℕ → Distribution p.d → S) (Yret : ℕ → Distribution p.d → ℝ≥0∞),
    (∀ k, Measurable[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (s21ChainNbhd c (ρ * R / 128) k)] (F k)) ∧
    (∀ k, ∀ᵐ g ∂normLGFLaw p.d,
      ∀ x ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
          cappedConstraint (0 : Space p.d) R,
      ∀ y ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
          cappedConstraint (0 : Space p.d) R,
        ev (F k g) x y = ENNReal.ofReal (Real.exp (-p.ξ.1 *
          sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)) *
          S15.localRho (E g).toExtMetric ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
            cappedConstraint (0 : Space p.d) R) x y) ∧
    (∀ k, ∃ X : Distribution p.d → ℝ, Measurable[restrictionSigma
      (id : Distribution p.d → Distribution p.d) (s21ChainNbhd c (ρ * R / 128) k)] X ∧
      X =ᵐ[normLGFLaw p.d] fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2) ∧
    (∀ k, ∀ᵐ g ∂normLGFLaw p.d, s21ChainCore (E g).toExtMetric
      (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
      (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≤ Yret k g) ∧
    (∀ k, ∫⁻ g, (Yret k g + ENNReal.ofReal δ₀) ^ (2 * (pH * (ℓ : ℝ) * 3 + 1))
      ∂normLGFLaw p.d ≤ M')

/-- **S15's intrinsic hypotheses from locality** (block inequality by Lemma 2.3). -/
theorem s21_localFieldInputs_of_annular (p : Parameters) (E : Rule p) {C ε δ₀ ρ pH : ℝ}
    {ℓ : ℕ} {M' : ℝ≥0∞} (hpH : 1 < pH) (hℓ : 0 < ℓ) (hL : s21AnnularL p.d pH ≤ ℓ)
    (hρ : 0 < ρ) {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (h : S21ChainAnnularLocality p E C ε δ₀ ρ ℓ pH M' S ev) :
    S21ChainLocalFieldInputs p E C ε δ₀ ρ ℓ pH M' S ev := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  intro R hR c
  obtain ⟨F, Yret, hF, hloc, hV, hdom, hmom⟩ := h R hR c
  refine ⟨fun k => restrictionSigma (id : Distribution p.d → Distribution p.d)
      (s21ChainNbhd c (ρ * R / 128) k), s21ModColor ℓ hℓ, F, Yret,
    fun i => restrictionSigma_le_ambient measurable_id _, ?_, hF, hloc, hV, hdom, hmom⟩
  intro I cl G hG
  exact s21AnnularL_spec hd2 hpH ℓ hℓ hL c (by positivity) I cl G hG

/-- **Theorem 1.2 for the actual metrics with SV-21.3's chain inputs reduced to locality**
(`S21ChainAnnularLocality`; the colored block inequality is Lemma 2.3). -/
theorem s21_theorem12_actual_annular (p : Parameters) (hQ : 0 < Q p)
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
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_localField p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
        hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu,
        hpu, hΛ, hdec, htc⟩ := hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH,
        hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, by linarith, hM', hb, hcapb, hev,
        fun ρ hρ => s21_localFieldInputs_of_annular p Ecan hpH hℓ hLℓ hρ ev (hin ρ hρ),
        hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩)

end PositiveQMetric

#print axioms PositiveQMetric.s21AnnularL_spec
#print axioms PositiveQMetric.s21_localFieldInputs_of_annular
#print axioms PositiveQMetric.s21_theorem12_actual_annular
