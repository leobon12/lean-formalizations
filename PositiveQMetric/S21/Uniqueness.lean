import PositiveQMetric.S21.OptimalStrong
import PositiveQMetric.S21.ScalarConclusion
import PositiveQMetric.S21.Suppression
import PositiveQMetric.S01.Scaling
import PositiveQMetric.S14.B_Scaling
import PositiveQMetric.S14.B_ProfileComparison
import PositiveQMetric.S18.Constrained
import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S21.Localization

/-!
# SV-21.19: Theorem 13.46 — all strong assignments are scalar multiples

Theorem 13.46, paper pp. 96–98, text lines 5041–5143, and its use in (1.9).
Steps of the proof formalized here:

1. SV-21.4 (`s21_optimal_upper_constant_strong`): the optimal one-sided
   constant `C > 0`, attained, with positive-probability failure below it.
2. SV-21.8 → SV-21.18 → equality: the strict discrepancies at canonical-finite
   pairs are covered by a countable family of local templates
   (`S21DiscrepancyLocalization`, the conclusion of SV-21.8); each template is
   null (SV-21.18, via `s21_suppression_contradiction` applied to the data
   `S21SuppressionData` produced by SV-21.5/.6/.9/.13/.17); hence
   `E = C D` on all pairs, almost surely (`s21_ae_equality_of_null_templates`).
3. `D = C⁻¹ E`, transported to every probability space carrying a normalized
   field (law transfer), then extended on one event to every continuous Weyl
   perturbation (`s21_weylEquivalent_of_base`).
4. Median normalization fixes the scalar (`s21_scalar_eq_one_of_normalized`),
   using the unique median of the canonical reference variable (Lemma 13.34).

The main export `s21_strongRigidity` proves the frozen interface statement
`Assembly.StrongRigidityStatement p` (I15). Its hypotheses are: the
interface statement of Lemma 13.34 (`Assembly.ReferenceLawStatement`, I13);
the comparison of Corollary 13.9 (SV-14.21; dischargeable through the landed
`S14.canonical_le_strong`, see `s21_upperComparison_of_S14`); and the two
SV-21-internal conclusions `hloc` (SV-21.8) and `hsupp` (SV-21.5/.6/.9/.13/.17
for each positive-probability template), which this packet has **not** proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-21.8 conclusion** (countable localization of strict discrepancies).
At the optimal constant `C`, almost surely every strict discrepancy
`E(x,y) < C D(x,y)` at a pair with `E(x,y) < ∞` — including pairs with
`D(x,y) = ∞` — lies in one of the countably many coded local template events
`tmpl τ` (fixed rational annular configurations with local endpoint and exit
tests and a low-ratio protected mark). -/
def S21DiscrepancyLocalization {X Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D E : Ω → ExtMetric X) (C : ℝ) (tmpl : T → Set Ω) : Prop :=
  ∀ᵐ ω ∂μ, ∀ x y, E ω (x, y) ≠ ⊤ → E ω (x, y) < ENNReal.ofReal C * D ω (x, y) →
    ∃ τ, ω ∈ tmpl τ

/-- The data consumed by SV-21.18 at the optimal constant `C`: the uniform
capped-witness probability of Lemma 13.44 (SV-21.5), the near-maximal
threshold transfer to endpoint problems (SV-21.6/.9) with one common failure
`≤ p_*/4`, polynomial menu and logarithmic bin cardinalities, the pointwise
weighted output count (SV-21.13) and the Gaussian moments (SV-21.17), with the
exponent order `2K₀(B₀+1) < γ⌈κ₁k⌉`. The witness event is the literal
`CappedWitness` predicate at a fixed macro center and radius. -/
def S21SuppressionData {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric (Space d)) (C : ℝ) : Prop :=
  ∃ (z : Space d) (R AH pStar : ℝ) (s : Ω → ℝ) (ι β : Type) (menu : ℝ → Finset ι)
    (bins : ℝ → Finset β) (event bad : ℝ → Set Ω) (A : ℝ → ι → β → ℕ → Ω → ℝ)
    (q : ℝ → β → ℝ) (r k a : ℕ) (εMax γ v₀ cCount CM CB Cmoment Ecost : ℝ),
    0 < pStar ∧
    (∀ c : ℝ, C / 2 ≤ c → c < C → ENNReal.ofReal pStar ≤
      P {ω | CappedWitness (D ω) (E ω) z R c (s ω) AH}) ∧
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

/-- **SV-21.18** in packaged form: the suppression data are contradictory. -/
theorem s21_suppressionData_false {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D E : Ω → ExtMetric (Space d)) (C : ℝ)
    (hdata : S21SuppressionData P D E C) : False := by
  obtain ⟨z, R, AH, pStar, s, ι, β, menu, bins, event, bad, A, q, r, k, a,
    εMax, γ, v₀, cCount, CM, CB, Cmoment, Ecost, hp, huni, hεM, hγ, hv₀, hc, hCM, hCB,
    hCm, hdec, hmenu, hbins, hq, hA, htr, hbad, hpoint, hmom⟩ := hdata
  exact s21_suppression_contradiction P
    (fun c => {ω | CappedWitness (D ω) (E ω) z R c (s ω) AH}) hp huni menu bins event bad
    A q r k a hεM hγ hv₀ hc hCM hCB hCm hdec hmenu hbins hq hA htr hbad hpoint hmom

/-- SV-21.19, first paragraph: null templates and the localization of
SV-21.8 give `E = C D` on **all** pairs on one almost-sure event, without an
uncountable intersection of pairwise null sets. -/
theorem s21_ae_equality_of_null_templates {X Ω T : Type*} [MeasurableSpace Ω]
    [Countable T] (μ : Measure Ω) (D E : Ω → ExtMetric X) {C : ℝ}
    (hcomp : ∀ᵐ ω ∂μ, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    (tmpl : T → Set Ω) (hloc : S21DiscrepancyLocalization μ D E C tmpl)
    (hnull : ∀ τ, μ (tmpl τ) = 0) :
    ∀ᵐ ω ∂μ, ∀ x y, E ω (x, y) = ENNReal.ofReal C * D ω (x, y) := by
  have hout : ∀ᵐ ω ∂μ, ∀ τ, ω ∉ tmpl τ :=
    ae_all_iff.mpr fun τ => measure_eq_zero_iff_ae_notMem.mp (hnull τ)
  filter_upwards [hcomp, hloc, hout] with ω hc hl ho
  exact s21_all_pair_equality_of_no_finite_discrepancy (D ω) (E ω) hc
    (fun x y hfin hlt => by
      obtain ⟨τ, hτ⟩ := hl x y hfin hlt
      exact ho τ hτ)

/-- SV-21.19, Weyl paragraph, in the assembly vocabulary: a base identity
`D = c E` under the canonical law extends to every probability space carrying
a normalized field and, on one event there, to every continuous Weyl
perturbation (both rules satisfy Definition 1.1(iii)). -/
theorem s21_weylEquivalent_of_base (p : Assembly.Parameters) (Ecan Dcomp : Assembly.Rule p)
    (hE : Assembly.PreStrong p Ecan) (hD : Assembly.PreStrong p Dcomp) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
      Dcomp g (x, y) = ENNReal.ofReal c * Ecan g (x, y)) :
    Assembly.WeylEquivalent Dcomp Ecan c := by
  intro Ω _ P _ h hh
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hb := s21_ae_transfer_of_law hd2 P h hh _ hbase
  have hplus := hh.1.isLGFPlusCont
  filter_upwards [hb, hE.weyl P h hplus, hD.weyl P h hplus] with ω hω hEw hDw
  have hmetric : (Dcomp (h ω)).toExtMetric = (Ecan (h ω)).toExtMetric.scale c hc := by
    apply ExtMetric.ext
    rintro ⟨x, y⟩
    exact hω x y
  intro f x y
  rw [hDw, hEw, hmetric]
  exact (Ecan (h ω)).toExtMetric.weightedDistOn_scale c hc _ univ x y

/-- Scaling of an `ℝ≥0∞`-valued median by a finite positive constant. -/
theorem s21_isMedian_of_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ≥0∞) {a m : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ⊤)
    (hX : AEMeasurable X P)
    (hmed : SupercriticalLQGUniqueness.IsMedian P (fun ω => a * X ω) m) :
    SupercriticalLQGUniqueness.IsMedian P X (a⁻¹ * m) := by
  obtain ⟨-, h1, h2⟩ := hmed
  have hs1 : {ω | X ω ≤ a⁻¹ * m} = {ω | a * X ω ≤ m} := by
    ext ω
    exact (ENNReal.mul_le_iff_le_inv ha hat).symm
  have hs2 : {ω | a⁻¹ * m ≤ X ω} = {ω | m ≤ a * X ω} := by
    ext ω
    have h := ENNReal.mul_le_iff_le_inv (a := m) (b := X ω)
      (ENNReal.inv_ne_zero.mpr hat) (ENNReal.inv_ne_top.mpr ha)
    rw [inv_inv] at h
    exact h
  refine ⟨hX, ?_, ?_⟩
  · rw [hs1]
    exact h1
  · rw [hs2]
    exact h2

/-- SV-21.19, normalization paragraph: if the canonical reference variable has
a unique median (Lemma 13.34) equal to one and the competitor is also
normalized, the deterministic scalar is one. -/
theorem s21_scalar_eq_one_of_normalized (p : Assembly.Parameters)
    (Ecan Dcomp : Assembly.Rule p) (hlaw : Assembly.ReferenceLawRegular Ecan)
    (hNE : Assembly.Normalized Ecan) (hND : Assembly.Normalized Dcomp) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
      Dcomp g (x, y) = ENNReal.ofReal c * Ecan g (x, y)) : c = 1 := by
  set a : ℝ≥0∞ := ENNReal.ofReal c with ha_def
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have href : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
      Assembly.reference Dcomp g = a * Assembly.reference Ecan g := by
    filter_upwards [hbase] with g hg
    have h := S14.internal_image_of_dist_eq (Ecan g) (Dcomp g) (Equiv.refl _) ha hat
      (fun x y => hg x y) (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d)
    simpa [Assembly.reference] using h
  have hmedD : SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => a * Assembly.reference Ecan g) 1 := by
    obtain ⟨hm0, hm1, hm2⟩ := hND
    refine ⟨hm0.congr href, ?_, ?_⟩
    · rw [← measure_congr (href.mono fun g hg => by
        change (Assembly.reference Dcomp g ≤ 1) = (a * Assembly.reference Ecan g ≤ 1)
        rw [hg])]
      exact hm1
    · rw [← measure_congr (href.mono fun g hg => by
        change (1 ≤ Assembly.reference Dcomp g) = (1 ≤ a * Assembly.reference Ecan g)
        rw [hg])]
      exact hm2
  have hmedE := s21_isMedian_of_const_mul _ _ ha hat hlaw.1 hmedD
  obtain ⟨m, -, huniq⟩ := hlaw.2.2.2
  have h1 : (1 : ℝ≥0∞) = m := huniq 1 hNE
  have h2 : a⁻¹ * 1 = m := huniq _ hmedE
  have hainv : a⁻¹ = 1 := by rw [← mul_one a⁻¹, h2, ← h1]
  have ha1 : a = 1 := by simpa using congrArg (·⁻¹) hainv
  have := (ENNReal.ofReal_eq_one).mp ha1
  exact this

/-- **Theorem 13.46 (SV-21.19)** for one canonical/competitor pair, from the
comparison of Corollary 13.9 and the SV-21.8/SV-21.18 conclusions at the
optimal constant: the competitor is a deterministic positive multiple of the
canonical assignment, on all pairs, on one event for every continuous Weyl
perturbation, on every probability space carrying a normalized field. -/
theorem s21_competitor_eq_const_mul (p : Assembly.Parameters)
    (Ecan Dcomp : Assembly.Rule p) (hE : Assembly.PreStrong p Ecan)
    (hD : Assembly.PreStrong p Dcomp)
    (hupper : S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    {T : Type} [Countable T] (tmpl : ℝ → T → Set (Distribution p.d))
    (hloc : ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      S21DiscrepancyLocalization (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C (tmpl C))
    (hsupp : ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d (tmpl C τ) →
        S21SuppressionData (HigherDimLQGMetric.normLGFLaw p.d)
          (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        Dcomp g (x, y) = ENNReal.ofReal c * Ecan g (x, y)) ∧
      Assembly.WeylEquivalent Dcomp Ecan c := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨hCpos, hcomp, hopt⟩ := s21_optimal_upper_constant_strong p Dcomp Ecan hD
    (HigherDimLQGMetric.normLGFLaw p.d) id hplus hupper
  set C := sInf (s21_upperConstants (HigherDimLQGMetric.normLGFLaw p.d)
    (fun g => (Dcomp (id g)).toExtMetric) (fun g => (Ecan (id g)).toExtMetric)) with hC
  have hnull : ∀ τ, HigherDimLQGMetric.normLGFLaw p.d (tmpl C τ) = 0 := by
    intro τ
    by_contra hne
    exact s21_suppressionData_false _ _ _ C
      (hsupp C hCpos hcomp hopt τ (pos_iff_ne_zero.mpr hne))
  have heq := s21_ae_equality_of_null_templates _ (fun g => (Dcomp g).toExtMetric)
    (fun g => (Ecan g).toExtMetric) hcomp (tmpl C) (hloc C hCpos hcomp hopt) hnull
  have hbase : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
      Dcomp g (x, y) = ENNReal.ofReal C⁻¹ * Ecan g (x, y) := by
    filter_upwards [heq] with g hg
    exact s21_inverse_scalar_identity (Dcomp g).toExtMetric (Ecan g).toExtMetric hCpos hg
  exact ⟨C⁻¹, inv_pos.mpr hCpos, hbase,
    s21_weylEquivalent_of_base p Ecan Dcomp hE hD (inv_pos.mpr hCpos) hbase⟩

/-- Corollary 13.9 (SV-14.21) supplies the comparison input through the landed
conditional producer `S14.canonical_le_strong`, applied under the canonical
law `normLGFLaw` with the field `id`. Its two named inputs are SV-14's. -/
theorem s21_upperComparison_of_S14 (p : Assembly.Parameters) (Ecan Dcomp : Assembly.Rule p)
    (hCanonical : Assembly.Canonical p Ecan) (hE : Assembly.Strong p Ecan)
    (hD : Assembly.Strong p Dcomp)
    (cE : ℝ → ℝ) (hcE : ∀ r, 0 < r → 0 < cE r) (U K₁ K₂ : Set (Space p.d))
    (hU : IsCompact U) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hQuantiles : S14.CanonicalCrossingQuantilesInput p (HigherDimLQGMetric.normLGFLaw p.d) id
      Ecan cE U K₁ K₂)
    (hDensity : S14.StrongProfileDenseComparisonInput p (HigherDimLQGMetric.normLGFLaw p.d) id
      Ecan cE) :
    S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  exact S14.canonical_le_strong p Dcomp Ecan hCanonical hE.2.1 hE.2.2 hD
    (HigherDimLQGMetric.normLGFLaw p.d) id hnorm cE hcE U K₁ K₂ hU hK₁ hK₂ hQuantiles hDensity

/-- **Theorem 13.46 (SV-21.19), interface form I15.** Every strong assignment
is a deterministic positive multiple of the canonical normalized strong
assignment, on one event for every continuous perturbation, on every
probability space carrying a normalized field; if it is median-normalized,
the multiple is one. Inputs: Lemma 13.34 (`ReferenceLawStatement`, I13),
Corollary 13.9 (`hcomparison`, SV-14.21), and the SV-21-internal conclusions
SV-21.8 (`hloc`) and SV-21.5/.6/.9/.13/.17 (`hsupp`). -/
theorem s21_strongRigidity (p : Assembly.Parameters)
    (hlawStmt : Assembly.ReferenceLawStatement p)
    (hcomparison : ∀ Ecan Dcomp : Assembly.Rule p, Assembly.Canonical p Ecan →
      Assembly.Strong p Ecan → Assembly.Strong p Dcomp →
      S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    {T : Type} [Countable T]
    (tmpl : Assembly.Rule p → Assembly.Rule p → ℝ → T → Set (Distribution p.d))
    (hloc : ∀ Ecan Dcomp : Assembly.Rule p, Assembly.Canonical p Ecan →
      Assembly.Strong p Ecan → Assembly.Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      S21DiscrepancyLocalization (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C (tmpl Ecan Dcomp C))
    (hsupp : ∀ Ecan Dcomp : Assembly.Rule p, Assembly.Canonical p Ecan →
      Assembly.Strong p Ecan → Assembly.Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d (tmpl Ecan Dcomp C τ) →
        S21SuppressionData (HigherDimLQGMetric.normLGFLaw p.d)
          (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) :
    Assembly.StrongRigidityStatement p := by
  intro Ecan hCan hEstrong hNE Dcomp hDstrong
  obtain ⟨c, hc, hbase, hweyl⟩ := s21_competitor_eq_const_mul p Ecan Dcomp hEstrong.2.1
    hDstrong.2.1 (hcomparison Ecan Dcomp hCan hEstrong hDstrong) (tmpl Ecan Dcomp)
    (hloc Ecan Dcomp hCan hEstrong hDstrong) (hsupp Ecan Dcomp hCan hEstrong hDstrong)
  refine ⟨⟨c, hc, hweyl⟩, fun hND => ?_⟩
  have hlaw := hlawStmt Ecan hCan hEstrong.2.1 hEstrong.2.2
  have h1 := s21_scalar_eq_one_of_normalized p Ecan Dcomp hlaw hNE hND hc hbase
  subst h1
  intro Ω _ P _ h hh
  exact hweyl P h hh

/-- **Theorem 13.46 (SV-21.19) with SV-21.8's first paragraph discharged.**
The localization hypothesis `hloc` is proved (`s21_rational_pair_localization`)
for the countable family of rational-pair templates `s21RationalPairTemplate`,
from Proposition 12.7's intrinsic rational density of the canonical metric
(`hdens`, an input from another section). The only remaining SV-21-internal
hypothesis is `hsupp` for these templates: a positive-probability rational-pair
discrepancy must produce SV-21.18's suppression data (SV-21.5/.6/.9/.13/.17,
after the field-local annular localization of SV-21.8 and Proposition 13.42). -/
theorem s21_strongRigidity_of_rational_density (p : Assembly.Parameters)
    (hlawStmt : Assembly.ReferenceLawStatement p)
    (hcomparison : ∀ Ecan Dcomp : Assembly.Rule p, Assembly.Canonical p Ecan →
      Assembly.Strong p Ecan → Assembly.Strong p Dcomp →
      S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Assembly.Rule p, Assembly.Canonical p Ecan → Assembly.Strong p Ecan →
      ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
        LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hsupp : ∀ Ecan Dcomp : Assembly.Rule p, Assembly.Canonical p Ecan →
      Assembly.Strong p Ecan → Assembly.Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d
          (s21RationalPairTemplate (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C τ) →
        S21SuppressionData (HigherDimLQGMetric.normLGFLaw p.d)
          (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) :
    Assembly.StrongRigidityStatement p :=
  s21_strongRigidity p hlawStmt hcomparison
    (fun Ecan Dcomp C τ => s21RationalPairTemplate (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C τ)
    (fun Ecan Dcomp hCan hE _ C hC _ _ =>
      s21_rational_pair_localization (HigherDimLQGMetric.normLGFLaw p.d) (fun g => Dcomp g)
        (fun g => (Ecan g).toExtMetric) hC (hdens Ecan hCan hE))
    hsupp

end PositiveQMetric

#print axioms PositiveQMetric.s21_suppressionData_false
#print axioms PositiveQMetric.s21_ae_equality_of_null_templates
#print axioms PositiveQMetric.s21_weylEquivalent_of_base
#print axioms PositiveQMetric.s21_isMedian_of_const_mul
#print axioms PositiveQMetric.s21_scalar_eq_one_of_normalized
#print axioms PositiveQMetric.s21_competitor_eq_const_mul
#print axioms PositiveQMetric.s21_upperComparison_of_S14
#print axioms PositiveQMetric.s21_strongRigidity
#print axioms PositiveQMetric.s21_strongRigidity_of_rational_density
