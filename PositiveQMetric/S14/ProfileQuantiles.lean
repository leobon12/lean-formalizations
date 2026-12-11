import PositiveQMetric.Metric.Internal
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Crossing quantiles compare the raw profiles

SV-14.20, following the canonical comparison of SV-14.19; paper §13.2,
Corollary 13.9 and its preceding proof, text lines 3230–3240. All crossings
below are the existing actual `ExtMetric.internalSetDist`, not coordinate
surrogates. Their two quantile laws are explicit inputs from 11.1/§12.
The same field average occurs on both sides; no normalization or independence
of that average is used. Every radius is handled deterministically, so the
proof takes no uncountable intersection of probability-one events.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

private theorem comparison_lipschitz {α : Type*} (D E : ExtMetric α) {M : ℝ}
    (_hM : 0 ≤ M) (h : ∀ x y, E (x, y) ≤ ENNReal.ofReal M * D (x, y)) :
    LipschitzWith M.toNNReal (fun x : D.Space => E.pt (D.val x)) := by
  intro x y
  exact h (D.val x) (D.val y)

/-- The pointwise metric comparison gives continuity in the smaller metric.
This uses the separate metric type copies and retains the ambient topology. -/
theorem isCurve_of_metric_comparison {α : Type*} (D E : ExtMetric α) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x y, E (x, y) ≤ ENNReal.ofReal M * D (x, y))
    {P : ℝ → α} {a b : ℝ} (hP : D.IsCurve P a b) : E.IsCurve P a b := by
  refine ⟨hP.1, ?_⟩
  exact (comparison_lipschitz D E hM h).continuous.comp_continuousOn hP.2

/-- Partition lengths obey the same metric comparison, even when infinite. -/
theorem len_le_of_metric_comparison {α : Type*} (D E : ExtMetric α) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x y, E (x, y) ≤ ENNReal.ofReal M * D (x, y))
    (P : ℝ → α) (a b : ℝ) : E.len P a b ≤ ENNReal.ofReal M * D.len P a b := by
  have hlip := (comparison_lipschitz D E hM h).lipschitzOnWith (s := univ)
  have hlen := hlip.comp_eVariationOn_le (g := D.pt ∘ P) (s := Icc a b)
    (fun _ _ => mem_univ _)
  exact hlen

/-- Taking the actual path infimum preserves a positive finite comparison. -/
theorem internal_le_of_metric_comparison {α : Type*} (D E : ExtMetric α) {M : ℝ}
    (hM : 0 < M) (h : ∀ x y, E (x, y) ≤ ENNReal.ofReal M * D (x, y))
    (U : Set α) (p : U × U) : E.internal U p ≤ ENNReal.ofReal M * D.internal U p := by
  have hM0 : ENNReal.ofReal M ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hM)
  rw [D.internal_eq_iInf_len U p]
  simp only [ENNReal.mul_iInf_of_ne hM0 ENNReal.ofReal_ne_top]
  refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
    le_iInf fun hU => le_iInf fun ha => le_iInf fun hb => ?_
  have hE := E.internal_le_len U (isCurve_of_metric_comparison D E hM.le h hP) hU
  simpa only [ha, hb] using hE.trans (len_le_of_metric_comparison D E hM.le h P a b)

/-- In particular, the literal constrained crossing infima compare. -/
theorem internalSetDist_le_of_metric_comparison {α : Type*} (D E : ExtMetric α)
    {M : ℝ} (hM : 0 < M)
    (h : ∀ x y, E (x, y) ≤ ENNReal.ofReal M * D (x, y))
    (U : Set α) (K₁ K₂ : Set U) :
    E.internalSetDist U K₁ K₂ ≤ ENNReal.ofReal M * D.internalSetDist U K₁ K₂ := by
  have hM0 : ENNReal.ofReal M ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hM)
  simp only [ExtMetric.internalSetDist, ENNReal.mul_iInf_of_ne hM0 ENNReal.ofReal_ne_top]
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  exact (E.internalSetDist_le U hx hy).trans
    (internal_le_of_metric_comparison D E hM h U (x, y))

/-- Two events of probability at least three quarters meet any conull event.
Only the second event needs to be measurable. -/
theorem exists_of_ae_of_three_quarter_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B)
    (hAprob : (3 / 4 : ℝ≥0∞) ≤ μ A) (hBprob : (3 / 4 : ℝ≥0∞) ≤ μ B)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) : ∃ ω, ω ∈ A ∧ ω ∈ B ∧ p ω := by
  have hA : μ ({ω | p ω} ∩ A) = μ A := μ.measure_inter_eq_of_ae hp
  have hsum : μ univ < μ ({ω | p ω} ∩ A) + μ B := by
    rw [measure_univ]
    calc
      (1 : ℝ≥0∞) < 3 / 4 + 3 / 4 := by
        rw [← ENNReal.add_div]
        apply (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
        norm_num
      _ ≤ μ ({ω | p ω} ∩ A) + μ B := by rw [hA]; exact add_le_add hAprob hBprob
  obtain ⟨ω, ⟨hpω, hωA⟩, hωB⟩ := nonempty_inter_of_measure_lt_add μ hB
    (subset_univ _) (subset_univ _) hsum
  exact ⟨ω, hωA, hωB, hpω⟩

/-- At one deterministic radius, crossing quantiles cancel the common positive
field factor. This is the numerical step in SV-14.20. -/
theorem profile_ratio_le_of_crossing_quantiles {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (XD XE : Ω → ℝ≥0∞)
    (w : Ω → ℝ) {a b cD cE M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hcD : 0 < cD) (hM : 0 < M) (hw : ∀ ω, 0 < w ω)
    (hupper : MeasurableSet {ω | XD ω ≤ ENNReal.ofReal (b * cD * w ω)})
    (hlowerprob : (3 / 4 : ℝ≥0∞) ≤ μ {ω | ENNReal.ofReal (a * cE * w ω) ≤ XE ω})
    (hupperprob : (3 / 4 : ℝ≥0∞) ≤ μ {ω | XD ω ≤ ENNReal.ofReal (b * cD * w ω)})
    (hcomparison : ∀ᵐ ω ∂μ, XE ω ≤ ENNReal.ofReal M * XD ω) :
    cE / cD ≤ M * b / a := by
  obtain ⟨ω, hlo, hup, hcomp⟩ := exists_of_ae_of_three_quarter_events μ hupper
    hlowerprob hupperprob hcomparison
  have hmul : ENNReal.ofReal M * XD ω ≤
      ENNReal.ofReal M * ENNReal.ofReal (b * cD * w ω) := by
    gcongr
    exact hup
  have hprod := hlo.trans (hcomp.trans hmul)
  rw [← ENNReal.ofReal_mul hM.le] at hprod
  have hreal : a * cE * w ω ≤ M * (b * cD * w ω) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM.le
      (mul_nonneg (mul_nonneg hb.le hcD.le) (hw ω).le))).mp hprod
  have hnorm : a * cE ≤ M * b * cD := by
    apply (mul_le_mul_iff_left₀ (hw ω)).mp
    nlinarith [hreal]
  apply (div_le_div_iff₀ hcD ha).mpr
  nlinarith [hnorm]

/-- SV-14.20: uniform crossing quantiles and an almost-sure all-pairs metric
comparison give deterministic raw-profile bounds at every real radius.
The four quantile laws are precisely the lower/upper crossing inputs of
11.1/§12; the metric comparison is the conclusion of SV-14.19. -/
theorem profiles_comparable_of_ae_metric_comparison
    {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D E : Ω → ExtMetric α) (U : ℝ → Set α) (K₁ K₂ : (r : ℝ) → Set (U r))
    (cD cE : ℝ → ℝ) (hfield : ℝ → Ω → ℝ) (ξ : ℝ)
    {aD aE bD bE M : ℝ} (haD : 0 < aD) (haE : 0 < aE)
    (hbD : 0 < bD) (hbE : 0 < bE) (hM : 0 < M)
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hmetric : ∀ᵐ ω ∂μ, ∀ x y,
      E ω (x, y) ≤ ENNReal.ofReal M * D ω (x, y) ∧
      D ω (x, y) ≤ ENNReal.ofReal M * E ω (x, y))
    (hDmeas : ∀ r, 0 < r → MeasurableSet {ω |
      (D ω).internalSetDist (U r) (K₁ r) (K₂ r) ≤
        ENNReal.ofReal (bD * cD r * Real.exp (ξ * hfield r ω))})
    (hEmeas : ∀ r, 0 < r → MeasurableSet {ω |
      (E ω).internalSetDist (U r) (K₁ r) (K₂ r) ≤
        ENNReal.ofReal (bE * cE r * Real.exp (ξ * hfield r ω))})
    (hDlower : ∀ r, 0 < r → (3 / 4 : ℝ≥0∞) ≤ μ {ω |
      ENNReal.ofReal (aD * cD r * Real.exp (ξ * hfield r ω)) ≤
        (D ω).internalSetDist (U r) (K₁ r) (K₂ r)})
    (hElower : ∀ r, 0 < r → (3 / 4 : ℝ≥0∞) ≤ μ {ω |
      ENNReal.ofReal (aE * cE r * Real.exp (ξ * hfield r ω)) ≤
        (E ω).internalSetDist (U r) (K₁ r) (K₂ r)})
    (hDupper : ∀ r, 0 < r → (3 / 4 : ℝ≥0∞) ≤ μ {ω |
      (D ω).internalSetDist (U r) (K₁ r) (K₂ r) ≤
        ENNReal.ofReal (bD * cD r * Real.exp (ξ * hfield r ω))})
    (hEupper : ∀ r, 0 < r → (3 / 4 : ℝ≥0∞) ≤ μ {ω |
      (E ω).internalSetDist (U r) (K₁ r) (K₂ r) ≤
        ENNReal.ofReal (bE * cE r * Real.exp (ξ * hfield r ω))}) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ r, 0 < r → c ≤ cE r / cD r ∧ cE r / cD r ≤ C := by
  have hcrossE (r : ℝ) : ∀ᵐ ω ∂μ,
      (E ω).internalSetDist (U r) (K₁ r) (K₂ r) ≤
        ENNReal.ofReal M * (D ω).internalSetDist (U r) (K₁ r) (K₂ r) := by
    filter_upwards [hmetric] with ω hω
    exact internalSetDist_le_of_metric_comparison (D ω) (E ω) hM
      (fun x y => (hω x y).1) (U r) (K₁ r) (K₂ r)
  have hcrossD (r : ℝ) : ∀ᵐ ω ∂μ,
      (D ω).internalSetDist (U r) (K₁ r) (K₂ r) ≤
        ENNReal.ofReal M * (E ω).internalSetDist (U r) (K₁ r) (K₂ r) := by
    filter_upwards [hmetric] with ω hω
    exact internalSetDist_le_of_metric_comparison (E ω) (D ω) hM
      (fun x y => (hω x y).2) (U r) (K₁ r) (K₂ r)
  have hhi (r : ℝ) (hr : 0 < r) : cE r / cD r ≤ M * bD / aE :=
    profile_ratio_le_of_crossing_quantiles μ _ _ _ haE hbD (hcD r hr) hM
      (fun ω => Real.exp_pos _) (hDmeas r hr) (hElower r hr) (hDupper r hr) (hcrossE r)
  have hlo (r : ℝ) (hr : 0 < r) : aD / (M * bE) ≤ cE r / cD r := by
    have hrev := profile_ratio_le_of_crossing_quantiles μ _ _ _ haD hbE (hcE r hr) hM
      (fun ω => Real.exp_pos _) (hEmeas r hr) (hDlower r hr) (hEupper r hr) (hcrossD r)
    apply (div_le_div_iff₀ (mul_pos hM hbE) (hcD r hr)).mpr
    have hmul := (div_le_div_iff₀ (hcE r hr) haD).mp hrev
    nlinarith [hmul]
  refine ⟨aD / (M * bE), M * bD / aE, by positivity,
    (hlo 1 zero_lt_one).trans (hhi 1 zero_lt_one), ?_⟩
  intro r hr
  exact ⟨hlo r hr, hhi r hr⟩

#print axioms isCurve_of_metric_comparison
#print axioms len_le_of_metric_comparison
#print axioms internal_le_of_metric_comparison
#print axioms internalSetDist_le_of_metric_comparison
#print axioms exists_of_ae_of_three_quarter_events
#print axioms profile_ratio_le_of_crossing_quantiles
#print axioms profiles_comparable_of_ae_metric_comparison

end PositiveQMetric.S14
