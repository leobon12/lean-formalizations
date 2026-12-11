import PositiveQMetric.S15.FiberRange
import PositiveQMetric.S12.EnvelopePair
import PositiveQMetric.S12.RationalReconstruction

/-!
# Rational-envelope comparison on every endpoint pair (SV-15.1)

Proposition 13.10, paper text lines 3261–3265, using Proposition 12.11 and
(12.6), text lines 2410–2446. Comparison passes through the actual infimum/
supremum reconstruction. No dense-set extension of a bare l.s.c. function is used.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- The literal lower-envelope operator preserves coordinatewise order. -/
theorem arrayLowerEnvelope_mono
    {I X : Type*} [MetricSpace X] (q : I → X) {a b : I → ℝ≥0∞}
    (hab : ∀ i, a i ≤ b i) (x : X) :
    S12.arrayLowerEnvelope q a x ≤ S12.arrayLowerEnvelope q b x := by
  unfold S12.arrayLowerEnvelope
  exact iSup_mono fun r => iSup_mono fun hr =>
    iInf_mono fun i => iInf_mono fun hi => hab i

/-- Positive finite scaling commutes with the full lower envelope, including
empty nearby-index infima and infinite endpoint values. -/
theorem arrayLowerEnvelope_const_mul
    {I X : Type*} [MetricSpace X] (q : I → X) (a : I → ℝ≥0∞)
    (M : ℝ≥0) (hM : M ≠ 0) (x : X) :
    S12.arrayLowerEnvelope q (fun i => (M : ℝ≥0∞) * a i) x =
      (M : ℝ≥0∞) * S12.arrayLowerEnvelope q a x := by
  simp only [S12.arrayLowerEnvelope, ENNReal.mul_iSup,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hM) ENNReal.coe_ne_top]

/-- A rational-coordinate comparison passes to the actual lower envelopes. -/
theorem arrayLowerEnvelope_le_mul
    {I X : Type*} [MetricSpace X] (q : I → X) {a b : I → ℝ≥0∞}
    (M : ℝ≥0) (hM : M ≠ 0) (hab : ∀ i, b i ≤ (M : ℝ≥0∞) * a i) (x : X) :
    S12.arrayLowerEnvelope q b x ≤ (M : ℝ≥0∞) * S12.arrayLowerEnvelope q a x := by
  exact (arrayLowerEnvelope_mono q hab x).trans_eq (arrayLowerEnvelope_const_mul q a M hM x)

/-- The actual symmetrized rational-pair envelope preserves finite positive
multiplicative comparisons (SV-15.1). -/
theorem rationalEnvelope_le_mul
    {d : ℕ} {a b : S12.RationalPairArray d} (M : ℝ≥0) (hM : M ≠ 0)
    (hab : ∀ i, b i ≤ (M : ℝ≥0∞) * a i) (x : Space d × Space d) :
    S12.rationalEnvelope b x ≤ (M : ℝ≥0∞) * S12.rationalEnvelope a x := by
  apply arrayLowerEnvelope_le_mul S12.rationalPairPoint M hM
  intro p
  by_cases hp : p.1 = p.2
  · simp only [S12.symmetrizePairArray, ite_eq_left hp, mul_zero, le_refl]
  · simp only [S12.symmetrizePairArray, ite_eq_right hp]
    rw [mul_min]
    exact min_le_min (hab p) (hab p.swap)

/-- Exact global rational-envelope reconstruction transfers rational-pair
comparison to every endpoint pair, including pairs at infinite distance. -/
theorem all_pairs_comparison_of_rational_envelope
    {d : ℕ} (D E : ExtMetric (Space d)) (M : ℝ≥0) (hM : M ≠ 0)
    (hD : ∀ x, D x = S12.rationalEnvelope
      (fun p => D (HigherDimLFPP.ratPt p.1, HigherDimLFPP.ratPt p.2)) x)
    (hE : ∀ x, E x = S12.rationalEnvelope
      (fun p => E (HigherDimLFPP.ratPt p.1, HigherDimLFPP.ratPt p.2)) x)
    (hQ : ∀ p q : Fin d → ℚ,
      E (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) ≤
        (M : ℝ≥0∞) * D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) :
    ∀ x y, E (x, y) ≤ (M : ℝ≥0∞) * D (x, y) := by
  intro x y
  rw [hD, hE]
  exact rationalEnvelope_le_mul M hM (fun p => hQ p.1 p.2) (x, y)

/-- SV-15.1: comparison under every coupling of the same metric law, after
actual rational-envelope reconstruction. The diagonal needs no positivity. -/
theorem all_pairs_comparison_of_same_law_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (D : Ω → ExtMetric (Space d))
    (hDmeas : ∀ p q : Fin d → ℚ, Measurable fun ω =>
      D ω (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))
    (M : ℝ≥0) (hM : 1 ≤ M)
    (hposfin : ∀ p q : Fin d → ℚ, p ≠ q → ∀ᵐ ω ∂μ,
      0 < D ω (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) ∧
        D ω (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞)
    (hcopy : ∀ᵐ ωω ∂μ.prod μ, ∀ p q : Fin d → ℚ,
      D ωω.2 (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) ≤
        (M : ℝ≥0∞) * D ωω.1 (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))
    (hrec : ∀ᵐ ω ∂μ, ∀ x, D ω x = S12.rationalEnvelope
      (fun p => D ω (HigherDimLFPP.ratPt p.1, HigherDimLFPP.ratPt p.2)) x)
    (ρ : Measure (Ω × Ω)) (hfst : ρ.fst = μ) (hsnd : ρ.snd = μ) :
    ∀ᵐ ωω ∂ρ, ∀ x y, D ωω.2 (x, y) ≤ (M : ℝ≥0∞) * D ωω.1 (x, y) := by
  let I := {p : (Fin d → ℚ) × (Fin d → ℚ) // p.1 ≠ p.2}
  let Z : I → Ω → ℝ≥0∞ := fun p ω =>
    D ω (HigherDimLFPP.ratPt p.1.1, HigherDimLFPP.ratPt p.1.2)
  have hrat : ∀ᵐ ωω ∂ρ, ∀ i : I, Z i ωω.2 ≤ (M : ℝ≥0∞) * Z i ωω.1 :=
    countable_comparison_of_same_law_coupling μ Z
      (fun i => hDmeas i.1.1 i.1.2) M hM
      (fun i => hposfin i.1.1 i.1.2 i.2)
      (hcopy.mono fun ωω hh i => hh i.1.1 i.1.2) ρ hfst hsnd
  have hrecfst : ∀ᵐ ωω ∂ρ, ∀ x, D ωω.1 x = S12.rationalEnvelope
      (fun p => D ωω.1 (HigherDimLFPP.ratPt p.1, HigherDimLFPP.ratPt p.2)) x :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      change ∀ᵐ ω ∂ρ.fst, _
      rwa [hfst])
  have hrecsnd : ∀ᵐ ωω ∂ρ, ∀ x, D ωω.2 x = S12.rationalEnvelope
      (fun p => D ωω.2 (HigherDimLFPP.ratPt p.1, HigherDimLFPP.ratPt p.2)) x :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      change ∀ᵐ ω ∂ρ.snd, _
      rwa [hsnd])
  filter_upwards [hrat, hrecfst, hrecsnd] with ωω hr hd he
  apply all_pairs_comparison_of_rational_envelope _ _ M
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hM)) hd he
  intro p q
  by_cases hpq : p = q
  · subst q
    simp only [ExtMetric.self, mul_zero, le_refl]
  · exact hr ⟨(p, q), hpq⟩

/-- Comparison through the relative dyadic rational envelope of (12.6). -/
theorem relativeRationalEnvelope_le_mul
    {d : ℕ} (U : Set (Space d)) {f g : U × U → ℝ≥0∞}
    (M : ℝ≥0) (hM : M ≠ 0)
    (hQ : ∀ p q : RationalIn U,
      g (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩) ≤
        (M : ℝ≥0∞) * f (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩))
    (z : U × U) :
    PositiveQMetric.rationalEnvelope U g z ≤
      (M : ℝ≥0∞) * PositiveQMetric.rationalEnvelope U f z := by
  unfold PositiveQMetric.rationalEnvelope
  simp only [ENNReal.mul_iSup,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hM) ENNReal.coe_ne_top]
  exact iSup_mono fun m => iInf_mono fun p => iInf_mono fun q =>
    iInf_mono fun hp => iInf_mono fun hq => hQ p q

/-- The actual Proposition 12.11 provider discharges reconstruction: rational
intrinsic comparison implies full intrinsic comparison on every open domain. -/
theorem intrinsic_comparison_of_rational
    {d : ℕ} (D E : LSCMetric (Space d))
    (hDb : MetricBallsBoundedInput D.toExtMetric)
    (hDg : BoundedPathGermAccessInput D.toExtMetric)
    (hDr : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hEb : MetricBallsBoundedInput E.toExtMetric)
    (hEg : BoundedPathGermAccessInput E.toExtMetric)
    (hEr : LocalIntrinsicRationalDensityInput E.toExtMetric)
    {U : Set (Space d)} (hU : IsOpen U) (M : ℝ≥0) (hM : M ≠ 0)
    (hQ : ∀ p q : RationalIn U,
      E.toExtMetric.internal U
        (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩) ≤
      (M : ℝ≥0∞) * D.toExtMetric.internal U
        (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩)) :
    ∀ z : U × U, E.toExtMetric.internal U z ≤ (M : ℝ≥0∞) * D.toExtMetric.internal U z := by
  intro z
  rw [intrinsic_eq_rationalEnvelope D hDb hDg hDr hU z,
    intrinsic_eq_rationalEnvelope E hEb hEg hEr hU z]
  exact relativeRationalEnvelope_le_mul U M hM hQ z

/-- Global all-pair comparison directly from the proved intrinsic rational
reconstruction and the standing length-metric properties. No additional global
envelope hypothesis is necessary when these §12 predecessors are available. -/
theorem global_comparison_of_rational
    {d : ℕ} (D E : LSCMetric (Space d))
    (hDl : D.toExtMetric.IsLength) (hEl : E.toExtMetric.IsLength)
    (hDb : MetricBallsBoundedInput D.toExtMetric)
    (hDg : BoundedPathGermAccessInput D.toExtMetric)
    (hDr : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hEb : MetricBallsBoundedInput E.toExtMetric)
    (hEg : BoundedPathGermAccessInput E.toExtMetric)
    (hEr : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (M : ℝ≥0) (hM : M ≠ 0)
    (hQ : ∀ p q : Fin d → ℚ,
      E (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) ≤
        (M : ℝ≥0∞) * D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) :
    ∀ x y, E (x, y) ≤ (M : ℝ≥0∞) * D (x, y) := by
  intro x y
  have hQr : ∀ p q : RationalIn (Set.univ : Set (Space d)),
      E.toExtMetric.internal univ
        (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩) ≤
      (M : ℝ≥0∞) * D.toExtMetric.internal univ
        (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩) := by
    intro p q
    rw [D.toExtMetric.internal_univ hDl, E.toExtMetric.internal_univ hEl]
    exact hQ p q
  have hh := intrinsic_comparison_of_rational D E hDb hDg hDr hEb hEg hEr
    isOpen_univ M hM hQr (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩)
  rwa [D.toExtMetric.internal_univ hDl, E.toExtMetric.internal_univ hEl] at hh

end PositiveQMetric.S15
