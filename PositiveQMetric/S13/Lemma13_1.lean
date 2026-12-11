import PositiveQMetric.S13.StrongGeometry
import PositiveQMetric.S13.Inputs
import PositiveQMetric.S13.B_Inputs

/-!
# Lemma 13.1 on every probability space carrying the base field

Blueprint SV-13.6–SV-13.11, paper Lemma 13.1, text lines 2787–2816.
All five source clauses are hypotheses at arbitrary positive Q. The existing
backward assembly's exact statement predicate is discharged here, rather than
assumed. Probability-space transfer is by the unique normalized field law.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric

namespace PositiveQMetric.S13

/-- Transfer of an almost-sure property along a measurable map with the given law. -/
theorem ae_comp_of_map_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {h : Ω → α} (hh : AEMeasurable h P)
    (hmap : P.map h = μ) {q : α → Prop} (hq : ∀ᵐ g ∂μ, q g) : ∀ᵐ ω ∂P, q (h ω) := by
  subst hmap
  exact ae_of_ae_map hh hq

/-- Lemma 13.1 in full, including the local measurable version and its
fixed-parameter probability quantifiers, with no within-section input left. -/
theorem lemma13_1 (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P) :
    SV13_11Input P (fun ω => D (h ω)) h := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  let μ := normLGFLaw p.d
  let := (normLGFLaw_spec_holds p.d hd).1
  have hbase := (normLGFLaw_spec_holds p.d hd).2.1
  have hcov : ∀ r : Scale, ∀ᵐ g ∂μ, ∀ x y : Space p.d,
      D g (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 g)
        (Q * Real.log r.1)) (x, y) := by
    intro r
    simpa only [id_eq, add_zero] using hc μ id hbase.1.isLGFPlusCont r 0
  have hmap : P.map h = μ := wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  constructor
  · have hg := ae_strong_geometry p D hD hQ hcov
    filter_upwards [ae_comp_of_map_eq hh.1.measurable.aemeasurable hmap hg] with ω hω
    exact ⟨hω.1, hω.2.2.1, hω.2.2.2⟩
  · intro z a b ha hab U hU
    obtain ⟨Y, hY, hlocal⟩ := strong_cross_local_version p D hD hQ hcov z ha hab U hU
    refine ⟨Y ∘ h, ?_, ?_⟩
    · have hmh : @Measurable Ω (Distribution p.d)
          (MeasurableSpace.comap (fun ω => restrictTo U (h ω)) inferInstance)
          (MeasurableSpace.comap (restrictTo U) inferInstance) h := by
        rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
        exact le_rfl
      exact hY.comp hmh
    · filter_upwards [ae_comp_of_map_eq hh.1.measurable.aemeasurable hmap hlocal] with ω hω
      exact hω

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.lemma13_1
