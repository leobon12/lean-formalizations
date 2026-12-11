import PositiveQMetric.S18.AssemblyWorkingLocal
import PositiveQMetric.Field.AnnularBlock

/-!
# SV-18.15's working-label input from S17's form of locality

S17 exports the locality of its local working events as null-measurability of the pulled-back
event for any local σ-algebra `mLocal` carrying the local data and any finite measure on it
(`S17.localWorkingEvent_local_of_compactClosure`). Taking `mLocal` the field's σ-algebra on the
annulus `ann z (a 64^j) (b 64^j)` and the trimmed law gives exactly the form proved here to
suffice:
* `s18_local_of_nullMeasurable_trim`: a set null-measurable for the trimmed law of a sub-σ-algebra
  has a complement a.e. equal to a sub-σ-algebra-measurable set (E-24's locality form);
* `s18_denseWorking_of_nullMeasurable`: Lemma 2.9 for working labels (dense form) from S17's form
  of locality on the annuli; `working_cover_probability_nullMeasurable`: SV-18.15's working cover
  from it.
What S17's theorem needs on top is the a.e. measurability of the local data (the metrics on the
working region's buffer) for the field's σ-algebra on the annulus (§12's local rule).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-- **From null-measurability for a trimmed law to E-24's locality form** (for the complement). -/
theorem s18_local_of_nullMeasurable_trim {Ω : Type*} [m0 : MeasurableSpace Ω] (P : Measure Ω)
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {A : Set Ω}
    (hA : @NullMeasurableSet Ω m A (P.trim hm)) :
    ∃ F : Set Ω, MeasurableSet[m] F ∧ Aᶜ =ᵐ[P] F := by
  have hAc : @NullMeasurableSet Ω m Aᶜ (P.trim hm) := hA.compl
  obtain ⟨t, -, ht, hteq⟩ := hAc.exists_measurable_superset_ae_eq
  exact ⟨t, ht, (ae_eq_of_ae_eq_trim hteq).symm⟩

/-- **Lemma 2.9 for working labels from S17's form of locality** (dense form). -/
theorem s18_denseWorking_of_nullMeasurable {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P),
      ∀ Work : Ω → Space d → ℤ → Prop,
      (∀ z j, @NullMeasurableSet Ω (restrictionSigma h (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)))
        {ω | Work ω z j} (P.trim (restrictionSigma_le_ambient hh.measurable _))) →
      S18DenseWorkingLabelConcentrationInput P Work
        {j | ∀ z, P {ω | ¬ Work ω z j} ≤ ENNReal.ofReal q₀} := by
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_local hd ha hab
  refine ⟨q₀, hq₀, ?_⟩
  intro Ω _ P _ h hh Work hnull
  exact hW P h hh Work fun z j =>
    s18_local_of_nullMeasurable_trim P (restrictionSigma_le_ambient hh.measurable _) (hnull z j)

/-- **SV-18.15's working cover from S17's form of locality** of the working events. -/
theorem working_cover_probability_nullMeasurable {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P)
      (D : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
      (Work : Ω → Space d → ℤ → Prop) {AH ρE ζ : ℝ},
      0 < AH → 0 < ρE → 0 < ζ →
      (∀ z j, @NullMeasurableSet Ω (restrictionSigma h (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)))
        {ω | Work ω z j} (P.trim (restrictionSigma_le_ambient hh.measurable _))) →
      S18SpanEnvelopeInput P D s AH →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, 0 < R → ∀ ε ∈ Ioo 0 ε₀,
        (3 / 4 : ℝ) * (scaleWin ε R).ncard ≤
          (scaleWin ε R ∩ {j | ∀ z, P {ω | ¬ Work ω z j} ≤ ENNReal.ofReal q₀}).ncard →
        P {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
          ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
          HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
          0 < L → ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
          (∀ t ∈ Icc (L / 4) (3 * L / 4), ρE * R ≤ dist (Q t : Space d) (Q L : Space d)) →
          ∃ Λ : Finset {zj : Space d × ℤ // Work ω zj.1 zj.2 ∧
            SpanBound (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L zj.1
              ((64 : ℝ) ^ zj.2)},
            L / (6 * AH) ≤ ∑ i ∈ Λ, s ((64 : ℝ) ^ i.1.2) i.1.1 ω} ≤ ENNReal.ofReal ζ := by
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_nullMeasurable hd ha hab
  refine ⟨q₀, hq₀, ?_⟩
  intro Ω _ P _ h hh D s Work AH ρE ζ hAH hρE hζ hnull hspan
  exact working_cover_probability_dense P D s Work _ hAH hρE hζ (hW P h hh Work hnull) hspan

end PositiveQMetric

#print axioms PositiveQMetric.s18_local_of_nullMeasurable_trim
#print axioms PositiveQMetric.s18_denseWorking_of_nullMeasurable
#print axioms PositiveQMetric.working_cover_probability_nullMeasurable
