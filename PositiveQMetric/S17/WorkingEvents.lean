import PositiveQMetric.Appendix.A78
import LQGMetric.Meas.UM

/-!
# SV-17.22: the single universal projection and local completion

Lemma 13.26, paper pp. 75–76, text lines 3990–4053. These are the
descriptive-set-theoretic assembly lemmas: the per-code relations must already
be Borel. They do not assume a universally quantified path contract is Borel,
and they never quantify existentially over a finite wall certificate.
-/

noncomputable section

open Set Filter MeasureTheory

namespace PositiveQMetric.S17

section WorkingEvents

variable {S P H A : Type*}
  [MeasurableSpace S] [MeasurableSpace P] [MeasurableSpace H] [MeasurableSpace A]

/-- The fixed-profile working event: the ordinary path obligation, the finite
hybrid obligation, and insertion for every pair of eligible incoming codes.
Each argument is its per-code relation; successful certificates are not event
coordinates. -/
def workingEvent (admissible active inactive general : Set (S × P))
    (hybridAdmissible hybridRestoration : Set (S × H))
    (eligible insertion : Set (S × (A × A))) : Set S :=
  {s | (∀ p, (s, p) ∈ admissible →
      (((s, p) ∈ active ∨ (s, p) ∈ inactive) ∧ (s, p) ∈ general)) ∧
    (∀ h, (s, h) ∈ hybridAdmissible → (s, h) ∈ hybridRestoration) ∧
    (∀ a b, (s, (a, b)) ∈ eligible → (s, (a, b)) ∈ insertion)}

/-- SV-17.22: a Borel per-code implication has an analytic failure projection.
This is the one-projection lemma, with the original universal event unchanged. -/
theorem analyticSet_failure_of_borel_relation
    [TopologicalSpace S] [PolishSpace S] [BorelSpace S] [StandardBorelSpace P]
    {R : Set (S × P)} (hR : MeasurableSet R) :
    AnalyticSet ({s | ∀ p, (s, p) ∈ R}ᶜ) := by
  convert hR.compl.analyticSet_image measurable_fst using 1
  ext s
  simp

/-- SV-17.22: Borel per-code activity/restoration/insertion relations give the
universally measurable fixed-profile working event. All three code domains are
standard Borel, and each uncountable quantifier is used exactly once. -/
theorem workingEvent_universallyMeasurable
    [StandardBorelSpace S] [StandardBorelSpace P]
    [StandardBorelSpace H] [StandardBorelSpace A]
    {admissible active inactive general : Set (S × P)}
    {hybridAdmissible hybridRestoration : Set (S × H)}
    {eligible insertion : Set (S × (A × A))}
    (hadm : MeasurableSet admissible) (hact : MeasurableSet active)
    (hinact : MeasurableSet inactive) (hgen : MeasurableSet general)
    (hhadm : MeasurableSet hybridAdmissible) (hhrest : MeasurableSet hybridRestoration)
    (helig : MeasurableSet eligible) (hins : MeasurableSet insertion) :
    LQGMetric.UMeasurableSet (workingEvent admissible active inactive general
      hybridAdmissible hybridRestoration eligible insertion) := by
  have hp := LQGMetric.UMeasurableSet.setOf_forall
    (hadm.compl.union ((hact.union hinact).inter hgen))
  have hh := LQGMetric.UMeasurableSet.setOf_forall (hhadm.compl.union hhrest)
  have ha := LQGMetric.UMeasurableSet.setOf_forall (helig.compl.union hins)
  convert hp.inter (hh.inter ha) using 1
  ext s
  simp [workingEvent, or_iff_not_imp_left]

/-- SV-17.22: the same fixed event is coanalytic, stated without introducing
a new coanalytic-set predicate: its complement is analytic. -/
theorem workingEvent_compl_analytic
    [TopologicalSpace S] [PolishSpace S] [BorelSpace S]
    [StandardBorelSpace P] [StandardBorelSpace H] [StandardBorelSpace A]
    {admissible active inactive general : Set (S × P)}
    {hybridAdmissible hybridRestoration : Set (S × H)}
    {eligible insertion : Set (S × (A × A))}
    (hadm : MeasurableSet admissible) (hact : MeasurableSet active)
    (hinact : MeasurableSet inactive) (hgen : MeasurableSet general)
    (hhadm : MeasurableSet hybridAdmissible) (hhrest : MeasurableSet hybridRestoration)
    (helig : MeasurableSet eligible) (hins : MeasurableSet insertion) :
    AnalyticSet (workingEvent admissible active inactive general
      hybridAdmissible hybridRestoration eligible insertion)ᶜ := by
  have hp := analyticSet_failure_of_borel_relation
    (hadm.compl.union ((hact.union hinact).inter hgen))
  have hh := analyticSet_failure_of_borel_relation (hhadm.compl.union hhrest)
  have ha := analyticSet_failure_of_borel_relation (helig.compl.union hins)
  have hunion {u v : Set S} (hu : AnalyticSet u) (hv : AnalyticSet v) :
      AnalyticSet (u ∪ v) := by
    rw [Set.union_eq_iUnion]
    exact AnalyticSet.iUnion (fun b => by cases b; exact hv; exact hu)
  convert hunion hp (hunion hh ha) using 1
  ext s
  simp only [workingEvent, mem_compl_iff, mem_ofPred_eq, mem_union, mem_inter_iff]
  simp only [not_and_or, not_forall, not_or, not_not]
  aesop

end WorkingEvents

/-- SV-17.22: completion is taken in the specified local sigma field itself.
The a.e.-measurability premise is to be supplied by actual local-array
determination, rather than by measurability in the full ambient sigma field. -/
theorem workingEvent_local_pullback
    {Ω S : Type*} (mLocal : MeasurableSpace Ω) [MeasurableSpace S]
    (localLaw : @Measure Ω mLocal) [@IsFiniteMeasure Ω mLocal localLaw]
    {localData : Ω → S} {event : Set S}
    (hevent : LQGMetric.UMeasurableSet event)
    (hdata : @AEMeasurable Ω S _ mLocal localData localLaw) :
    @NullMeasurableSet Ω mLocal (localData ⁻¹' event) localLaw :=
  @LQGMetric.UMeasurableSet.nullMeasurableSet_preimage S _ Ω mLocal localLaw
    inferInstance localData event hevent hdata

/-- Equivalent local field laws have exactly the same completed measurable
sets. This consumes the proved Cameron–Martin equivalence through its two
absolute-continuity directions, without requiring a common Borel version. -/
theorem nullMeasurableSet_iff_of_mutual_absoluteContinuous
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {event : Set Ω} :
    NullMeasurableSet event μ ↔ NullMeasurableSet event ν :=
  ⟨fun h => h.mono_ac hνμ, fun h => h.mono_ac hμν⟩

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.analyticSet_failure_of_borel_relation
#print axioms PositiveQMetric.S17.workingEvent_universallyMeasurable
#print axioms PositiveQMetric.S17.workingEvent_compl_analytic
#print axioms PositiveQMetric.S17.workingEvent_local_pullback
#print axioms PositiveQMetric.S17.nullMeasurableSet_iff_of_mutual_absoluteContinuous
