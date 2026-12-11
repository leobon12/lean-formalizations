import PositiveQMetric.S17.LocalWorkingEvent
import PositiveQMetric.S17.B_21_Evaluation

/-!
# SV-17.22: the local working event with the unit-weight input discharged

Lemma 13.26, paper pp. 75–76. `localWorkingEvent_universallyMeasurable` takes,
for every connection buffer, the unit-weight intrinsic evaluation input. For
buffers with compact closure (in particular the source's rational open
polycubes) this is a theorem: `weightedInternalEvaluationInput_one_of_compactClosure`
(Appendix A.2 in its compact-closure scope, XR-F07; `B_21_Evaluation.lean`).
The two remaining inputs are the *weighted* intrinsic evaluations
(`WeightedInternalEvaluationInput`, SV-12.13 / Proposition 12.11 with 12.16)
for the activity region `U` (metric `E`) and the insertion region `U_i`
(metric `D`).
-/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric.S17

variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- SV-17.22: universal measurability of the local working event, for
connection buffers with compact closure; only the two weighted evaluation
inputs remain. -/
theorem localWorkingEvent_universallyMeasurable_of_compactClosure
    [StandardBorelSpace S] [CompleteSpace X]
    (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {f : X → ℝ} (hf : Continuous f)
    {B W U Bt Ui : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (hBt : IsOpen Bt) (A b c1 a : ℝ)
    (buffers : ℕ → Set X) (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ B)
    (hbufBt : ∀ k, buffers k ⊆ Bt) (hcl : ∀ k, IsCompact (closure (buffers k)))
    (hIE : WeightedInternalEvaluationInput E w U)
    (hID : WeightedInternalEvaluationInput D w Ui)
    (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (hother : ∀ n i, IsOpen (other n i))
    {eligible : Set (S × (ArmCode X × ArmCode X))} (helig : MeasurableSet eligible) :
    LQGMetric.UMeasurableSet (localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers
      rInactive rGeneral other eligible) :=
  localWorkingEvent_universallyMeasurable D E hD hE w hvalD hvalE hf hB hW hU hUB hBt A b c1 a
    buffers hbuf hbufB hbufBt hIE
    (fun k => weightedInternalEvaluationInput_one_of_compactClosure E hE (hbuf k) (hcl k))
    hID rInactive rGeneral other hother helig

/-- SV-17.22: the local pullback, with the unit-weight input discharged. -/
theorem localWorkingEvent_local_of_compactClosure [StandardBorelSpace S] [CompleteSpace X]
    (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {f : X → ℝ} (hf : Continuous f)
    {B W U Bt Ui : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (hBt : IsOpen Bt) (A b c1 a : ℝ)
    (buffers : ℕ → Set X) (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ B)
    (hbufBt : ∀ k, buffers k ⊆ Bt) (hcl : ∀ k, IsCompact (closure (buffers k)))
    (hIE : WeightedInternalEvaluationInput E w U)
    (hID : WeightedInternalEvaluationInput D w Ui)
    (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (hother : ∀ n i, IsOpen (other n i))
    {eligible : Set (S × (ArmCode X × ArmCode X))} (helig : MeasurableSet eligible)
    {Ω : Type*} (mLocal : MeasurableSpace Ω) (localLaw : @Measure Ω mLocal)
    [@IsFiniteMeasure Ω mLocal localLaw] {localData : Ω → S}
    (hdata : @AEMeasurable Ω S _ mLocal localData localLaw) :
    @NullMeasurableSet Ω mLocal (localData ⁻¹' localWorkingEvent D E w f B W U Bt Ui A b c1 a
      buffers rInactive rGeneral other eligible) localLaw :=
  workingEvent_local_pullback mLocal localLaw
    (localWorkingEvent_universallyMeasurable_of_compactClosure D E hD hE w hvalD hvalE hf hB hW
      hU hUB hBt A b c1 a buffers hbuf hbufB hbufBt hcl hIE hID rInactive rGeneral other hother
      helig) hdata

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.localWorkingEvent_universallyMeasurable_of_compactClosure
#print axioms PositiveQMetric.S17.localWorkingEvent_local_of_compactClosure
