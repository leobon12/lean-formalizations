import PositiveQMetric.S17.WorkingEventFinal
import PositiveQMetric.S17.B2_22_WeightedCompact

/-!
# SV-17.22 (backward prover B2): the weighted evaluation inputs discharged

Lemma 13.26, paper pp. 75–76 (text lines 3990–4053); blueprint SV-17.20 and SV-17.22.

The forward prover's SV-17.22 theorems (`localWorkingEvent_universallyMeasurable`,
`localWorkingEvent_local` in `LocalWorkingEvent.lean`; their compact-closure forms in
`WorkingEventFinal.lean`) take two named inputs `WeightedInternalEvaluationInput E w U`
(activity shortcut cost in `w_f · E` on the activity region `U`) and
`WeightedInternalEvaluationInput D w Ui` (insertion cost in `w_f · D` on the insertion region
`U_i`). The paper (line 4011) obtains them "by the rational reconstruction"; the blueprint's
imported obligation 1 lists them under A.2/A.9.

Here both are theorems on the actual local metric carrier, Appendix A.4's epigraph carrier
`LSCMetric X`, for every positive continuous weight and every open region with compact closure
(`weightedInternalEvaluationInput_of_compactClosure`). The proof is the weighted analogue of
Appendix A.2 (`B2_22_WeightedCompact.lean`): joint lower semicontinuity on compact constraints and
compact exhaustion; no rational reconstruction is used. The source's regions `U` (the local
annular data region of §13.6) and `U_i` (a rational collector/data buffer) are bounded subsets of
`ℝ^d`, hence have compact closure; this is the same scope as XR-F07 for A.2.

`localWorkingEvent_universallyMeasurable_of_bounded` and `localWorkingEvent_local_of_bounded` are
SV-17.22's conclusions with no named input left: the event of the strict/local sufficient working
contract (ruling Q7 C2) is universally measurable, and its pullback along an a.e.-measurable local
data map is null-measurable for the local law.
-/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric.S17

variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Lemma A.4: evaluation of the actual local metric data is jointly lower semicontinuous on the
epigraph carrier. -/
theorem lowerSemicontinuous_lscMetric_eval :
    LowerSemicontinuous (fun p : LSCMetric X × (X × X) => p.1.toExtMetric p.2) :=
  Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
    (LSCMetric.isEmbedding_toEpigraph.continuous.prodMap continuous_id)

/-- SV-17.20/22 (Lemma 13.26, "the actual intrinsic distances are Borel functions of the local
metric data and their endpoints"), weighted form: for a measurable local metric-data map, a
positive continuous weight and an open region with compact closure, the actual weighted internal
endpoint cost is jointly Borel. This discharges `WeightedInternalEvaluationInput` for every
continuous positive weight function. -/
theorem weightedInternalEvaluationInput_of_continuous_pos
    (E : S → LSCMetric X) (hE : Measurable E) {w : X → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {U : Set X} (hU : IsOpen U) (hcl : IsCompact (closure U)) :
    WeightedInternalEvaluationInput E w U := by
  have hlsc := lowerSemicontinuous_lscMetric_eval (X := X)
  have hA : Measurable (fun p : LSCMetric X × (X × X) =>
      p.1.toExtMetric.weightedDistOn w U p.2) :=
    measurable_weightedDistOn_of_compactClosure (S := LSCMetric X)
      (fun e => e.toExtMetric) hlsc hw hpos hU hcl
  have hdata : Measurable (fun z : S × (X × X) => (E z.1, z.2)) :=
    (hE.comp measurable_fst).prodMk measurable_snd
  have hcomp := hA.comp hdata
  unfold WeightedInternalEvaluationInput
  exact hcomp

/-- The same for the paper's ambient-continuous positive weights (`PositiveWeight`). -/
theorem weightedInternalEvaluationInput_of_compactClosure
    (E : S → LSCMetric X) (hE : Measurable E) (w : PositiveWeight X) {U : Set X}
    (hU : IsOpen U) (hcl : IsCompact (closure U)) :
    WeightedInternalEvaluationInput E w U :=
  weightedInternalEvaluationInput_of_continuous_pos E hE w.continuous w.pos hU hcl

/-- The same for the profile weights `x ↦ exp (-ξ f x)` of a continuous profile `f` (any real
`ξ`); this is definitionally `S20.discount ξ f`. -/
theorem weightedInternalEvaluationInput_exp
    (E : S → LSCMetric X) (hE : Measurable E) (ξ : ℝ) {f : X → ℝ} (hf : Continuous f)
    {U : Set X} (hU : IsOpen U) (hcl : IsCompact (closure U)) :
    WeightedInternalEvaluationInput E (fun x => Real.exp (-ξ * f x)) U :=
  weightedInternalEvaluationInput_of_continuous_pos E hE (by fun_prop)
    (fun _ => Real.exp_pos _) hU hcl

/-- In a proper space (e.g. `ℝ^d`) a bounded open region suffices. -/
theorem weightedInternalEvaluationInput_of_isBounded [ProperSpace X]
    (E : S → LSCMetric X) (hE : Measurable E) {w : X → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {U : Set X} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    WeightedInternalEvaluationInput E w U :=
  weightedInternalEvaluationInput_of_continuous_pos E hE hw hpos hU hb.isCompact_closure

/-- SV-17.22: universal measurability of the local working event, with no named input: the
unit-weight evaluations (connection buffers) by Appendix A.2, the two weighted evaluations
(activity region `U` in `E`, insertion region `U_i` in `D`) by
`weightedInternalEvaluationInput_of_compactClosure`. All regions are open with compact closure. -/
theorem localWorkingEvent_universallyMeasurable_of_bounded
    [StandardBorelSpace S] [CompleteSpace X]
    (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {f : X → ℝ} (hf : Continuous f)
    {B W U Bt Ui : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (hUcl : IsCompact (closure U)) (hUi : IsOpen Ui) (hUicl : IsCompact (closure Ui))
    (hBt : IsOpen Bt) (A b c1 a : ℝ)
    (buffers : ℕ → Set X) (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ B)
    (hbufBt : ∀ k, buffers k ⊆ Bt) (hcl : ∀ k, IsCompact (closure (buffers k)))
    (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (hother : ∀ n i, IsOpen (other n i))
    {eligible : Set (S × (ArmCode X × ArmCode X))} (helig : MeasurableSet eligible) :
    LQGMetric.UMeasurableSet (localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers
      rInactive rGeneral other eligible) :=
  localWorkingEvent_universallyMeasurable_of_compactClosure D E hD hE w hvalD hvalE hf hB hW hU
    hUB hBt A b c1 a buffers hbuf hbufB hbufBt hcl
    (weightedInternalEvaluationInput_of_compactClosure E hE w hU hUcl)
    (weightedInternalEvaluationInput_of_compactClosure D hD w hUi hUicl)
    rInactive rGeneral other hother helig

/-- SV-17.22: the local pullback, with no named input. For any finite local law and any
a.e.-measurable local metric-data map, the pullback of the working event is null-measurable,
i.e. it lies in the completion of the local sigma field. -/
theorem localWorkingEvent_local_of_bounded [StandardBorelSpace S] [CompleteSpace X]
    (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {f : X → ℝ} (hf : Continuous f)
    {B W U Bt Ui : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (hUcl : IsCompact (closure U)) (hUi : IsOpen Ui) (hUicl : IsCompact (closure Ui))
    (hBt : IsOpen Bt) (A b c1 a : ℝ)
    (buffers : ℕ → Set X) (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ B)
    (hbufBt : ∀ k, buffers k ⊆ Bt) (hcl : ∀ k, IsCompact (closure (buffers k)))
    (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (hother : ∀ n i, IsOpen (other n i))
    {eligible : Set (S × (ArmCode X × ArmCode X))} (helig : MeasurableSet eligible)
    {Ω : Type*} (mLocal : MeasurableSpace Ω) (localLaw : @Measure Ω mLocal)
    [@IsFiniteMeasure Ω mLocal localLaw] {localData : Ω → S}
    (hdata : @AEMeasurable Ω S _ mLocal localData localLaw) :
    @NullMeasurableSet Ω mLocal (localData ⁻¹' localWorkingEvent D E w f B W U Bt Ui A b c1 a
      buffers rInactive rGeneral other eligible) localLaw :=
  localWorkingEvent_local_of_compactClosure D E hD hE w hvalD hvalE hf hB hW hU hUB hBt A b c1 a
    buffers hbuf hbufB hbufBt hcl
    (weightedInternalEvaluationInput_of_compactClosure E hE w hU hUcl)
    (weightedInternalEvaluationInput_of_compactClosure D hD w hUi hUicl)
    rInactive rGeneral other hother helig mLocal localLaw hdata

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.weightedInternalEvaluationInput_of_continuous_pos
#print axioms PositiveQMetric.S17.weightedInternalEvaluationInput_of_compactClosure
#print axioms PositiveQMetric.S17.weightedInternalEvaluationInput_exp
#print axioms PositiveQMetric.S17.weightedInternalEvaluationInput_of_isBounded
#print axioms PositiveQMetric.S17.localWorkingEvent_universallyMeasurable_of_bounded
#print axioms PositiveQMetric.S17.localWorkingEvent_local_of_bounded
