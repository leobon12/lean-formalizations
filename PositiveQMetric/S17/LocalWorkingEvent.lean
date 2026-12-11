import PositiveQMetric.S17.RestorationAssembly
import PositiveQMetric.S17.WorkingEvents
import PositiveQMetric.S17.B_21
import LQGMetric.Prob.PolishContinuousMap

/-!
# SV-17.20–22 assembled: the local fixed-profile working event

Lemma 13.26, paper pp. 75–76, text lines 3990–4053, in the corrected form of
blueprint SV-17.20–22 and ruling Q7 C2: the event is the *strict/local
sufficient* working event, not the exact source event of Lemma 13.26 (XR-F15).

Every per-code relation below is a literal predicate:

* local admissibility (SV-17.20, local version): local `D`-budget `≤ A` and
  local `D`-rectifiability in the data buffer `B`, endpoints outside `W`, and
  local `E`-rectifiability in `B` (the comparison (13.14) makes the last
  condition automatic for comparable metrics; it is kept literal here);
* activity (`ActiveInterval`, real times);
* strict inactive and strict general restoration (`StrictRestoration`, real
  times, budgets `ε₀` and `r_rest`);
* finite hybrid restoration on each finite product code sort;
* insertion: the actual weighted internal `D`-cost between the contacts of
  every eligible pair of codes is `< a/2`.

Each relation is proved Borel on its code domain (real-time existentials are
replaced by *proved-equivalent* rational tests), so the event — a universal
quantifier over standard-Borel code spaces of a Borel implication — is
universally measurable and coanalytic, and its pullback by an a.e.-measurable
local data map is null-measurable for the local law. No event here quantifies
over certificates.

The only conditional input is `WeightedInternalEvaluationInput`
(SV-12.13 / Proposition 12.11 with 12.16: joint Borel measurability of actual
weighted internal endpoint costs on the local data carrier).
-/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric.S17

section LocalEvent

variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- SV-17.20 (local version): the local admissible ordinary code domain. -/
def localAdmissibleCodes (D E : S → LSCMetric X) (w : X → ℝ) (B W : Set X) (A : ℝ) :
    Set (S × C(unitInterval, X)) :=
  {z | LocalPathAdmissible (D z.1).toExtMetric w B W A (IccExtend zero_le_one z.2) ∧
    LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2)}

/-- SV-17.20: the local admissible domain is Borel. -/
theorem measurableSet_localAdmissibleCodes (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : C(X, ℝ)) {B W : Set X}
    (hB : IsOpen B) (hW : IsOpen W) (A : ℝ) :
    MeasurableSet (localAdmissibleCodes D E w B W A) :=
  (measurableSet_localPathAdmissible D hD w hB hW A).inter
    (measurableSet_localRectifiableIn E hE hB)

/-- SV-17.20: the literal real-time activity predicate is Borel on the local
admissible domain. Activity is confined to the open `U ⊆ B`. -/
theorem measurableSet_localActive (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {B W U : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (A b c1 : ℝ) (hIE : WeightedInternalEvaluationInput E w U) :
    MeasurableSet {z : S × C(unitInterval, X) |
      z ∈ localAdmissibleCodes D E w B W A ∧
      ActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric w U b c1
        (IccExtend zero_le_one z.2)} := by
  convert (measurableSet_localAdmissibleCodes D E hD hE w.toContinuousMap hB hW A).inter
    (measurableSet_rationalActive D E hD w.toContinuousMap hU hIE b c1) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff]
  exact and_congr_right fun hz => active_interval_iff_rational_local (D z.1) (E z.1) w
    (w.continuous.comp (hvalD z.1)) (w.continuous.comp (hvalE z.1)) w.pos B U hUB b c1
    _ z.2.continuous.Icc_extend' hz.1.1 hz.2

/-- SV-17.21: strict restoration (any strict budget `r`, in particular `ε₀`
and `r_rest`) is Borel on the local admissible domain. The two former
SV-17.20 placeholders of `B_Inputs.lean` (endpoint continuity and Borel
admissibility) are discharged here; only the §12 intrinsic evaluation input
remains. -/
theorem measurableSet_localStrictRestoration (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : C(X, ℝ)) {B W : Set X}
    (hB : IsOpen B) (hW : IsOpen W) (A : ℝ) {f : X → ℝ} (hf : Continuous f)
    (buffers : ℕ → Set X) (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ B)
    (hIE : ∀ k, WeightedInternalEvaluationInput E (fun _ => 1) (buffers k)) (r : ℝ≥0∞) :
    MeasurableSet {z : S × C(unitInterval, X) |
      z ∈ localAdmissibleCodes D E w B W A ∧
      StrictRestoration (E z.1).toExtMetric f buffers r z.2} :=
  measurableSet_strictRestoration (fun s => (E s).toExtMetric) hf buffers
    (localIntrinsicEvaluation_of_weighted E buffers hIE)
    (measurableSet_localAdmissibleCodes D E hD hE w hB hW A)
    (localEndpointContinuity_of_localRectifiable E B buffers hbuf hbufB _
      (fun _ hz => hz.2)) r

/-- SV-17.21: the hybrid code domain for `n` insertions. Incidences and
confinement are literal; the original path is locally admissible; the
assembled path is locally `E`-rectifiable in the target connection region
`Bt` (needed only for endpoint continuity of restoration costs; inserted
images in other regions are not charged). -/
def localHybridDomain (D E : S → LSCMetric X) (w : X → ℝ) (B W Bt : Set X) (A : ℝ)
    {n : ℕ} (other : Fin n → Set X) : Set (S × FiniteHybridCode X n) :=
  {z | HybridIncidences z.2 ∧ HybridConfined other z.2 ∧
    (z.1, hybridOriginal z.2) ∈ localAdmissibleCodes D E w B W A ∧
    LocalRectifiableIn (E z.1).toExtMetric Bt (IccExtend zero_le_one (hybridAssembled z.2))}

/-- The hybrid restoration obligation: unless the *original* path is active,
the assembled hybrid has a strict inactive restoration; it always has a strict
general restoration. -/
def localHybridObligation (D E : S → LSCMetric X) (w : X → ℝ) (U : Set X) (b c1 : ℝ)
    (f : X → ℝ) (buffers : ℕ → Set X) (rInactive rGeneral : ℝ≥0∞) {n : ℕ} :
    Set (S × FiniteHybridCode X n) :=
  {z | (ActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric w U b c1
      (IccExtend zero_le_one (hybridOriginal z.2)) ∨
      StrictRestoration (E z.1).toExtMetric f buffers rInactive (hybridAssembled z.2)) ∧
    StrictRestoration (E z.1).toExtMetric f buffers rGeneral (hybridAssembled z.2)}

/-- The ordinary-path obligation of the working event. -/
def localPathObligation (D E : S → LSCMetric X) (w : X → ℝ) (U : Set X) (b c1 : ℝ)
    (f : X → ℝ) (buffers : ℕ → Set X) (rInactive rGeneral : ℝ≥0∞) :
    Set (S × C(unitInterval, X)) :=
  {z | (ActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric w U b c1
      (IccExtend zero_le_one z.2) ∨
      StrictRestoration (E z.1).toExtMetric f buffers rInactive z.2) ∧
    StrictRestoration (E z.1).toExtMetric f buffers rGeneral z.2}

/-- Arm codes: a continuous curve and a real clock constant. -/
abbrev ArmCode (X : Type*) [TopologicalSpace X] := C(unitInterval, X) × ℝ

/-- The insertion obligation: the actual weighted internal `D`-cost, in the
insertion region `Ui`, between the collector contact `P(0)` of the incoming
code and the contact `Q(1)` of the outgoing code is `< a/2`. -/
def localInsertionObligation (D : S → LSCMetric X) (w : X → ℝ) (Ui : Set X) (a : ℝ) :
    Set (S × (ArmCode X × ArmCode X)) :=
  {z | (D z.1).toExtMetric.weightedDistOn w Ui (z.2.1.1 0, z.2.2.1 1) <
    ENNReal.ofReal (a / 2)}

/-- SV-17.22: the fixed-profile local working event. Its only coordinates are
the local data; every code sort is quantified universally. -/
def localWorkingEvent (D E : S → LSCMetric X) (w : X → ℝ) (f : X → ℝ)
    (B W U Bt Ui : Set X) (A b c1 a : ℝ) (buffers : ℕ → Set X)
    (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (eligible : Set (S × (ArmCode X × ArmCode X))) : Set S :=
  {s | (∀ P : C(unitInterval, X), (s, P) ∈ localAdmissibleCodes D E w B W A →
        (s, P) ∈ localPathObligation D E w U b c1 f buffers rInactive rGeneral) ∧
    (∀ n (c : FiniteHybridCode X n), (s, c) ∈ localHybridDomain D E w B W Bt A (other n) →
        (s, c) ∈ localHybridObligation D E w U b c1 f buffers rInactive rGeneral) ∧
    (∀ p : ArmCode X × ArmCode X, (s, p) ∈ eligible →
        (s, p) ∈ localInsertionObligation D w Ui a)}

/-- Measurability of the hybrid domain. -/
theorem measurableSet_localHybridDomain (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : C(X, ℝ)) {B W Bt : Set X}
    (hB : IsOpen B) (hW : IsOpen W) (hBt : IsOpen Bt) (A : ℝ) {n : ℕ}
    {other : Fin n → Set X} (hother : ∀ i, IsOpen (other i)) :
    MeasurableSet (localHybridDomain D E w B W Bt A other) := by
  have horig : Measurable (fun z : S × FiniteHybridCode X n => (z.1, hybridOriginal z.2)) :=
    measurable_fst.prodMk (by fun_prop)
  have hass : Measurable (fun z : S × FiniteHybridCode X n => (z.1, hybridAssembled z.2)) :=
    measurable_fst.prodMk (by fun_prop)
  exact (isClosed_hybridIncidences.measurableSet.preimage measurable_snd).inter
    (((isOpen_hybridConfined hother).measurableSet.preimage measurable_snd).inter
      (((measurableSet_localAdmissibleCodes D E hD hE w hB hW A).preimage horig).inter
        ((measurableSet_localRectifiableIn E hE hBt).preimage hass)))

/-- SV-17.21: on the hybrid domain the hybrid obligation is Borel. -/
theorem measurableSet_localHybridObligation (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {B W U Bt : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (hBt : IsOpen Bt) (A b c1 : ℝ) (hIE : WeightedInternalEvaluationInput E w U)
    {f : X → ℝ} (hf : Continuous f) (buffers : ℕ → Set X)
    (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ Bt)
    (hIE1 : ∀ k, WeightedInternalEvaluationInput E (fun _ => 1) (buffers k))
    (rInactive rGeneral : ℝ≥0∞) {n : ℕ}
    {other : Fin n → Set X} (hother : ∀ i, IsOpen (other i)) :
    MeasurableSet (localHybridDomain D E w B W Bt A other ∩
      localHybridObligation D E w U b c1 f buffers rInactive rGeneral) := by
  -- the restoration domain for the assembled path: local `E`-rectifiability in `Bt`
  let dom : Set (S × C(unitInterval, X)) :=
    {z | LocalRectifiableIn (E z.1).toExtMetric Bt (IccExtend zero_le_one z.2)}
  have hdom : MeasurableSet dom := measurableSet_localRectifiableIn E hE hBt
  have hcont : LocalEndpointContinuityInput (fun s => (E s).toExtMetric) buffers dom :=
    localEndpointContinuity_of_localRectifiable E Bt buffers hbuf hbufB dom (fun _ hz => hz)
  have heval := localIntrinsicEvaluation_of_weighted E buffers hIE1
  have hrest (r : ℝ≥0∞) := measurableSet_strictRestoration (fun s => (E s).toExtMetric) hf
    buffers heval hdom hcont r
  have horig : Measurable (fun z : S × FiniteHybridCode X n => (z.1, hybridOriginal z.2)) :=
    measurable_fst.prodMk (by fun_prop)
  have hass : Measurable (fun z : S × FiniteHybridCode X n => (z.1, hybridAssembled z.2)) :=
    measurable_fst.prodMk (by fun_prop)
  have hact := (measurableSet_localActive D E hD hE w hvalD hvalE hB hW hU hUB A b c1 hIE).preimage
    horig
  have hdomH := measurableSet_localHybridDomain D E hD hE w.toContinuousMap hB hW hBt A hother
  convert hdomH.inter ((hact.union ((hrest rInactive).preimage hass)).inter
    ((hrest rGeneral).preimage hass)) using 1
  ext z
  simp only [localHybridDomain, localHybridObligation, dom, mem_inter_iff, mem_ofPred_eq,
    mem_preimage, mem_union]
  constructor
  · rintro ⟨⟨hi, hc, hadm, hloc⟩, hor, hgen⟩
    refine ⟨⟨hi, hc, hadm, hloc⟩, ?_, hloc, hgen⟩
    rcases hor with h | h
    · exact Or.inl ⟨hadm, h⟩
    · exact Or.inr ⟨hloc, h⟩
  · rintro ⟨⟨hi, hc, hadm, hloc⟩, hor, -, hgen⟩
    refine ⟨⟨hi, hc, hadm, hloc⟩, ?_, hgen⟩
    rcases hor with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2

/-- SV-17.22: the insertion obligation is Borel (no insertion path is chosen). -/
theorem measurableSet_localInsertionObligation (D : S → LSCMetric X) (w : X → ℝ)
    {Ui : Set X} (hIE : WeightedInternalEvaluationInput D w Ui) (a : ℝ) :
    MeasurableSet (localInsertionObligation D w Ui a) := by
  have h0 : Measurable (fun z : S × (ArmCode X × ArmCode X) => z.2.1.1 0) :=
    (continuous_eval_const (0 : unitInterval)).measurable.comp measurable_snd.fst.fst
  have h1 : Measurable (fun z : S × (ArmCode X × ArmCode X) => z.2.2.1 1) :=
    (continuous_eval_const (1 : unitInterval)).measurable.comp measurable_snd.snd.fst
  have hev : Measurable (fun z : S × (ArmCode X × ArmCode X) =>
      (z.1, (z.2.1.1 0, z.2.2.1 1))) := measurable_fst.prodMk (h0.prodMk h1)
  have hcost : Measurable (fun z : S × (ArmCode X × ArmCode X) =>
      (D z.1).toExtMetric.weightedDistOn w Ui (z.2.1.1 0, z.2.2.1 1)) := by
    change Measurable ((fun p : S × (X × X) =>
      (D p.1).toExtMetric.weightedDistOn w Ui p.2) ∘
      (fun z : S × (ArmCode X × ArmCode X) => (z.1, (z.2.1.1 0, z.2.2.1 1))))
    exact hIE.comp hev
  exact measurableSet_lt hcost measurable_const

/-- SV-17.22: the local working event is universally measurable. -/
theorem localWorkingEvent_universallyMeasurable [StandardBorelSpace S] [CompleteSpace X]
    (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {f : X → ℝ} (hf : Continuous f)
    {B W U Bt Ui : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (hBt : IsOpen Bt) (A b c1 a : ℝ)
    (buffers : ℕ → Set X) (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ B)
    (hbufBt : ∀ k, buffers k ⊆ Bt)
    (hIE : WeightedInternalEvaluationInput E w U)
    (hIE1 : ∀ k, WeightedInternalEvaluationInput E (fun _ => 1) (buffers k))
    (hID : WeightedInternalEvaluationInput D w Ui)
    (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (hother : ∀ n i, IsOpen (other n i))
    {eligible : Set (S × (ArmCode X × ArmCode X))} (helig : MeasurableSet eligible) :
    LQGMetric.UMeasurableSet (localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers
      rInactive rGeneral other eligible) := by
  have : PolishSpace C(unitInterval, X) := LQGMetric.polishSpace_continuousMap unitInterval X
  have hadm := measurableSet_localAdmissibleCodes D E hD hE w.toContinuousMap hB hW A
  have hact := measurableSet_localActive D E hD hE w hvalD hvalE hB hW hU hUB A b c1 hIE
  have hrest (r : ℝ≥0∞) := measurableSet_localStrictRestoration D E hD hE w.toContinuousMap
    hB hW A hf buffers hbuf hbufB hIE1 r
  -- ordinary paths: the Borel relation `adm → obligation`, intersected with the domain
  have hpath : MeasurableSet ((localAdmissibleCodes D E w B W A)ᶜ ∪
      ({z | z ∈ localAdmissibleCodes D E w B W A ∧
        ActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric w U b c1
          (IccExtend zero_le_one z.2)} ∪
       {z | z ∈ localAdmissibleCodes D E w B W A ∧
        StrictRestoration (E z.1).toExtMetric f buffers rInactive z.2}) ∩
       {z | z ∈ localAdmissibleCodes D E w B W A ∧
        StrictRestoration (E z.1).toExtMetric f buffers rGeneral z.2}) :=
    hadm.compl.union ((hact.union (hrest rInactive)).inter (hrest rGeneral))
  have hP := LQGMetric.UMeasurableSet.setOf_forall hpath
  -- hybrid codes, one standard-Borel product sort for each number of insertions
  have hH (n : ℕ) := LQGMetric.UMeasurableSet.setOf_forall
    ((measurableSet_localHybridDomain D E hD hE w.toContinuousMap hB hW hBt A
      (hother n)).compl.union
      (measurableSet_localHybridObligation D E hD hE w hvalD hvalE hB hW hU hUB hBt A b c1
        hIE hf buffers hbuf hbufBt hIE1 rInactive rGeneral (hother n)))
  have hI := LQGMetric.UMeasurableSet.setOf_forall
    (helig.compl.union (measurableSet_localInsertionObligation D w hID a))
  convert hP.inter ((LQGMetric.UMeasurableSet.iInter hH).inter hI) using 1
  ext s
  simp only [localWorkingEvent, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union,
    mem_compl_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun P => ?_, fun n c => ?_, fun p => ?_⟩
    · by_cases hz : (s, P) ∈ localAdmissibleCodes D E w B W A
      · obtain ⟨hor, hgen⟩ := h1 P hz
        refine Or.inr ⟨?_, hz, hgen⟩
        rcases hor with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
      · exact Or.inl hz
    · by_cases hz : (s, c) ∈ localHybridDomain D E w B W Bt A (other n)
      · exact Or.inr ⟨hz, h2 n c hz⟩
      · exact Or.inl hz
    · by_cases hz : (s, p) ∈ eligible
      · exact Or.inr (h3 p hz)
      · exact Or.inl hz
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun P hz => ?_, fun n c hz => ?_, fun p hz => ?_⟩
    · rcases h1 P with h | ⟨hor, -, hgen⟩
      · exact (h hz).elim
      · refine ⟨?_, hgen⟩
        rcases hor with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
    · rcases h2 n c with h | ⟨-, h⟩
      · exact (h hz).elim
      · exact h
    · rcases h3 p with h | h
      · exact (h hz).elim
      · exact h

/-- SV-17.22: the pullback of the local working event by an a.e.-measurable
local metric-data map is null-measurable for the local law (completion of
the local field sigma field itself). -/
theorem localWorkingEvent_local [StandardBorelSpace S] [CompleteSpace X]
    (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {f : X → ℝ} (hf : Continuous f)
    {B W U Bt Ui : Set X} (hB : IsOpen B) (hW : IsOpen W) (hU : IsOpen U) (hUB : U ⊆ B)
    (hBt : IsOpen Bt) (A b c1 a : ℝ)
    (buffers : ℕ → Set X) (hbuf : ∀ k, IsOpen (buffers k)) (hbufB : ∀ k, buffers k ⊆ B)
    (hbufBt : ∀ k, buffers k ⊆ Bt)
    (hIE : WeightedInternalEvaluationInput E w U)
    (hIE1 : ∀ k, WeightedInternalEvaluationInput E (fun _ => 1) (buffers k))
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
    (localWorkingEvent_universallyMeasurable D E hD hE w hvalD hvalE hf hB hW hU hUB hBt
      A b c1 a buffers hbuf hbufB hbufBt hIE hIE1 hID rInactive rGeneral other hother helig)
    hdata

end LocalEvent

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.measurableSet_localAdmissibleCodes
#print axioms PositiveQMetric.S17.measurableSet_localActive
#print axioms PositiveQMetric.S17.measurableSet_localStrictRestoration
#print axioms PositiveQMetric.S17.measurableSet_localHybridObligation
#print axioms PositiveQMetric.S17.measurableSet_localInsertionObligation
#print axioms PositiveQMetric.S17.localWorkingEvent_universallyMeasurable
#print axioms PositiveQMetric.S17.localWorkingEvent_local
