import PositiveQMetric.S20.S20I1I2Annular

/-!
# S20-I1I2 (I2): measurability of the annular working events (SV-20.22, annular reads)

SV-20.22 (`S20/B_22.lean`) proves that §20's working events are measurable in the completion,
by coding paths and chronological measures on Polish code spaces and testing the contract at
rational times. Its proof is parametric in the working region `W`, which there serves both as the
endpoint/own-charge region and as the region of the two metric reads. This file runs the same
argument with the two roles separated (`W` for endpoints and own charge, `Wi ⊆ W` for the reads),
reusing B_22's rational tests, code measures, outward moves and Borel evaluations:

* `S20I2RatActiveA`, `S20I2CodedContractA`, `s20i2_contractA_iff_coded`;
* `s20i2CodedRelationA`, `s20i2_measurableSet_codedRelationA`;
* `s20i2_nullMeasurableSet_successEventA` (the analogue of `S20.nullMeasurableSet_successEvent`);
* `s20i2_worksA_nullMeasurable`: the annular working event of every pure profile on `s20chO` is
  null-measurable for the pinned law, from the strongness of the two rules and the upper
  comparison input `S21UpperComparisonInput` of `s20_prop1342_atLabels`.

The named input of I2 then shrinks to its probability clause, `S20AnnularCoverInput`, and the final
statements `s20_prop1342_atLabels_local` / `s20_prop1342_atLabels_localClause` take
only that input besides the hypotheses `s20_prop1342_atLabels` already has.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-! ### Rational tests for the annular contract -/

/-- Rational-time annular active alternative (`S20.RatLocalActive` with the shortcut read in
`Wi` and the own charge in `W`). -/
def S20I2RatActiveA {X : Type*} (E : ExtMetric X) (w : X → ℝ) (U W Wi : Set X)
    (c b : ℝ) (P : ℝ → X) (M : ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ q < r ∧ (r : ℝ) ≤ 1 ∧ P q ∈ U ∧ P r ∈ U ∧
    ENNReal.ofReal b < M q r ∧
    E.weightedDistOn w Wi (P q, P r) < ENNReal.ofReal c * M q r ∧
    ∃ u v : ℚ, q ≤ u ∧ u ≤ v ∧ v ≤ r ∧ MapsTo P (Icc (u : ℝ) v) W ∧
      ENNReal.ofReal b < M u v

theorem S20I2RatActiveA.toActive {X : Type*} {E : ExtMetric X} {w : X → ℝ} {U W Wi : Set X}
    {c b : ℝ} {P : ℝ → X} {μ : Measure ℝ}
    (h : S20I2RatActiveA E w U W Wi c b P (fun a t => μ (Icc a t))) :
    S20I2ActiveA E w U W Wi c b P μ := by
  obtain ⟨q, r, hq, hqr, hr, hqU, hrU, hmass, hcost, u, v, hqu, huv, hvr, hW, hcharge⟩ := h
  exact ⟨q, r, hq, by exact_mod_cast hqr, hr, hqU, hrU, hmass, hcost, u, v,
    by exact_mod_cast hqu, by exact_mod_cast huv, by exact_mod_cast hvr, hW, hcharge⟩

theorem s20i2_ratActiveA_congr {X : Type*} {E : ExtMetric X} {w : X → ℝ} {U W Wi : Set X}
    {c b : ℝ} {P Q : ℝ → X} {M N : ℝ → ℝ → ℝ≥0∞} (hPQ : EqOn P Q (Icc 0 1))
    (hMN : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → M a b = N a b)
    (h : S20I2RatActiveA E w U W Wi c b P M) : S20I2RatActiveA E w U W Wi c b Q N := by
  obtain ⟨q, r, hq, hqr, hr, hqU, hrU, hmass, hcost, u, v, hqu, huv, hvr, hW, hcharge⟩ := h
  have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
  have hqu' : (q : ℝ) ≤ u := by exact_mod_cast hqu
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hvr' : (v : ℝ) ≤ r := by exact_mod_cast hvr
  have hqI : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq, hqr'.trans hr⟩
  have hrI : (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq.trans hqr', hr⟩
  refine ⟨q, r, hq, hqr, hr, (hPQ hqI) ▸ hqU, (hPQ hrI) ▸ hrU,
    (hMN q r hq hqr' hr) ▸ hmass, ?_, u, v, hqu, huv, hvr, ?_, ?_⟩
  · rw [← hPQ hqI, ← hPQ hrI, ← hMN q r hq hqr' hr]
    exact hcost
  · intro s hs
    rw [← hPQ ⟨hq.trans (hqu'.trans hs.1), hs.2.trans (hvr'.trans hr)⟩]
    exact hW hs
  · rw [← hMN u v (hq.trans hqu') huv' (hvr'.trans hr)]
    exact hcharge

/-- The coded annular contract: curve codes and distribution-function codes, rational tests. -/
def S20I2CodedContractA {X : Type*} [TopologicalSpace X] (E D : ExtMetric X) (w f : X → ℝ)
    (U W Wi : Set X) (c b ε : ℝ) : Prop :=
  ∀ (γ : C(unitInterval, X)) (F : C(unitInterval, ℝ)), Monotone F →
    S20.RatDomination D w U (IccExtend zero_le_one γ) (S20.codeMass F) →
    IccExtend zero_le_one γ 0 ∉ W → IccExtend zero_le_one γ 1 ∉ W →
    (∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s)) →
    S20I2RatActiveA E w U W Wi c b (IccExtend zero_le_one γ) (S20.codeMass F) ∨
      S20.RatLocalInactive E U Wi f ε (IccExtend zero_le_one γ)

/-- The coded annular contract implies the annular contract (as `S20.local_of_codedContract`). -/
theorem s20i2_contractA_of_coded {X : Type*} [TopologicalSpace X] {E D : ExtMetric X}
    {w f : X → ℝ} {U W Wi : Set X} (hUWi : U ⊆ Wi) {c b ε : ℝ}
    (h : S20I2CodedContractA E D w f U W Wi c b ε) : S20I2ContractA E D w f U W Wi c b ε := by
  intro P μ hc hadm h0 h1 hvis
  obtain ⟨hfin, hnull, -, hdom⟩ := hadm
  let γ : C(unitInterval, X) := ⟨fun t => P t, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hEq : EqOn P (IccExtend zero_le_one γ) (Icc 0 1) := fun s hs =>
    (IccExtend_of_mem zero_le_one γ hs).symm
  have hMN : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Icc a b) = S20.codeMass (S20.cdfCode μ) a b :=
    fun a b ha hab hb => S20.measure_Icc_eq_codeMass μ ha hab hb
  have hrat : S20.RatDomination D w U P (fun a b => μ (Icc a b)) :=
    fun q r hq hqr hr hPU => hdom q r hq (by exact_mod_cast hqr) hr hPU
  have h0' : IccExtend zero_le_one γ 0 ∉ W := by
    rw [← hEq ⟨le_rfl, zero_le_one⟩]; exact h0
  have h1' : IccExtend zero_le_one γ 1 ∉ W := by
    rw [← hEq ⟨zero_le_one, le_rfl⟩]; exact h1
  have hvis' : ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s) := by
    obtain ⟨s, hs, hfs⟩ := hvis
    exact ⟨s, hs, by rwa [← hEq hs]⟩
  rcases h γ (S20.cdfCode μ) (S20.cdfCode_monotone μ) (S20.ratDomination_congr hEq hMN hrat)
      h0' h1' hvis' with hA | hI
  · exact Or.inl (s20i2_ratActiveA_congr hEq.symm
      (fun a b ha hab hb => (hMN a b ha hab hb).symm) hA).toActive
  · exact Or.inr ((S20.ratLocalInactive_congr hEq.symm hI).toLocal hUWi)

/-- Under `E ≤ C·D`, a positive lower weight bound in `U` and `w ≤ 1` in `Wi`, the annular
contract implies its coded rational form (as `S20.codedContract_of_local`). -/
theorem s20i2_coded_of_contractA {X : Type*} [MetricSpace X] (E D : LSCMetric X)
    {w f : X → ℝ} {U W Wi : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUWi : U ⊆ Wi)
    (hWiW : Wi ⊆ W) {m C : ℝ} (hm : 0 < m) (hmw : ∀ x ∈ U, m ≤ w x)
    (hw1 : ∀ x ∈ Wi, w x ≤ 1)
    (hcmp : ∀ x y, E.toExtMetric (x, y) ≤ ENNReal.ofReal C * D.toExtMetric (x, y))
    {c b ε : ℝ}
    (h : S20I2ContractA E.toExtMetric D.toExtMetric w f U W Wi c b ε) :
    S20I2CodedContractA E.toExtMetric D.toExtMetric w f U W Wi c b ε := by
  intro γ F hF hdom h0 h1 hvis
  set P : ℝ → X := IccExtend zero_le_one γ with hPdef
  have hP : Continuous P := γ.continuous.Icc_extend'
  set μ : Measure ℝ := S20.codeMeasure F hF with hμdef
  have hμM : ∀ a b, μ (Icc a b) = S20.codeMass F a b := S20.codeMeasure_Icc F hF
  have hdomμ : S20.RatDomination D.toExtMetric w U P (fun a b => μ (Icc a b)) := by
    intro q r hq hqr hr hPU
    change D.toExtMetric.weightedLen w P q r ≤ μ (Icc (q : ℝ) r)
    rw [hμM]
    exact hdom q r hq hqr hr hPU
  have hadm : S20.ChronologicalAdmissible D.toExtMetric w U P μ :=
    ⟨inferInstance, inferInstance, S20.codeMeasure_compl F hF,
      S20.domination_of_rat D.toExtMetric w hU hP μ hdomμ⟩
  have hloc := S20.localRectifiable_of_admissible E.toExtMetric D.toExtMetric hadm hm hmw hcmp
  rcases h P μ hP.continuousOn hadm h0 h1 hvis with hA | hI
  · left
    obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, u, v, hau, huv, hvt, hWuv, hcharge⟩ := hA
    have ha0 : 0 < a := lt_of_le_of_ne ha (by
      rintro rfl
      exact h0 (hWiW (hUWi haU)))
    have ht1 : t < 1 := lt_of_le_of_ne ht (by
      rintro rfl
      exact h1 (hWiW (hUWi htU)))
    obtain ⟨q, r, hq0, hqa, htr, hr1, hqU, hrU, hqrcost⟩ := S20.exists_rat_outward E w hU hUWi
      hw1 hP hloc ⟨ha0, hat.trans ht1⟩ ⟨ha0.trans hat, ht1⟩ haU htU hcost
    have hmono : μ (Icc a t) ≤ μ (Icc (q : ℝ) r) :=
      measure_mono (Icc_subset_Icc hqa.le htr.le)
    obtain ⟨u', v', hu'0, hu'u, hvv', hv'1, hqu', hv'r, hu'v'W⟩ :=
      S20.exists_rat_outer_near hP hW (ha.trans hau) huv (hvt.trans ht) hWuv
        (show (q : ℝ) < u from hqa.trans_le hau) (show v < r from hvt.trans_lt htr)
    refine ⟨q, r, hq0, by exact_mod_cast hqa.trans (hat.trans htr), hr1, hqU, hrU,
      ?_, ?_, u', v', by exact_mod_cast hqu'.le, by exact_mod_cast hu'u.trans (huv.trans hvv'),
      by exact_mod_cast hv'r.le, hu'v'W, ?_⟩
    · rw [← hμM]; exact hmass.trans_le hmono
    · rw [← hμM]; exact hqrcost.trans_le (mul_le_mul' le_rfl hmono)
    · rw [← hμM]
      exact hcharge.trans_le (measure_mono (Icc_subset_Icc hu'u hvv'))
  · right
    obtain ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hbr, hcost⟩ := hI
    rw [S20.internal_eq_weightedDistOn_one] at hcost
    have ha0 : 0 < a := lt_of_le_of_ne ha (by
      rintro rfl
      exact h0 (hWiW haW))
    have ht1 : t < 1 := lt_of_le_of_ne ht (by
      rintro rfl
      exact h1 (hWiW htW))
    obtain ⟨q, r, hq0, hqa, htr, hr1, hqU, hrU, hqrcost⟩ := S20.exists_rat_outward E
      (fun _ => 1) hU hUWi (fun _ _ => le_rfl) hP hloc ⟨ha0, hat.trans ht1⟩
      ⟨ha0.trans hat, ht1⟩ haU htU hcost
    refine ⟨q, r, hq0, by exact_mod_cast hqa.trans (hat.trans htr), hr1, hqU, hrU, ?_, hqrcost⟩
    intro s hs hfs
    exact Icc_subset_Icc hqa.le htr.le (hbr s hs hfs)

theorem s20i2_contractA_iff_coded {X : Type*} [MetricSpace X] (E D : LSCMetric X)
    {w f : X → ℝ} {U W Wi : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUWi : U ⊆ Wi)
    (hWiW : Wi ⊆ W) {m C : ℝ} (hm : 0 < m) (hmw : ∀ x ∈ U, m ≤ w x)
    (hw1 : ∀ x ∈ Wi, w x ≤ 1)
    (hcmp : ∀ x y, E.toExtMetric (x, y) ≤ ENNReal.ofReal C * D.toExtMetric (x, y))
    (c b ε : ℝ) :
    S20I2ContractA E.toExtMetric D.toExtMetric w f U W Wi c b ε ↔
      S20I2CodedContractA E.toExtMetric D.toExtMetric w f U W Wi c b ε :=
  ⟨s20i2_coded_of_contractA E D hU hW hUWi hWiW hm hmw hw1 hcmp, s20i2_contractA_of_coded hUWi⟩

/-! ### The Borel coded relation -/

section Borel
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The per-code annular relation `admissible → active ∨ inactive`. -/
def s20i2CodedRelationA (E D : S → LSCMetric X) (w f : X → ℝ) (U W Wi : Set X) (c b ε : ℝ) :
    Set (S × S20.ChronoCode X) :=
  {z | Monotone z.2.2 →
      S20.RatDomination (D z.1).toExtMetric w U (IccExtend zero_le_one z.2.1)
        (S20.codeMass z.2.2) →
      IccExtend zero_le_one z.2.1 0 ∉ W → IccExtend zero_le_one z.2.1 1 ∉ W →
      (∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one z.2.1 s)) →
      S20I2RatActiveA (E z.1).toExtMetric w U W Wi c b (IccExtend zero_le_one z.2.1)
          (S20.codeMass z.2.2) ∨
        S20.RatLocalInactive (E z.1).toExtMetric U Wi f ε (IccExtend zero_le_one z.2.1)}

/-- The annular coded relation is Borel (as `S20.measurableSet_codedRelation`). -/
theorem s20i2_measurableSet_codedRelationA (E D : S → LSCMetric X) (hD : Measurable D)
    (w : C(X, ℝ)) {f : X → ℝ} (hf : Continuous f) {U W Wi : Set X} (hU : IsOpen U)
    (hW : IsOpen W) (hIE : S17.WeightedInternalEvaluationInput E w Wi)
    (hIE1 : S17.WeightedInternalEvaluationInput E (fun _ => 1) Wi) (c b ε : ℝ) :
    MeasurableSet (s20i2CodedRelationA E D w f U W Wi c b ε) := by
  have hmono : MeasurableSet {z : S × S20.ChronoCode X | Monotone z.2.2} :=
    S20.isClosed_monotone_code.measurableSet.preimage measurable_snd.snd
  have hinside (V : Set X) (hV : IsOpen V) (a b : ℝ) :
      MeasurableSet {z : S × S20.ChronoCode X |
        MapsTo (IccExtend zero_le_one z.2.1) (Icc a b) V} :=
    (S17.isOpen_pathImageIn hV a b).measurableSet.preimage measurable_snd.fst
  have hpt (V : Set X) (hV : MeasurableSet V) (t : ℝ) :
      MeasurableSet {z : S × S20.ChronoCode X | IccExtend zero_le_one z.2.1 t ∈ V} :=
    hV.preimage (S20.measurable_chrono_eval t)
  have hdom : MeasurableSet {z : S × S20.ChronoCode X |
      S20.RatDomination (D z.1).toExtMetric w U (IccExtend zero_le_one z.2.1)
        (S20.codeMass z.2.2)} := by
    unfold S20.RatDomination
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun q => ?_
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun r => ?_
    exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp ((MeasurableSet.const _).imp
      ((hinside U hU q r).imp (measurableSet_le (S20.measurable_chrono_weightedLen D hD w q r)
        (S20.measurable_chrono_codeMass q r)))))
  have hvis : MeasurableSet {z : S × S20.ChronoCode X |
      ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one z.2.1 s)} :=
    (S20.isOpen_visits hf).measurableSet.preimage measurable_snd.fst
  have hact : MeasurableSet {z : S × S20.ChronoCode X |
      S20I2RatActiveA (E z.1).toExtMetric w U W Wi c b (IccExtend zero_le_one z.2.1)
        (S20.codeMass z.2.2)} := by
    unfold S20I2RatActiveA
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => ?_
    simp only [ofPred_and, ofPred_exists]
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((hpt U hU.measurableSet q).inter
      ((hpt U hU.measurableSet r).inter ((measurableSet_lt measurable_const
        (S20.measurable_chrono_codeMass q r)).inter ((measurableSet_lt
        (S20.measurable_chrono_cost E w Wi hIE q r)
        (measurable_const.mul (S20.measurable_chrono_codeMass q r))).inter ?_))))))
    refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((hinside W hW u v).inter
        (measurableSet_lt measurable_const (S20.measurable_chrono_codeMass u v)))))
  have hinact : MeasurableSet {z : S × S20.ChronoCode X |
      S20.RatLocalInactive (E z.1).toExtMetric U Wi f ε (IccExtend zero_le_one z.2.1)} := by
    unfold S20.RatLocalInactive
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => ?_
    simp only [ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((hpt U hU.measurableSet q).inter
      ((hpt U hU.measurableSet r).inter
        (((S20.isClosed_bracket hf q r).measurableSet.preimage measurable_snd.fst).inter
        (measurableSet_lt (S20.measurable_chrono_cost E (fun _ => 1) Wi hIE1 q r)
          measurable_const))))))
  exact hmono.imp (hdom.imp ((hpt W hW.measurableSet 0).compl.imp
    ((hpt W hW.measurableSet 1).compl.imp (hvis.imp (hact.union hinact)))))

omit [MeasurableSpace S] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem s20i2_forall_codedRelationA_iff (E D : S → LSCMetric X) (w f : X → ℝ)
    (U W Wi : Set X) (c b ε : ℝ) (s : S) :
    (∀ z : S20.ChronoCode X, (s, z) ∈ s20i2CodedRelationA E D w f U W Wi c b ε) ↔
      S20I2CodedContractA (E s).toExtMetric (D s).toExtMetric w f U W Wi c b ε :=
  ⟨fun h γ F => h (γ, F), fun h z => h z.1 z.2⟩

end Borel

/-! ### Completed-local measurability of the annular success event -/

section Success
variable {S X : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The annular success event of one profile weight `w` with support function `f`. -/
def s20i2SuccessEventA (E D : S → LSCMetric X) (w f : X → ℝ) (K : Set C(unitInterval, X))
    (U W Wi : Set X) (g c b ε : ℝ) : Set S :=
  {s | S20.InsertionGain (D s).toExtMetric w (S20.CodedCrossing K) g ∧
    S20I2ContractA (E s).toExtMetric (D s).toExtMetric w f U W Wi c b ε}

/-- On the comparison event the annular success event is universally measurable (as
`S20.uMeasurableSet_comparison_inter_success`). -/
theorem s20i2_uMeasurableSet_comparison_inter_successA (E D : S → LSCMetric X)
    (hE : Measurable E) (hD : Measurable D) (C : ℝ) (w : C(X, ℝ)) {f : X → ℝ}
    (hf : Continuous f) {K : Set C(unitInterval, X)} (hK : MeasurableSet K)
    {U W Wi : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUWi : U ⊆ Wi) (hWiW : Wi ⊆ W)
    {m : ℝ} (hm : 0 < m) (hmw : ∀ x ∈ U, m ≤ w x) (hw1 : ∀ x ∈ Wi, w x ≤ 1)
    (hIE : S17.WeightedInternalEvaluationInput E w Wi)
    (hIE1 : S17.WeightedInternalEvaluationInput E (fun _ => 1) Wi) (g c b ε : ℝ) :
    LQGMetric.UMeasurableSet
      (S20.ComparisonEvent E D C ∩ s20i2SuccessEventA E D w f K U W Wi g c b ε) := by
  have : PolishSpace C(unitInterval, X) := LQGMetric.polishSpace_continuousMap unitInterval X
  have : PolishSpace C(unitInterval, ℝ) := LQGMetric.polishSpace_continuousMap unitInterval ℝ
  have hdata : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
    (hD.comp measurable_fst).prodMk measurable_snd
  have hlen : Measurable (fun z : S × C(unitInterval, X) =>
      (D z.1).toExtMetric.len (IccExtend zero_le_one z.2) 0 1) := by
    change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
      z.1.toExtMetric.len (IccExtend zero_le_one z.2) 0 1) ∘
        (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
    exact (S17.measurable_pathLength 0 1).comp hdata
  have hwl : Measurable (fun z : S × C(unitInterval, X) =>
      (D z.1).toExtMetric.weightedLen w (IccExtend zero_le_one z.2) 0 1) := by
    change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
      z.1.toExtMetric.weightedLen w (IccExtend zero_le_one z.2) 0 1) ∘
        (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
    exact (S17.measurable_weightedPathLength w 0 1).comp hdata
  have hIGrel : MeasurableSet (S20.insertionRelation D w K g) :=
    (hK.preimage measurable_snd).imp ((measurableSet_lt hlen measurable_const).imp
      (measurableSet_le (hwl.add measurable_const) hlen))
  have hIG := LQGMetric.UMeasurableSet.setOf_forall hIGrel
  have hCT := LQGMetric.UMeasurableSet.setOf_forall
    (s20i2_measurableSet_codedRelationA E D hD w hf hU hW hIE hIE1 c b ε)
  have hG := S20.uMeasurableSet_comparisonEvent E D hE hD C
  have heq : S20.ComparisonEvent E D C ∩ s20i2SuccessEventA E D w f K U W Wi g c b ε =
      S20.ComparisonEvent E D C ∩ ({s | ∀ γ, (s, γ) ∈ S20.insertionRelation D w K g} ∩
        {s | ∀ z, (s, z) ∈ s20i2CodedRelationA E D w f U W Wi c b ε}) := by
    ext s
    rw [mem_inter_iff, mem_inter_iff, mem_inter_iff]
    constructor
    · rintro ⟨hs, hsucc⟩
      exact ⟨hs, (S20.forall_insertionRelation_iff D w K g s).mpr hsucc.1,
        (s20i2_forall_codedRelationA_iff E D w f U W Wi c b ε s).mpr
          ((s20i2_contractA_iff_coded (E s) (D s) hU hW hUWi hWiW hm hmw hw1 hs c b ε).mp
            hsucc.2)⟩
    · rintro ⟨hs, hig, hct⟩
      exact ⟨hs, (S20.forall_insertionRelation_iff D w K g s).mp hig,
        (s20i2_contractA_iff_coded (E s) (D s) hU hW hUWi hWiW hm hmw hw1 hs c b ε).mpr
          ((s20i2_forall_codedRelationA_iff E D w f U W Wi c b ε s).mp hct)⟩
  rw [heq]
  exact hG.inter (hIG.inter hCT)

/-- Completed-local measurability of the annular success event (as
`S20.nullMeasurableSet_successEvent`). -/
theorem s20i2_nullMeasurableSet_successEventA (E D : S → LSCMetric X)
    (hE : Measurable E) (hD : Measurable D) (C : ℝ) (w : C(X, ℝ)) {f : X → ℝ}
    (hf : Continuous f) {K : Set C(unitInterval, X)} (hK : MeasurableSet K)
    {U W Wi : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUWi : U ⊆ Wi) (hWiW : Wi ⊆ W)
    {m : ℝ} (hm : 0 < m) (hmw : ∀ x ∈ U, m ≤ w x) (hw1 : ∀ x ∈ Wi, w x ≤ 1)
    (hIE : S17.WeightedInternalEvaluationInput E w Wi)
    (hIE1 : S17.WeightedInternalEvaluationInput E (fun _ => 1) Wi) (g c b ε : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω) [IsFiniteMeasure law]
    (localData : Ω → S) (hdata : AEMeasurable localData law)
    (hae : ∀ᵐ ω ∂law, localData ω ∈ S20.ComparisonEvent E D C) :
    NullMeasurableSet (localData ⁻¹' s20i2SuccessEventA E D w f K U W Wi g c b ε) law := by
  have hA := (s20i2_uMeasurableSet_comparison_inter_successA E D hE hD C w hf hK hU hW hUWi
    hWiW hm hmw hw1 hIE hIE1 g c b ε).nullMeasurableSet_preimage hdata
  refine hA.congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hae] with ω hω
  simp only [mem_preimage, mem_inter_iff]
  exact ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩

end Success

/-! ### The annular events of §20's profiles are null-measurable -/

theorem s20i2_isOpen_Wi (d : ℕ) : IsOpen (s20i2Wi d) :=
  (isOpen_lt continuous_const (continuous_s20Rad d)).inter
    (isOpen_lt (continuous_s20Rad d) continuous_const)

theorem s20i2_isCompact_closure_Wi (d : ℕ) : IsCompact (closure (s20i2Wi d)) :=
  (s20i2_isCompact_K d).of_isClosed_subset isClosed_closure
    (closure_minimal (s20i2_Wi_sub_K d) (isClosed_le (continuous_s20Rad d) continuous_const))

theorem s20i2_U_sub_Wi (d : ℕ) : s20chU d ⊆ s20i2Wi d :=
  fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **SV-20.22 for the annular events.** For strong rules with the upper comparison input of
`s20_prop1342_atLabels`, the annular working event of every pure profile on `s20chO`, at every
gain, ratio, threshold and budget, is null-measurable for the pinned law. -/
theorem s20i2_worksA_nullMeasurable (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric))
    (f : S20.PureProfile (s20chO p.d)) (g c b ε : ℝ) :
    NullMeasurableSet {h : Distribution p.d | S20I2WorksA (Ecan h).toExtMetric
      (Dcomp h).toExtMetric p.ξ.1 (s20chU p.d) (s20W p.d) (s20i2Wi p.d)
      (S20.CodedCrossing (s20chCodes p.d)) f g c b ε} (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hEm := s18_measurable_rule hE.2.1.borel
  have hDm := s18_measurable_rule hD.2.1.borel
  obtain ⟨Cc, hCc, hcmpae⟩ := hcmp
  obtain ⟨Cm, -, hae⟩ := S20.comparisonEvent_ae_of_upperComparison Ecan Dcomp
    (id : Distribution p.d → Distribution p.d) ⟨Cc, hCc, hcmpae⟩
  obtain ⟨hcont, ⟨m, hm, hmw⟩, hw1⟩ := S20.discount_bounds f p.ξ.2.le
  let wc : C(Space p.d, ℝ) := ⟨S20.discount p.ξ.1 f.1, hcont⟩
  have hIE : S17.WeightedInternalEvaluationInput Ecan wc (s20i2Wi p.d) :=
    S17.weightedInternalEvaluationInput_exp Ecan hEm p.ξ.1 f.2.1.1.continuous
      (s20i2_isOpen_Wi p.d) (s20i2_isCompact_closure_Wi p.d)
  have hIE1 := S17.weightedInternalEvaluationInput_one_of_compactClosure Ecan hEm
    (s20i2_isOpen_Wi p.d) (s20i2_isCompact_closure_Wi p.d)
  exact s20i2_nullMeasurableSet_successEventA Ecan Dcomp hEm hDm Cm wc f.2.1.1.continuous
    s20ch_measurableSet_codes s20ch_isOpen_U s20ch_isOpen_W (s20i2_U_sub_Wi p.d)
    (s20i2_Wi_sub_W p.d) hm (fun x _ => hmw x) (fun x _ => hw1 x) hIE hIE1 g c b ε
    (normLGFLaw p.d) id aemeasurable_id hae

/-! ### The named input of I2: the probability clause alone -/

/-- **Named input (I2).** SV-20.23 for the annular contract: for every level `pr < 1` an
insertion gain and a plateau constant fixed before the budget, and for every budget `ε > 0` a
countable catalog of pure profiles on `s20chO`, each `≥ c₀` on the plateau
`s20chKpl = {17/10 ≤ ‖·‖_∞ ≤ 23/10}`, whose annular working events (`S20I2WorksA`: insertion
gain on the coded crossings, and the contract with the shortcut and the restoration read in
`Wi = {1/2 < ‖·‖_∞ < 4}`) at positive rational thresholds cover probability `> pr`. -/
def S20AnnularCoverInput (p : Parameters) (Ecan Dcomp : Rule p) (c₁ : ℝ) : Prop :=
  ∀ pr : ℝ≥0∞, pr < 1 → ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ F : Set (S20.PureProfile (s20chO p.d)), F.Countable ∧
      (∀ f ∈ F, ∀ x ∈ s20chKpl p.d, c₀ ≤ f.1 x) ∧
      pr < normLGFLaw p.d (⋃ f ∈ F, ⋃ q : {q : ℚ // 0 < q},
        {g : Distribution p.d | S20I2WorksA (Ecan g).toExtMetric (Dcomp g).toExtMetric p.ξ.1
          (s20chU p.d) (s20W p.d) (s20i2Wi p.d) (S20.CodedCrossing (s20chCodes p.d)) f gain c₁
          ((q.1 : ℚ) : ℝ) ε})

theorem s20i2_annularCatalog_of_cover (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric)) {c₁ : ℝ}
    (H : S20AnnularCoverInput p Ecan Dcomp c₁) : S20AnnularCatalogInput p Ecan Dcomp c₁ := by
  intro pr hpr
  obtain ⟨gain, c₀, hgain, hc₀, hall⟩ := H pr hpr
  refine ⟨gain, c₀, hgain, hc₀, fun ε hε => ?_⟩
  obtain ⟨F, hFc, hpl, hcov⟩ := hall ε hε
  exact ⟨F, hFc, hpl, fun f _ q => s20i2_worksA_nullMeasurable p hE hD hcmp f _ _ _ _, hcov⟩

/-- **I2, final form: Proposition 13.42 at labels with the plateau bound and a local event**,
from the hypotheses of `s20_prop1342_atLabels` that matter here (strongness, the upper comparison
input) and the one named input `S20AnnularCoverInput`. -/
theorem s20_prop1342_atLabels_local (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric)) {c₁ : ℝ}
    (H : S20AnnularCoverInput p Ecan Dcomp c₁) {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, c₀ ≤ f.1 x) ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
          S20I2LocalOn p.d (t21r5w2VB p.d 5 z r) Ev ∧
          ∀ g ∈ Ev, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d) ((s20chAff hr z).toEquiv.symm ∘ P'))
                (s21Unit p r z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).symm) (f.1 ∘ (s20chAff hr z).symm)
                (s20chAff hr z '' s20chU p.d) (s20chAff hr z '' s20W p.d) c₁
                (s21Unit p r z g * b) (s21Unit p r z g * ε) :=
  s20_prop1342_atLabels_local_annular p hE hD
    (s20i2_annularCatalog_of_cover p hE hD hcmp H) hpr

/-- **I2, the consumer's form** (field 3's tail): `T21R5W2LocalClause p 5` for the label events at
`(z, 64^j)` with marginal `1 − pr`, the plateau bound in `cubicalRadius` form, and
`T21R5S20Works`'s body, from `S20AnnularCoverInput`. -/
theorem s20_prop1342_atLabels_localClause (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric)) {c₁ : ℝ}
    (H : S20AnnularCoverInput p Ecan Dcomp c₁) {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        (∀ f ∈ profiles, ∀ y, 17 / 10 ≤ cubicalRadius y → cubicalRadius y ≤ 23 / 10 →
          c₀ ≤ f.1 y) ∧
        ∃ Ev : Space p.d → ℤ → Set (Distribution p.d),
          T21R5W2LocalClause p 5 (fun g z j => g ∈ Ev z j) (1 - pr.toReal) ∧
          ∀ (z : Space p.d) (j : ℤ), ∀ g ∈ Ev z j, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff (s20i2_pos64 j) z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d)
                  ((s20chAff (s20i2_pos64 j) z).toEquiv.symm ∘ P'))
                (s21Unit p ((64 : ℝ) ^ j) z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff (s20i2_pos64 j) z).symm)
                (f.1 ∘ (s20chAff (s20i2_pos64 j) z).symm)
                (s20chAff (s20i2_pos64 j) z '' s20chU p.d)
                (s20chAff (s20i2_pos64 j) z '' s20W p.d) c₁
                (s21Unit p ((64 : ℝ) ^ j) z g * b) (s21Unit p ((64 : ℝ) ^ j) z g * ε) :=
  s20_prop1342_atLabels_localClause_annular p hE hD
    (s20i2_annularCatalog_of_cover p hE hD hcmp H) hpr

end PositiveQMetric

#print axioms PositiveQMetric.S20I2RatActiveA.toActive
#print axioms PositiveQMetric.s20i2_ratActiveA_congr
#print axioms PositiveQMetric.s20i2_contractA_of_coded
#print axioms PositiveQMetric.s20i2_coded_of_contractA
#print axioms PositiveQMetric.s20i2_contractA_iff_coded
#print axioms PositiveQMetric.s20i2_measurableSet_codedRelationA
#print axioms PositiveQMetric.s20i2_forall_codedRelationA_iff
#print axioms PositiveQMetric.s20i2_uMeasurableSet_comparison_inter_successA
#print axioms PositiveQMetric.s20i2_nullMeasurableSet_successEventA
#print axioms PositiveQMetric.s20i2_isCompact_closure_Wi
#print axioms PositiveQMetric.s20i2_worksA_nullMeasurable
#print axioms PositiveQMetric.s20i2_annularCatalog_of_cover
#print axioms PositiveQMetric.s20_prop1342_atLabels_local
#print axioms PositiveQMetric.s20_prop1342_atLabels_localClause
