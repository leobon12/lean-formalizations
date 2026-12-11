import PositiveQMetric.S18.T18PDbField
import PositiveQMetric.S17.B2_22
import PositiveQMetric.S18.AssemblyMeasurable
import PositiveQMetric.S18.B2_22
import PositiveQMetric.S21.T21R2
import PositiveQMetric.Interfaces.I13Inputs
import PositiveQMetric.S19.ReferenceLaw
import PositiveQMetric.A112.Interfaces.TransferInputs

/-!
# T18-WL: Lemma 2.9's locality input for SV-18's working events (`T18PDbWorkingLocality`)

Target: `T18PDbWorkingLocality p a b Work` (`S18/T18PDbField.lean`) for SV-18's working events of a
pair of rules: each working event at the label `(z, j)` is null-measurable for IF-11's law and, on
ONE conull set of fields (for all labels at once), constant on the fibres of the field's restriction
to `ann z (a 64^j) (b 64^j)` modulo constants (recentred on `∂B(z, 64^j)`). From it
`t18pdb_denseWorking_of_locality` gives the dense working form (`t18wl_denseWorking`).

**The working events.** `T18WLData d` is the data of one fixed-profile working event of S17
(`S17.localWorkingEvent`, Lemma 13.26 / SV-17.22): weight, profile, data buffer `B`, working region
`W`, activity region `U`, connection region `Bt`, insertion region `Ui`, contract numbers, restoration
buffers, other working regions, and a Borel set of eligible arm pairs. `t18wlEvent D E r z θ` is S17's
event for the metrics `D (h − h_r(z))`, `E (h − h_r(z))` of the field recentred on `∂B(z, r)`, and
`t18wlWork p D E Θ h z j` says that some profile of the countable family `Θ z j` (Proposition 13.19's
finite family at the label) has its working event at `r = 64^j`.

**Main theorem** `t18wl_workingLocality`: for `PreStrong` rules `D`, `E` with a.s. bounded metric balls,
`a < 1 < b`, and data whose metric-carrying regions `B ∪ Bt ∪ Ui` have compact closure inside the
annulus, `T18PDbWorkingLocality p a b (t18wlWork p D E Θ)`. Canonical forms:
`t18wl_workingLocality_canonical` (`I13CanonicalBoundedBallsInput`) and `t18wl_workingLocality_xferA`
(the A-form transfer bundle `XferS11InputsA`, which Theorem 1.2's assembly builds).

**Proof.**
* Part A (deterministic): S17's event sees `D`, `E` only through their internal metrics on a region
  containing `B ∪ Bt ∪ Ui` (`t18wl_localWorkingEvent_congr`): lengths of ambient-continuous curves
  (`t18wl_len_eq`, using `LSCMetric.continuousOn_of_finite_len`), weighted lengths, restoration
  endpoint costs (E-24's `e24_internal_eq_of_sameInternal`), weighted internal distances (needs the
  identity maps continuous), local budgets, activity, strict and hybrid restorations, insertion.
* Part B (one good set for all labels): `PreStrong.locality` is per open set, so it is applied to
  the countable family of finite unions of basic open sets (`t18wlFU`), each with an anchor sphere,
  to the field recentred at that anchor; with the Weyl identity for all constants, joint convergence
  of all sphere averages (`IsWholeSpaceLGF.exists_ae_tendsto_sphereAvgSeq`) and locality of sphere
  averages (`t18wl_sphereAvg_congr`), two good fields whose recentred restrictions to `V` agree have
  recentred metrics with equal internal metrics on every family member inside `V`
  (`t18wl_rule_good`); a compact set inside the annulus lies in such a member (`t18wl_exists_FU`).
* Part C: null-measurability from S17's `localWorkingEvent_universallyMeasurable_of_bounded`, after
  replacing the recentred metrics off a conull Borel set of good fields by one fixed good metric
  (so the identity maps are continuous for every field) (`t18wl_nullMeasurable_event`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## Part A: S17's working event sees the metrics only through internal metrics -/

/-- `A'`-length at most `A`-length for a continuous `A`-curve in `V` (same internal metrics). -/
theorem t18wl_curveLength_le {α : Type*} {A A' : ExtMetric α} {V : Set α}
    (h : E24SameInternal A A' V) {P : ℝ → α} {s t : ℝ}
    (hP : ContinuousOn (A.pt ∘ P) (Icc s t)) (hV : MapsTo P (Icc s t) V) :
    curveLength (A'.pt ∘ P) s t ≤ curveLength (A.pt ∘ P) s t := by
  refine iSup_le fun q => ?_
  obtain ⟨n, u, hu, hus⟩ := q
  calc ∑ i ∈ Finset.range n, edist ((A'.pt ∘ P) (u (i + 1))) ((A'.pt ∘ P) (u i))
      ≤ ∑ i ∈ Finset.range n, curveLength (A.pt ∘ P) (u i) (u (i + 1)) :=
        Finset.sum_le_sum fun i _ => by
          have hi : u i ≤ u (i + 1) := hu (Nat.le_succ i)
          have hsub : Icc (u i) (u (i + 1)) ⊆ Icc s t := Icc_subset_Icc (hus i).1 (hus (i + 1)).2
          rw [edist_comm]
          exact e24_dist_le_curveLength h hi (hP.mono hsub) (hV.mono_left hsub)
    _ = curveLength (A.pt ∘ P) (u 0) (u n) := sum_curveLength_eq _ hu n
    _ ≤ curveLength (A.pt ∘ P) s t := curveLength_mono _ (hus 0).1 (hus n).2

section LSC
variable {X : Type*} [TopologicalSpace X]

/-- For lsc metrics with the same internal metric on `V`, an ambient-continuous curve in `V`
has the same length in both. -/
theorem t18wl_len_le {D D' : LSCMetric X} {V : Set X}
    (h : E24SameInternal D.toExtMetric D'.toExtMetric V) {P : ℝ → X} {s t : ℝ}
    (hP : ContinuousOn P (Icc s t)) (hV : MapsTo P (Icc s t) V) :
    D'.toExtMetric.len P s t ≤ D.toExtMetric.len P s t := by
  by_cases hfin : D.toExtMetric.len P s t < ∞
  · exact t18wl_curveLength_le h (D.continuousOn_of_finite_len hP hfin) hV
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin]
    exact le_top

theorem t18wl_len_eq {D D' : LSCMetric X} {V : Set X}
    (h : E24SameInternal D.toExtMetric D'.toExtMetric V) {P : ℝ → X} {s t : ℝ}
    (hP : ContinuousOn P (Icc s t)) (hV : MapsTo P (Icc s t) V) :
    D.toExtMetric.len P s t = D'.toExtMetric.len P s t :=
  le_antisymm (t18wl_len_le h.symm hP hV) (t18wl_len_le h hP hV)

theorem t18wl_weightedLen_eq {D D' : LSCMetric X} {V : Set X}
    (h : E24SameInternal D.toExtMetric D'.toExtMetric V) {P : ℝ → X} {s t : ℝ}
    (hP : ContinuousOn P (Icc s t)) (hV : MapsTo P (Icc s t) V) (w : X → ℝ) :
    D.toExtMetric.weightedLen w P s t = D'.toExtMetric.weightedLen w P s t := by
  unfold ExtMetric.weightedLen HigherDimLQGMetric.weightedLength
  apply partitionSup_congr
  intro u v hsu huv hvt
  have hsub : Icc u v ⊆ Icc s t := Icc_subset_Icc hsu hvt
  have e := t18wl_len_eq h (hP.mono hsub) (hV.mono_left hsub)
  change infAlong w P u v * D.toExtMetric.len P u v = infAlong w P u v * D'.toExtMetric.len P u v
  rw [e]

theorem t18wl_restorationEndpointCost_eq {α : Type*} {A A' : ExtMetric α} {V U : Set α}
    (hUV : U ⊆ V) (h : E24SameInternal A A' V) :
    S17.restorationEndpointCost A U = S17.restorationEndpointCost A' U := by
  funext x y
  exact (e24_internal_eq_of_sameInternal hUV h x y).symm

theorem t18wl_localRectifiableIn_iff {D D' : LSCMetric X} {V B : Set X} (hBV : B ⊆ V)
    (h : E24SameInternal D.toExtMetric D'.toExtMetric V) {P : ℝ → X} (hP : Continuous P) :
    S17.LocalRectifiableIn D.toExtMetric B P ↔ S17.LocalRectifiableIn D'.toExtMetric B P := by
  unfold S17.LocalRectifiableIn
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun hB => ?_
  rw [t18wl_len_eq h hP.continuousOn (hB.mono_right hBV)]

theorem t18wl_localBudget_eq {D D' : LSCMetric X} {V B : Set X} (hBV : B ⊆ V)
    (h : E24SameInternal D.toExtMetric D'.toExtMetric V) (w : X → ℝ) (W : Set X) (P : ℝ → X) :
    S17.LocalBudget D.toExtMetric w B W P = S17.LocalBudget D'.toExtMetric w B W P := by
  unfold S17.LocalBudget
  rw [t18wl_restorationEndpointCost_eq hBV h]

theorem t18wl_localPathAdmissible_iff {D D' : LSCMetric X} {V B : Set X} (hBV : B ⊆ V)
    (h : E24SameInternal D.toExtMetric D'.toExtMetric V) (w : X → ℝ) (W : Set X) (A : ℝ)
    {P : ℝ → X} (hP : Continuous P) :
    S17.LocalPathAdmissible D.toExtMetric w B W A P ↔
      S17.LocalPathAdmissible D'.toExtMetric w B W A P := by
  unfold S17.LocalPathAdmissible
  rw [t18wl_localRectifiableIn_iff hBV h hP, t18wl_localBudget_eq hBV h]

end LSC

section Metric
variable {X : Type*} [MetricSpace X]

/-- Weighted internal distances in `U ⊆ V` (continuous positive weight) are determined by the
internal metric on `V`, for lsc metrics whose identity to the ambient space is continuous. -/
theorem t18wl_weightedDistOn_le {E E' : LSCMetric X} {V U : Set X} (hUV : U ⊆ V)
    (h : E24SameInternal E.toExtMetric E'.toExtMetric V) (hval : Continuous E.toExtMetric.val)
    {w : X → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) (x y : X) :
    E'.toExtMetric.weightedDistOn w U (x, y) ≤ E.toExtMetric.weightedDistOn w U (x, y) := by
  unfold ExtMetric.weightedDistOn HigherDimLQGMetric.weylDistOn
  refine le_iInf fun P => le_iInf fun hc => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun hS => ?_
  let Q : ℝ → X := fun τ => E.toExtMetric.val (P τ)
  have hQc : ContinuousOn Q (Icc 0 1) := hval.comp_continuousOn hc
  have hQU : MapsTo Q (Icc 0 1) U := by
    intro τ hτ
    obtain ⟨u, hu, hue⟩ := hS hτ
    show E.toExtMetric.val (P τ) ∈ U
    rw [← hue]
    exact hu
  have hQV : MapsTo Q (Icc 0 1) V := hQU.mono_right hUV
  have hPQ : E.toExtMetric.pt ∘ Q = P := rfl
  by_cases htop : HigherDimLQGMetric.weightedLength (w ∘ E.toExtMetric.val) P 0 1 = ⊤
  · rw [htop]; exact le_top
  -- a positive lower bound for the weight along the compact path
  obtain ⟨m, hm, hmw⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc (0 : ℝ) 1, m ≤ w (Q s) := by
    have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨s₀, hs₀, hmin⟩ := hcomp.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (hw.comp_continuousOn hQc)
    exact ⟨w (Q s₀), hpos _, fun s hs => hmin hs⟩
  have hlenE : curveLength (E.toExtMetric.pt ∘ Q) 0 1 ≠ ⊤ := by
    intro hL
    exact htop (HigherDimLQGMetric.weightedLength_eq_top hm zero_le_one (fun s hs => hmw s hs) hL)
  have hlenE' : E'.toExtMetric.len Q 0 1 < ⊤ :=
    lt_of_le_of_lt (t18wl_len_le h hQc hQV) (lt_top_iff_ne_top.2 hlenE)
  have hc' : ContinuousOn (E'.toExtMetric.pt ∘ Q) (Icc 0 1) :=
    E'.continuousOn_of_finite_len hQc hlenE'
  have hx : Q 0 = x := by
    show E.toExtMetric.val (P 0) = x
    rw [h0]; rfl
  have hy : Q 1 = y := by
    show E.toExtMetric.val (P 1) = y
    rw [h1]; rfl
  have hle := HigherDimLQGMetric.weylDistOn_le (w := w ∘ E'.toExtMetric.val) (S := E'.toExtMetric.pt '' U) hc'
    (show (E'.toExtMetric.pt ∘ Q) 0 = E'.toExtMetric.pt x by simp [hx])
    (show (E'.toExtMetric.pt ∘ Q) 1 = E'.toExtMetric.pt y by simp [hy])
    (fun τ hτ => ⟨Q τ, hQU hτ, rfl⟩)
  refine hle.trans (le_of_eq ?_)
  have e := t18wl_weightedLen_eq h hQc hQV w
  exact e.symm

theorem t18wl_weightedDistOn_eq {E E' : LSCMetric X} {V U : Set X} (hUV : U ⊆ V)
    (h : E24SameInternal E.toExtMetric E'.toExtMetric V) (hval : Continuous E.toExtMetric.val)
    (hval' : Continuous E'.toExtMetric.val)
    {w : X → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) (q : X × X) :
    E.toExtMetric.weightedDistOn w U q = E'.toExtMetric.weightedDistOn w U q :=
  le_antisymm (t18wl_weightedDistOn_le hUV h.symm hval' hw hpos q.1 q.2)
    (t18wl_weightedDistOn_le hUV h hval hw hpos q.1 q.2)

theorem t18wl_activeInterval_iff {D D' E E' : LSCMetric X} {V U : Set X} (hUV : U ⊆ V)
    (hD : E24SameInternal D.toExtMetric D'.toExtMetric V)
    (hE : E24SameInternal E.toExtMetric E'.toExtMetric V)
    (hvE : Continuous E.toExtMetric.val) (hvE' : Continuous E'.toExtMetric.val)
    {w : X → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) (b c1 : ℝ) {P : ℝ → X}
    (hP : Continuous P) :
    S17.ActiveInterval D.toExtMetric E.toExtMetric w U b c1 P ↔
      S17.ActiveInterval D'.toExtMetric E'.toExtMetric w U b c1 P := by
  unfold S17.ActiveInterval
  refine exists_congr fun s => exists_congr fun t => ?_
  constructor
  · rintro ⟨h0, hst, h1, hU, hb, hc⟩
    have e1 := t18wl_weightedLen_eq hD hP.continuousOn (hU.mono_right hUV) w
    have e2 := t18wl_weightedDistOn_eq hUV hE hvE hvE' hw hpos (P s, P t)
    exact ⟨h0, hst, h1, hU, e1 ▸ hb, e1 ▸ e2 ▸ hc⟩
  · rintro ⟨h0, hst, h1, hU, hb, hc⟩
    have e1 := t18wl_weightedLen_eq hD hP.continuousOn (hU.mono_right hUV) w
    have e2 := t18wl_weightedDistOn_eq hUV hE hvE hvE' hw hpos (P s, P t)
    exact ⟨h0, hst, h1, hU, e1.symm ▸ hb, e1.symm ▸ e2.symm ▸ hc⟩

theorem t18wl_strictRestoration_iff {E E' : ExtMetric X}
    {V : Set X} (h : E24SameInternal E E' V) (f : X → ℝ) (buffers : ℕ → Set X)
    (hbuf : ∀ k, buffers k ⊆ V) (r : ℝ≥0∞) (P : C(unitInterval, X)) :
    S17.StrictRestoration E f buffers r P ↔ S17.StrictRestoration E' f buffers r P := by
  have hc : ∀ k, S17.restorationEndpointCost E (buffers k) =
      S17.restorationEndpointCost E' (buffers k) :=
    fun k => t18wl_restorationEndpointCost_eq (hbuf k) h
  simp only [S17.StrictRestoration, S17.RestorationTest, hc]

end Metric

end PositiveQMetric

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

section Event
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem t18wl_iccExtend_continuous (P : C(unitInterval, X)) :
    Continuous (IccExtend (zero_le_one' ℝ) P) :=
  P.continuous.Icc_extend'

/-- **S17's local working event depends on the data `s` only through the internal metrics of
`D s`, `E s` on a region `V` containing the data buffer, the activity, connection and insertion
regions and the restoration buffers** (and through the eligible pairs at `s`). -/
theorem t18wl_localWorkingEvent_congr (D E : S → LSCMetric X) {w : X → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) (f : X → ℝ) {B W U Bt Ui V : Set X} (hBV : B ⊆ V) (hUV : U ⊆ V)
    (hBtV : Bt ⊆ V) (hUiV : Ui ⊆ V) (A b c1 a : ℝ) (buffers : ℕ → Set X)
    (hbufV : ∀ k, buffers k ⊆ V) (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (eligible : Set (S × (S17.ArmCode X × S17.ArmCode X))) {s s' : S}
    (hD : E24SameInternal (D s).toExtMetric (D s').toExtMetric V)
    (hE : E24SameInternal (E s).toExtMetric (E s').toExtMetric V)
    (hvD : Continuous (D s).toExtMetric.val) (hvD' : Continuous (D s').toExtMetric.val)
    (hvE : Continuous (E s).toExtMetric.val) (hvE' : Continuous (E s').toExtMetric.val)
    (helig : ∀ q, (s, q) ∈ eligible ↔ (s', q) ∈ eligible) :
    s ∈ S17.localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers rInactive rGeneral other
        eligible ↔
      s' ∈ S17.localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers rInactive rGeneral other
        eligible := by
  have hadm : ∀ P : C(unitInterval, X), (s, P) ∈ S17.localAdmissibleCodes D E w B W A ↔
      (s', P) ∈ S17.localAdmissibleCodes D E w B W A := by
    intro P
    simp only [S17.localAdmissibleCodes, mem_ofPred_eq]
    rw [t18wl_localPathAdmissible_iff hBV hD w W A (t18wl_iccExtend_continuous P),
      t18wl_localRectifiableIn_iff hBV hE (t18wl_iccExtend_continuous P)]
  have hobl : ∀ P : C(unitInterval, X),
      (s, P) ∈ S17.localPathObligation D E w U b c1 f buffers rInactive rGeneral ↔
      (s', P) ∈ S17.localPathObligation D E w U b c1 f buffers rInactive rGeneral := by
    intro P
    simp only [S17.localPathObligation, mem_ofPred_eq]
    rw [t18wl_activeInterval_iff hUV hD hE hvE hvE' hw hpos b c1 (t18wl_iccExtend_continuous P),
      t18wl_strictRestoration_iff hE f buffers hbufV, t18wl_strictRestoration_iff hE f buffers hbufV]
  have hhdom : ∀ n (c : S17.FiniteHybridCode X n),
      (s, c) ∈ S17.localHybridDomain D E w B W Bt A (other n) ↔
      (s', c) ∈ S17.localHybridDomain D E w B W Bt A (other n) := by
    intro n c
    simp only [S17.localHybridDomain, mem_ofPred_eq]
    rw [hadm, t18wl_localRectifiableIn_iff hBtV hE (t18wl_iccExtend_continuous _)]
  have hhobl : ∀ n (c : S17.FiniteHybridCode X n),
      (s, c) ∈ S17.localHybridObligation D E w U b c1 f buffers rInactive rGeneral ↔
      (s', c) ∈ S17.localHybridObligation D E w U b c1 f buffers rInactive rGeneral := by
    intro n c
    simp only [S17.localHybridObligation, mem_ofPred_eq]
    rw [t18wl_activeInterval_iff hUV hD hE hvE hvE' hw hpos b c1 (t18wl_iccExtend_continuous _),
      t18wl_strictRestoration_iff hE f buffers hbufV, t18wl_strictRestoration_iff hE f buffers hbufV]
  have hins : ∀ q : S17.ArmCode X × S17.ArmCode X,
      (s, q) ∈ S17.localInsertionObligation D w Ui a ↔
      (s', q) ∈ S17.localInsertionObligation D w Ui a := by
    intro q
    simp only [S17.localInsertionObligation, mem_ofPred_eq]
    rw [t18wl_weightedDistOn_eq hUiV hD hvD hvD' hw hpos]
  simp only [S17.localWorkingEvent, mem_ofPred_eq]
  exact and_congr (forall_congr' fun P => imp_congr (hadm P) (hobl P))
    (and_congr (forall_congr' fun n => forall_congr' fun c => imp_congr (hhdom n c) (hhobl n c))
      (forall_congr' fun q => imp_congr (helig q) (hins q)))

/-- Two data maps that agree at `s` (and the same eligible section) give the same membership. -/
theorem t18wl_localWorkingEvent_congr_data (D E D' E' : S → LSCMetric X) (w : X → ℝ) (f : X → ℝ)
    (B W U Bt Ui : Set X) (A b c1 a : ℝ) (buffers : ℕ → Set X) (rInactive rGeneral : ℝ≥0∞)
    (other : (n : ℕ) → Fin n → Set X) (eligible : Set (S × (S17.ArmCode X × S17.ArmCode X)))
    {s : S} (hD : D s = D' s) (hE : E s = E' s) :
    s ∈ S17.localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers rInactive rGeneral other
        eligible ↔
      s ∈ S17.localWorkingEvent D' E' w f B W U Bt Ui A b c1 a buffers rInactive rGeneral other
        eligible := by
  simp only [S17.localWorkingEvent, S17.localAdmissibleCodes, S17.localPathObligation,
    S17.localHybridDomain, S17.localHybridObligation, S17.localInsertionObligation, mem_ofPred_eq,
    hD, hE]

end Event

end PositiveQMetric

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## Part B: the countable family of open sets and the good fields -/

section Family
variable {d : ℕ}

/-- Finite unions of basic open sets of the countable basis. -/
def t18wlFU (F : Finset (TopologicalSpace.countableBasis (Space d))) : Set (Space d) :=
  ⋃ b ∈ F, (b : Set (Space d))

theorem t18wl_isOpen_FU (F : Finset (TopologicalSpace.countableBasis (Space d))) :
    IsOpen (t18wlFU F) :=
  isOpen_biUnion fun b _ => TopologicalSpace.isOpen_of_mem_countableBasis b.2

/-- `t18wlFU F` as an open set. -/
def t18wlFUOpens (F : Finset (TopologicalSpace.countableBasis (Space d))) :
    TopologicalSpace.Opens (Space d) :=
  ⟨t18wlFU F, t18wl_isOpen_FU F⟩

/-- A compact subset of an open set lies in a member of the countable family inside it. -/
theorem t18wl_exists_FU {K O : Set (Space d)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ F : Finset (TopologicalSpace.countableBasis (Space d)), K ⊆ t18wlFU F ∧ t18wlFU F ⊆ O := by
  let ι := {b : TopologicalSpace.countableBasis (Space d) // (b : Set (Space d)) ⊆ O}
  have hcov : K ⊆ ⋃ i : ι, ((i.1 : Set (Space d))) := by
    intro x hx
    obtain ⟨b, hb, hxb, hbO⟩ :=
      (TopologicalSpace.isBasis_countableBasis (Space d)).exists_subset_of_mem_open (hKO hx) hO
    exact mem_iUnion.2 ⟨⟨⟨b, hb⟩, hbO⟩, hxb⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : ι => ((i.1 : Set (Space d))))
    (fun i => TopologicalSpace.isOpen_of_mem_countableBasis i.1.2) hcov
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨i.1, Finset.mem_image_of_mem _ hi, hxi⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact i.2 hxb

open Classical in
/-- An anchor sphere inside a set, when one exists. -/
def t18wlAnchor (U : Set (Space d)) : Space d × ℝ :=
  if h : ∃ q : Space d × ℝ, 0 < q.2 ∧ Metric.sphere q.1 q.2 ⊆ U then h.choose else (0, 1)

open Classical in
theorem t18wl_anchor_pos (U : Set (Space d)) : 0 < (t18wlAnchor U).2 := by
  unfold t18wlAnchor
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

open Classical in
theorem t18wl_anchor_sub {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) :
    Metric.sphere (t18wlAnchor U).1 (t18wlAnchor U).2 ⊆ U := by
  have hex : ∃ q : Space d × ℝ, 0 < q.2 ∧ Metric.sphere q.1 q.2 ⊆ U := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨(x, ε / 2), half_pos hε, fun y hy => hball ?_⟩
    rw [Metric.mem_sphere] at hy
    rw [Metric.mem_ball, hy]
    linarith
  unfold t18wlAnchor
  rw [dif_pos hex]
  exact hex.choose_spec.2

end Family

/-- The field recentred by its average on `∂B(z, r)`. -/
def t18wlRec {d : ℕ} (r : ℝ) (z : Space d) (h : Distribution d) : Distribution d :=
  addConst h (-sphereAvg h r z)

/-- Sphere averages are local. -/
theorem t18wl_sphereAvg_congr {d : ℕ} {V : TopologicalSpace.Opens (Space d)} {h k : Distribution d}
    (hk : restrictTo V h = restrictTo V k) {r : ℝ} {z : Space d} (hS : Metric.sphere z |r| ⊆ V) :
    sphereAvg h r z = sphereAvg k r z := by
  obtain ⟨N, hN⟩ := exists_tsupport_sphBump_subset hS
  have hev : (fun n : ℕ => ∫ u, h (bumpTest n (z + r • u)) ∂(unitSphereProb d)) =ᶠ[atTop]
      (fun n : ℕ => ∫ u, k (bumpTest n (z + r • u)) ∂(unitSphereProb d)) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have e1 := sphereAvgSeq_eq_apply_sphBump h r z n
    have e2 := sphereAvgSeq_eq_apply_sphBump k r z n
    simp only [sphereAvgSeq] at e1 e2
    rw [e1, e2]
    exact (restrictTo_eq_restrictTo_iff V).1 hk _ (hN n hn)
  unfold sphereAvg
  rw [limUnder, limUnder, Filter.map_congr hev]

theorem t18wl_continuous_val_scale {α : Type*} [TopologicalSpace α] {A : ExtMetric α}
    (hA : Continuous A.val) (c : ℝ) (hc : 0 < c) : Continuous (A.scale c hc).val :=
  hA.comp (A.scaleEquiv_symm_lipschitz c hc).continuous

theorem t18wl_continuous_val_of_mbb {d : ℕ} (M : LSCMetric (Space d))
    (h : MetricBallsBoundedInput M.toExtMetric) : Continuous M.toExtMetric.val := by
  refine LSCMetric.continuous_val_of_bounded_balls M fun x => ?_
  refine (h x 1 ENNReal.one_lt_top).subset fun y hy => ?_
  show M.toExtMetric (x, y) ≤ 1
  rw [M.toExtMetric.comm]
  exact hy

/-- **One conull set of good fields for a `PreStrong` rule with bounded balls**: on it the
recentred metrics have continuous identity maps, and two good fields whose recentred versions
agree on an open `V` have recentred metrics with equal internal metrics on every member of the
countable family inside `V` — simultaneously for all centres, radii and `V`. -/
theorem t18wl_rule_good (p : Parameters) (D : Rule p) (hD : PreStrong p D)
    (hB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) :
    ∃ Good : Distribution p.d → Prop, (∀ᵐ h ∂i11Law p, Good h) ∧
      (∀ h, Good h → ∀ r z, Continuous (D (t18wlRec r z h)).toExtMetric.val) ∧
      ∀ h₁ h₂, Good h₁ → Good h₂ → ∀ (V : TopologicalSpace.Opens (Space p.d)) (r : ℝ)
        (z : Space p.d), restrictTo V (t18wlRec r z h₁) = restrictTo V (t18wlRec r z h₂) →
        ∀ F : Finset (TopologicalSpace.countableBasis (Space p.d)), t18wlFU F ⊆ V →
          E24SameInternal (D (t18wlRec r z h₁)).toExtMetric (D (t18wlRec r z h₂)).toExtMetric
            (t18wlFU F) := by
  have : Countable (TopologicalSpace.countableBasis (Space p.d)) :=
    (TopologicalSpace.countable_countableBasis (Space p.d)).to_subtype
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hid := (i11_isNormalizedLGF_id p).1
  let c : Finset (TopologicalSpace.countableBasis (Space p.d)) → Space p.d :=
    fun F => (t18wlAnchor (t18wlFU F)).1
  let ρ : Finset (TopologicalSpace.countableBasis (Space p.d)) → ℝ :=
    fun F => (t18wlAnchor (t18wlFU F)).2
  let g : Finset (TopologicalSpace.countableBasis (Space p.d)) → Distribution p.d →
      Distribution p.d := fun F h => t18wlRec (ρ F) (c F) h
  have hg : ∀ F, IsWholeSpaceLGF (g F) (i11Law p) := fun F =>
    hid.addConst (measurable_sphereAvg_left (ρ F) (c F)).neg
  have hloc : ∀ F, ∃ Φ : HigherDimLQGMetric.DistOn (t18wlFUOpens F) →
      (t18wlFUOpens F × t18wlFUOpens F → ℝ≥0∞), Measurable Φ ∧
      ∀ᵐ h ∂i11Law p, ∀ q : t18wlFUOpens F × t18wlFUOpens F,
        internal (D (g F h)) (t18wlFUOpens F) q.1 q.2 =
          Φ (restrictTo (t18wlFUOpens F) (g F h)) q :=
    fun F => hD.locality (i11Law p) (g F) (hg F).isLGFPlusCont (t18wlFUOpens F)
  choose Φ _ hΦ using hloc
  have hall : ∀ᵐ h ∂i11Law p, ∀ F, ∀ q : t18wlFUOpens F × t18wlFUOpens F,
      internal (D (g F h)) (t18wlFUOpens F) q.1 q.2 =
        Φ F (restrictTo (t18wlFUOpens F) (g F h)) q :=
    ae_all_iff.2 hΦ
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hD.weyl (i11Law p) id hid.isLGFPlusCont,
      hD.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL κ
  obtain ⟨Y, -, -, hY⟩ := hid.exists_ae_tendsto_sphereAvgSeq hd
  refine ⟨fun h => (∀ F, ∀ q : t18wlFUOpens F × t18wlFUOpens F,
        internal (D (g F h)) (t18wlFUOpens F) q.1 q.2 =
          Φ F (restrictTo (t18wlFUOpens F) (g F h)) q) ∧
      (∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
        (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
      (∀ r : ℝ, 0 < r → ∀ z, ∃ a, Tendsto (sphereAvgSeq h r z) atTop (𝓝 a)) ∧
      Continuous (D h).toExtMetric.val, ?_, ?_, ?_⟩
  · filter_upwards [hall, hscale, hY, hB] with h h1 h2 h3 h4
    exact ⟨h1, h2, fun r hr z => ⟨_, h3 r hr z⟩, t18wl_continuous_val_of_mbb _ h4⟩
  · rintro h ⟨-, h2, -, h4⟩ r z
    show Continuous (D (addConst h _)).toExtMetric.val
    rw [h2]
    exact t18wl_continuous_val_scale h4 _ _
  rintro h₁ h₂ ⟨hl₁, hs₁, hc₁, -⟩ ⟨hl₂, hs₂, hc₂, -⟩ V r z hrec F hFV
  by_cases hne : (t18wlFU F).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    intro x hx
    rw [hne] at hx
    exact absurd hx (notMem_empty x)
  have hρ : 0 < ρ F := t18wl_anchor_pos _
  have hS : Metric.sphere (c F) (ρ F) ⊆ t18wlFU F := t18wl_anchor_sub (t18wl_isOpen_FU F) hne
  have hSV : Metric.sphere (c F) |ρ F| ⊆ V := by
    rw [abs_of_pos hρ]
    exact hS.trans hFV
  have havg : sphereAvg (t18wlRec r z h₁) (ρ F) (c F) = sphereAvg (t18wlRec r z h₂) (ρ F) (c F) :=
    t18wl_sphereAvg_congr hrec hSV
  have hd1 : 1 ≤ p.d := by omega
  have hgrec : ∀ h, (∀ r : ℝ, 0 < r → ∀ z, ∃ a, Tendsto (sphereAvgSeq h r z) atTop (𝓝 a)) →
      g F h = addConst (t18wlRec r z h) (-sphereAvg (t18wlRec r z h) (ρ F) (c F)) := by
    intro h hc
    obtain ⟨a', ha'⟩ := hc (ρ F) hρ (c F)
    show addConst h (-sphereAvg h (ρ F) (c F)) = _
    unfold t18wlRec
    rw [sphereAvg_addConst_of_tendsto hd1 ha', addConst_addConst]
    congr 1
    ring
  have hJV : t18wlFUOpens F ≤ V := hFV
  have hres : restrictTo (t18wlFUOpens F) (g F h₁) = restrictTo (t18wlFUOpens F) (g F h₂) := by
    rw [hgrec h₁ hc₁, hgrec h₂ hc₂, havg]
    have h' := restrictTo_eq_of_le hJV hrec
    ext φ
    rw [restrictTo_addConst_apply, restrictTo_addConst_apply, h']
  have hint : ∀ x ∈ t18wlFU F, ∀ y ∈ t18wlFU F,
      S15.localRho (D (g F h₁)).toExtMetric (t18wlFU F) x y =
        S15.localRho (D (g F h₂)).toExtMetric (t18wlFU F) x y := by
    intro x hx y hy
    have e1 := hl₁ F (⟨x, hx⟩, ⟨y, hy⟩)
    have e2 := hl₂ F (⟨x, hx⟩, ⟨y, hy⟩)
    rw [hres] at e1
    exact e1.trans e2.symm
  have key : ∀ h, (∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
        (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) →
      (∀ r : ℝ, 0 < r → ∀ z, ∃ a, Tendsto (sphereAvgSeq h r z) atTop (𝓝 a)) →
      ∀ x y, S15.localRho (D (t18wlRec r z h)).toExtMetric (t18wlFU F) x y =
        ENNReal.ofReal (Real.exp (p.ξ.1 * sphereAvg (t18wlRec r z h) (ρ F) (c F))) *
          S15.localRho (D (g F h)).toExtMetric (t18wlFU F) x y := by
    intro h hs hc x y
    obtain ⟨a', ha'⟩ := hc (ρ F) hρ (c F)
    have eavg : sphereAvg (t18wlRec r z h) (ρ F) (c F) =
        sphereAvg h (ρ F) (c F) + -sphereAvg h r z :=
      sphereAvg_addConst_of_tendsto hd1 ha' _
    have e1 : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := hs _
    have e2 : (D (g F h)).toExtMetric = (D h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h (ρ F) (c F))) (Real.exp_pos _) := hs _
    rw [e1, e2, t21r2_localRho_scale, t21r2_localRho_scale, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, eavg]
    congr 3
    ring
  intro x hx y hy
  change S15.localRho _ (t18wlFU F) x y = S15.localRho _ (t18wlFU F) x y
  rw [key h₁ hs₁ hc₁ x y, key h₂ hs₂ hc₂ x y, havg, hint x hx y hy]

end PositiveQMetric

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## Part C: the working events of SV-18 and their null-measurability -/

/-- **The data of one fixed-profile working event** (S17's `localWorkingEvent`, Lemma 13.26):
weight, signed profile, data buffer `B`, working region `W`, activity region `U`, connection
region `Bt`, insertion region `Ui`, the numerical contract (`A`, `b`, `c1`, `a`, inactive and
general budgets), the restoration buffers, the other working regions of hybrid insertions, and
the eligible arm pairs `El` (field-independent). -/
structure T18WLData (d : ℕ) where
  w : PositiveWeight (Space d)
  f : Space d → ℝ
  B : Set (Space d)
  W : Set (Space d)
  U : Set (Space d)
  Bt : Set (Space d)
  Ui : Set (Space d)
  A : ℝ
  b : ℝ
  c1 : ℝ
  a : ℝ
  buffers : ℕ → Set (Space d)
  rInactive : ℝ≥0∞
  rGeneral : ℝ≥0∞
  other : (n : ℕ) → Fin n → Set (Space d)
  El : Set (S17.ArmCode (Space d) × S17.ArmCode (Space d))

/-- S17's hypotheses on the data (open regions, continuous profile, Borel eligible pairs), and a
compact closure of the metric-carrying regions `B ∪ Bt ∪ Ui`. -/
structure T18WLData.Admissible {d : ℕ} (θ : T18WLData d) : Prop where
  hf : Continuous θ.f
  hB : IsOpen θ.B
  hW : IsOpen θ.W
  hU : IsOpen θ.U
  hUB : θ.U ⊆ θ.B
  hBt : IsOpen θ.Bt
  hUi : IsOpen θ.Ui
  hbuf : ∀ k, IsOpen (θ.buffers k)
  hbufB : ∀ k, θ.buffers k ⊆ θ.B
  hbufBt : ∀ k, θ.buffers k ⊆ θ.Bt
  hother : ∀ n i, IsOpen (θ.other n i)
  hEl : MeasurableSet θ.El
  hcpt : IsCompact (closure (θ.B ∪ θ.Bt ∪ θ.Ui))

/-- The data fit the label `(z, j)`: admissible, with `closure (B ∪ Bt ∪ Ui)` inside the annulus
`ann z (a 64^j) (b 64^j)`. -/
def T18WLData.Fits {d : ℕ} (θ : T18WLData d) (a b : ℝ) (z : Space d) (j : ℤ) : Prop :=
  θ.Admissible ∧ closure (θ.B ∪ θ.Bt ∪ θ.Ui) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)

/-- **The working event of the data `θ` at `(z, r)`** for the pair `(D, E)`: S17's local working
event for the metrics of the field recentred by its average on `∂B(z, r)` (the thresholds of `θ`
are in units of the recentred metric, i.e. of `e^{ξ h_r(z)}`). -/
def t18wlEvent {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d) (θ : T18WLData p.d) :
    Set (Distribution p.d) :=
  S17.localWorkingEvent (fun g => D (t18wlRec r z g)) (fun g => E (t18wlRec r z g))
    (⇑θ.w.toContinuousMap) θ.f θ.B θ.W θ.U θ.Bt θ.Ui θ.A θ.b θ.c1 θ.a θ.buffers θ.rInactive
    θ.rGeneral θ.other (Prod.snd ⁻¹' θ.El)

/-- **SV-18's working event at the label `(z, j)`**: some profile of the countable family
`Θ z j` (Proposition 13.19's finite family, placed at `(z, 64^j)`) has its working event. -/
def t18wlWork (p : Parameters) (D E : Rule p) {ι : Type*} (Θ : Space p.d → ℤ → ι → T18WLData p.d) :
    Distribution p.d → Space p.d → ℤ → Prop :=
  fun h z j => ∃ k, h ∈ t18wlEvent D E ((64 : ℝ) ^ j) z (Θ z j k)

theorem t18wl_isCompact_closure_sub {d : ℕ} {θ : T18WLData d} (hθ : θ.Admissible) {S : Set (Space d)}
    (hS : S ⊆ θ.B ∪ θ.Bt ∪ θ.Ui) : IsCompact (closure S) :=
  hθ.hcpt.of_isClosed_subset isClosed_closure (closure_mono hS)

/-- **Null-measurability of a working event** (Lemma 13.26 through S17's
`localWorkingEvent_universallyMeasurable_of_bounded`): the recentred metrics are replaced, off a
conull measurable set of good fields, by one fixed good metric, so that the identity maps are
continuous for every field. -/
theorem t18wl_nullMeasurable_event (p : Parameters) (D E : Rule p) (hD : BorelRule D)
    (hE : BorelRule E) (G : Distribution p.d → Prop) (hG : ∀ᵐ h ∂i11Law p, G h) (r : ℝ)
    (z : Space p.d)
    (hvD : ∀ h, G h → Continuous (D (t18wlRec r z h)).toExtMetric.val)
    (hvE : ∀ h, G h → Continuous (E (t18wlRec r z h)).toExtMetric.val)
    (θ : T18WLData p.d) (hθ : θ.Admissible) :
    NullMeasurableSet (t18wlEvent D E r z θ) (i11Law p) := by
  set G₀ : Set (Distribution p.d) := (toMeasurable (i11Law p) {h | ¬ G h})ᶜ with hG₀def
  have hG₀m : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀G : ∀ h ∈ G₀, G h := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hG₀ae : ∀ᵐ h ∂i11Law p, h ∈ G₀ := by
    have h0 : i11Law p (toMeasurable (i11Law p) {h | ¬ G h}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hG
    rw [ae_iff]
    simpa [hG₀def] using h0
  obtain ⟨h₀, hh₀⟩ := hG₀ae.exists
  have hrec : Measurable (t18wlRec r z : Distribution p.d → Distribution p.d) :=
    ((i11_isNormalizedLGF_id p).1.addConst (measurable_sphereAvg_left r z).neg).measurable
  classical
  let D' : Distribution p.d → LSCMetric (Space p.d) :=
    fun h => if h ∈ G₀ then D (t18wlRec r z h) else D (t18wlRec r z h₀)
  let E' : Distribution p.d → LSCMetric (Space p.d) :=
    fun h => if h ∈ G₀ then E (t18wlRec r z h) else E (t18wlRec r z h₀)
  have hD'm : Measurable D' :=
    Measurable.ite hG₀m ((s18_measurable_rule hD).comp hrec) measurable_const
  have hE'm : Measurable E' :=
    Measurable.ite hG₀m ((s18_measurable_rule hE).comp hrec) measurable_const
  have hvD' : ∀ h, Continuous (D' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : D' h = D (t18wlRec r z h) := if_pos hh
      rw [e]; exact hvD h (hG₀G h hh)
    · have e : D' h = D (t18wlRec r z h₀) := if_neg hh
      rw [e]; exact hvD h₀ (hG₀G h₀ hh₀)
  have hvE' : ∀ h, Continuous (E' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : E' h = E (t18wlRec r z h) := if_pos hh
      rw [e]; exact hvE h (hG₀G h hh)
    · have e : E' h = E (t18wlRec r z h₀) := if_neg hh
      rw [e]; exact hvE h₀ (hG₀G h₀ hh₀)
  have hU := S17.localWorkingEvent_universallyMeasurable_of_bounded D' E' hD'm hE'm θ.w hvD' hvE'
    hθ.hf hθ.hB hθ.hW hθ.hU hθ.hUB
    (t18wl_isCompact_closure_sub hθ (fun x hx => Or.inl (Or.inl (hθ.hUB hx)))) hθ.hUi
    (t18wl_isCompact_closure_sub hθ (fun x hx => Or.inr hx)) hθ.hBt θ.A θ.b θ.c1 θ.a θ.buffers
    hθ.hbuf hθ.hbufB hθ.hbufBt
    (fun k => t18wl_isCompact_closure_sub hθ (fun x hx => Or.inl (Or.inl (hθ.hbufB k hx))))
    θ.rInactive θ.rGeneral θ.other hθ.hother (eligible := Prod.snd ⁻¹' θ.El)
    (measurable_snd hθ.hEl)
  have hnull := hU (i11Law p) inferInstance
  refine hnull.congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG₀ae] with h hh
  exact t18wl_localWorkingEvent_congr_data D' E' (fun g => D (t18wlRec r z g))
    (fun g => E (t18wlRec r z g)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (if_pos hh) (if_pos hh)

/-! ## Part D: Lemma 2.9's locality input for the working events -/

/-- **T18-WL: `T18PDbWorkingLocality` for SV-18's working events** of a pair of `PreStrong`
rules with bounded metric balls, for any countable family of fixed-profile working data at each
label `(z, j)` whose metric-carrying regions have compact closure inside
`ann z (a 64^j) (b 64^j)`, `a < 1 < b`. Annuli `V z j = ann z (a 64^j) (b 64^j)`, spheres
`∂B(z, 64^j)` (the label's unit sphere). -/
theorem t18wl_workingLocality (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) {a b : ℝ} (ha1 : a < 1)
    (hb1 : 1 < b) {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d)
    (hΘ : ∀ z j k, (Θ z j k).Fits a b z j) :
    T18PDbWorkingLocality p a b (t18wlWork p D E Θ) := by
  obtain ⟨GD, hGD, hvD, hfD⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, hfE⟩ := t18wl_rule_good p E hEpre hBE
  have hr : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  refine ⟨fun z j => s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j), fun _ j => (64 : ℝ) ^ j,
    fun h => GD h ∧ GE h, hGD.and hGE, fun z j => subset_rfl, fun _ j => hr j, ?_, ?_, ?_⟩
  · intro z j x hx
    rw [Metric.mem_sphere, dist_eq_norm] at hx
    refine ⟨?_, ?_⟩
    · rw [hx]
      exact mul_lt_of_lt_one_left (hr j) ha1
    · rw [hx]
      exact lt_mul_of_one_lt_left (hr j) hb1
  · intro z j
    have heq : {h | t18wlWork p D E Θ h z j} = ⋃ k, t18wlEvent D E ((64 : ℝ) ^ j) z (Θ z j k) := by
      ext h
      simp only [t18wlWork, mem_iUnion, mem_ofPred_eq]
    rw [heq]
    exact NullMeasurableSet.iUnion fun k => t18wl_nullMeasurable_event p D E hDpre.borel
      hEpre.borel (fun h => GD h ∧ GE h) (hGD.and hGE) _ z (fun h hh => hvD h hh.1 _ z)
      (fun h hh => hvE h hh.2 _ z) (Θ z j k) (hΘ z j k).1
  · rintro z j h₁ h₂ ⟨g1D, g1E⟩ ⟨g2D, g2E⟩ hrec
    have hrec' : restrictTo (s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))
        (t18wlRec ((64 : ℝ) ^ j) z h₁) =
        restrictTo (s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))
          (t18wlRec ((64 : ℝ) ^ j) z h₂) := hrec
    refine exists_congr fun k => ?_
    obtain ⟨hadm, hann⟩ := hΘ z j k
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU hadm.hcpt (isOpen_ann z _ _) hann
    have hsub : (Θ z j k).B ∪ (Θ z j k).Bt ∪ (Θ z j k).Ui ⊆ t18wlFU F :=
      subset_closure.trans hKF
    have hsD := hfD h₁ h₂ g1D g2D _ _ z hrec' F hFV
    have hsE := hfE h₁ h₂ g1E g2E _ _ z hrec' F hFV
    exact t18wl_localWorkingEvent_congr (fun g => D (t18wlRec ((64 : ℝ) ^ j) z g))
      (fun g => E (t18wlRec ((64 : ℝ) ^ j) z g)) (Θ z j k).w.continuous (Θ z j k).w.pos
      (Θ z j k).f (fun x hx => hsub (Or.inl (Or.inl hx)))
      (fun x hx => hsub (Or.inl (Or.inl (hadm.hUB hx)))) (fun x hx => hsub (Or.inl (Or.inr hx)))
      (fun x hx => hsub (Or.inr hx)) _ _ _ _ (Θ z j k).buffers
      (fun k' x hx => hsub (Or.inl (Or.inl (hadm.hbufB k' hx)))) _ _ _ _ hsD hsE
      (hvD h₁ g1D _ z) (hvD h₂ g2D _ z) (hvE h₁ g1E _ z) (hvE h₂ g2E _ z) (fun _ => Iff.rfl)

end PositiveQMetric

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Restricting the labels to a deterministic set keeps the locality** (e.g. T21-R5's grid
labels): off the set the event is empty. -/
theorem t18wl_locality_restrict (p : Parameters) {a b : ℝ}
    {Work : Distribution p.d → Space p.d → ℤ → Prop} (L : Space p.d → ℤ → Prop)
    (h : T18PDbWorkingLocality p a b Work) :
    T18PDbWorkingLocality p a b (fun g z j => L z j ∧ Work g z j) := by
  obtain ⟨V, ρ, Good, hG, hV, hρ, hS, hnull, hfib⟩ := h
  refine ⟨V, ρ, Good, hG, hV, hρ, hS, fun z j => ?_,
    fun z j g g' hg hg' he => and_congr_right fun _ => hfib z j g g' hg hg' he⟩
  by_cases hL : L z j
  · simpa only [hL, true_and] using hnull z j
  · simp only [hL, false_and, setOf_false]
    exact nullMeasurableSet_empty

/-- **The recentred metric is the actual metric in the label's unit** (Weyl scaling, one conull
set for all centres and radii): `D (h − h_r(z)) = e^{−ξ h_r(z)} · D h`. With
`i11RawUnit p c r z h = c(r) e^{ξ h_r(z)}`, thresholds `A · c(64^j)` for the recentred metric are
thresholds `A · s_{64^j}(z)` for `D h`. -/
theorem t18wl_rec_eq_scale_ae (p : Parameters) (D : Rule p) (hD : PreStrong p D) :
    ∀ᵐ h ∂i11Law p, ∀ (r : ℝ) (z : Space p.d), (D (t18wlRec r z h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := by
  have hid := (i11_isNormalizedLGF_id p).1
  filter_upwards [hD.weyl (i11Law p) id hid.isLGFPlusCont,
    hD.length (i11Law p) id hid.isLGFPlusCont] with h hW hL r z
  exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL _

/-- **T18-WL for canonical rules**: bounded metric balls come from
`I13CanonicalBoundedBallsInput` (a consequence of the transfer bundle). -/
theorem t18wl_workingLocality_canonical (p : Parameters) (hBB : I13CanonicalBoundedBallsInput p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) {a b : ℝ} (ha1 : a < 1) (hb1 : 1 < b) {ι : Type*} [Countable ι]
    (Θ : Space p.d → ℤ → ι → T18WLData p.d) (hΘ : ∀ z j k, (Θ z j k).Fits a b z j) :
    T18PDbWorkingLocality p a b (t18wlWork p D E Θ) :=
  t18wl_workingLocality p D E hDpre hEpre (hBB D hD) (hBB E hE) ha1 hb1 Θ hΘ

/-- **T18-WL from the A-form transfer bundle** (`XferS11InputsA`, available in Theorem 1.2's
assembly as `asm6_xferS11InputsA`), for canonical `PreStrong` rules. -/
theorem t18wl_workingLocality_xferA (p : Parameters) (H : XferS11InputsA p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {a b : ℝ} (ha1 : a < 1) (hb1 : 1 < b) {ι : Type*} [Countable ι]
    (Θ : Space p.d → ℤ → ι → T18WLData p.d) (hΘ : ∀ z j k, (Θ z j k).Fits a b z j) :
    T18PDbWorkingLocality p a b (t18wlWork p D E Θ) :=
  t18wl_workingLocality_canonical p (I13CanonicalBoundedBallsInput_holdsA H) hD hDpre hE hEpre
    ha1 hb1 Θ hΘ

/-- **The dense working form for SV-18's working events** (`t18pdb_denseWorking_of_locality`):
Lemma 2.9's dense working-label input at the good levels `t18pdbGoodLevels p q₀ Work`, with
`q₀ = q₀(d, a, b)` fixed before the pair and the profile family. -/
theorem t18wl_denseWorking (p : Parameters) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (D E : Rule p), PreStrong p D → PreStrong p E →
      (∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) →
      (∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) →
      ∀ {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d),
        (∀ z j k, (Θ z j k).Fits a b z j) →
        S18DenseWorkingLabelConcentrationInput (i11Law p) (t18wlWork p D E Θ)
          (t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)) := by
  obtain ⟨q₀, hq₀, hW⟩ := t18pdb_denseWorking_of_locality p ha (ha1.trans hb1)
  refine ⟨q₀, hq₀, ?_⟩
  intro D E hDpre hEpre hBD hBE ι _ Θ hΘ
  exact hW _ (t18wl_workingLocality p D E hDpre hEpre hBD hBE ha1 hb1 Θ hΘ)

end PositiveQMetric

#print axioms PositiveQMetric.t18wl_curveLength_le
#print axioms PositiveQMetric.t18wl_len_eq
#print axioms PositiveQMetric.t18wl_weightedLen_eq
#print axioms PositiveQMetric.t18wl_weightedDistOn_eq
#print axioms PositiveQMetric.t18wl_activeInterval_iff
#print axioms PositiveQMetric.t18wl_strictRestoration_iff
#print axioms PositiveQMetric.t18wl_localWorkingEvent_congr
#print axioms PositiveQMetric.t18wl_localWorkingEvent_congr_data
#print axioms PositiveQMetric.t18wl_exists_FU
#print axioms PositiveQMetric.t18wl_sphereAvg_congr
#print axioms PositiveQMetric.t18wl_rule_good
#print axioms PositiveQMetric.t18wl_nullMeasurable_event
#print axioms PositiveQMetric.t18wl_workingLocality
#print axioms PositiveQMetric.t18wl_locality_restrict
#print axioms PositiveQMetric.t18wl_rec_eq_scale_ae
#print axioms PositiveQMetric.t18wl_workingLocality_canonical
#print axioms PositiveQMetric.t18wl_workingLocality_xferA
#print axioms PositiveQMetric.t18wl_denseWorking
