import ParameterizedWalk.Walk.LiteralCoupling
import ParameterizedWalk.Coupling.ReferenceProof
import ParameterizedWalk.Glue.RefGraphGeometry
import ParameterizedWalk.Glue.AdmissibleMass
import ParameterizedWalk.Revised.Setting
import ParameterizedWalk.Revised.BoundaryStarts

/-!
# The graph transfer of the revised §1.4 (survey A, gap M1)

The revised paper runs the walk on `(V̄_n[V], Ē_n[V])` (the reference graph `refGraph (G n) hfin V`), the frozen statements on
`(V̄_n[U], Ē_n[U])`. Up to the exit from `U` the two walks agree in law (Paper Lemma 2.22, `lemma222Input`), and couplings
transfer (`IsReferenceGraph.exists_coupling_of_coupling`), since `refGraph T hfin V` is a reference graph for `U ⊆ V`
(`isReferenceGraph_refGraph_outer`).

* `lemma222_outer`: the law form, with the connectedness and summability inputs discharged in the setting of §1.4;
* `exists_coupling_outer_of_coupling`: **a coupling of the walk on `V̄[U]` from `l` transfers to the walk on `V̄[V]` from
  `l`**, with equal measures of the events of (1.19);
* `exists_coupling_of_start_notMem`: from a start `v ∉ V[U]` the product coupling bounds the event of (1.19) by an event of
  the target alone (survey A, gap M2(b));
* `connected_refGraph_U`, `connected_refGraph_V`, `eventually_exists_walk`: the inputs in the setting of §1.4 (the walk on
  `(V̄_n[V], Ē_n[V])` exists for all large `n`);
* `ruleSelection`, `startRule_eq_ruleSelection`, `isStartSelection_ruleSelection`: the start selection into `V̄_n[U]` that
  follows the printed rule whenever `z^n ∈ V̄_n[U]` (a frozen `IsStartSelection`, so the sealed statements apply to it).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Revised

variable {d : ℕ}

section Transfer

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U V : Set (Euc d)} {μ : Measure (Euc d)}

/-- **The coupling transfer from `V̄[U]` to `V̄[V]`** (gap M1): a coupling `Q₀` of the walk on `refGraph T hfin U` from
`l ∈ V̄[U]` with a law on a standard Borel space `F` gives a coupling `Q` of the walk on `refGraph T hfin V` from the same
vertex with the same law on `F`, and the events of (1.19) (exit from `U`) have equal measures. -/
theorem exists_coupling_outer_of_coupling (hUV : U ⊆ V) (hU : IsOpen U)
    (hconnU : (refGraph T hfin U).toSimpleGraph.Connected) (hconnV : (refGraph T hfin V).toSimpleGraph.Connected)
    (hsU : Summable fun v : closedCellsMeeting T U => cellMass T μ v)
    (hsV : Summable fun v : closedCellsMeeting T V => cellMass T μ v)
    {𝓨 : ProcessFamily (closedCellsMeeting T U)} (hwU : IsParamWalk T hfin U μ 𝓨)
    {𝓧 : ProcessFamily (closedCellsMeeting T V)} (hwV : IsParamWalk T hfin V μ 𝓧)
    (l : closedCellsMeeting T U) {F : Type*} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    {Q₀ : Measure (𝓨.Ω × F)} [IsProbabilityMeasure Q₀] (hQ₀ : Q₀.map Prod.fst = 𝓨.P l) :
    ∃ Q : Measure (𝓧.Ω × F), IsProbabilityMeasure Q ∧ Q.map Prod.fst = 𝓧.P (includeCells T hUV l) ∧
      Q.map Prod.snd = Q₀.map Prod.snd ∧
      ∀ c : F → PathSpace d, AEMeasurable c (Q₀.map Prod.snd) → ∀ a : ℝ≥0∞,
        Q {p | a ≤ stoppedSup (fun w : closedCellsMeeting T V => T.pos w) U (𝓧.trajectory p.1) (c p.2).path} =
          Q₀ {p | a ≤ stoppedSup (fun w : closedCellsMeeting T U => T.pos w) U (𝓨.trajectory p.1) (c p.2).path} := by
  have hntU : Nontrivial (closedCellsMeeting T U) := hwU.nontrivial l
  have hntV : Nontrivial (closedCellsMeeting T V) := hwV.nontrivial (includeCells T hUV l)
  have href : IsReferenceGraph T U μ (refGraph T hfin U) Subtype.val (refRate T hfin U μ) :=
    isReferenceGraph_refGraph hconnU (fun v => hwU.cellMass_pos v) hsU
  have href' : IsReferenceGraph T U μ (refGraph T hfin V) Subtype.val (refRate T hfin V μ) :=
    isReferenceGraph_refGraph_outer hUV hconnV (fun v => hwV.cellMass_pos v) hsV
  obtain ⟨hmin, hw⟩ := hwU
  obtain ⟨hmin', hw'⟩ := hwV
  have hez : href.vertex l = l := href.vertex_eq l.2
  have hez' : href'.vertex l = includeCells T hUV l := href'.vertex_eq (a := includeCells T hUV l) l.2
  obtain ⟨Q, hQp, hQf, hQs, hQe⟩ :=
    href.exists_coupling_of_coupling href' hfin hU hw hw' l (Q₀ := Q₀) (by rw [hez]; exact hQ₀)
  rw [hez'] at hQf
  exact ⟨Q, hQp, hQf, hQs, hQe⟩

/-- **From a start off `V[U]`** (gap M2(b)): the product coupling of the walk on `V̄[V]` from `v ∉ V[U]` with the Wiener law
bounds the event of (1.19) by the event `a ≤ ‖v - z‖ + sup_t ‖z - c_t‖` of the second coordinate alone. -/
theorem exists_coupling_of_start_notMem {𝓧 : ProcessFamily (closedCellsMeeting T V)} (hw : IsParamWalk T hfin V μ 𝓧)
    (hconn : (refGraph T hfin V).toSimpleGraph.Connected) {v : closedCellsMeeting T V}
    (hv : (v : T.V) ∉ cellsMeeting T U) (c : BrownianPath d → PathSpace d) (z : Euc d) :
    ∃ Q : Measure (𝓧.Ω × BrownianPath d), IsProbabilityMeasure Q ∧ Q.map Prod.fst = 𝓧.P v ∧
      Q.map Prod.snd = euclideanWienerLaw d ∧
      ∀ a : ℝ≥0∞, Q {p | a ≤ stoppedSup (fun w : closedCellsMeeting T V => T.pos w) U (𝓧.trajectory p.1) (c p.2).path} ≤
        euclideanWienerLaw d {ω | a ≤ edist (T.pos v) z + ⨆ t, edist z ((c ω).path t)} := by
  set Q : Measure (𝓧.Ω × BrownianPath d) := (𝓧.P v).prod (euclideanWienerLaw d) with hQdef
  have hQp : IsProbabilityMeasure Q := by rw [hQdef]; infer_instance
  have hfst : Q.map Prod.fst = 𝓧.P v := by
    rw [hQdef, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : Q.map Prod.snd = euclideanWienerLaw d := by
    rw [hQdef, Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨Q, hQp, hfst, hsnd, fun a => ?_⟩
  have hae : ∀ᵐ p ∂Q, ∀ c' : ℝ≥0 → Euc d,
      stoppedSup (fun w : closedCellsMeeting T V => T.pos w) U (𝓧.trajectory p.1) c' ≤
        ⨆ t, edist (T.pos v) (c' t) := by
    have h1 := ae_stoppedSup_le_of_start_notMem hw hconn hv
    rw [← hfst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  calc Q {p | a ≤ stoppedSup (fun w : closedCellsMeeting T V => T.pos w) U (𝓧.trajectory p.1) (c p.2).path}
      ≤ Q (Prod.snd ⁻¹' {ω | a ≤ edist (T.pos v) z + ⨆ t, edist z ((c ω).path t)}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with p hp hpa
        change a ≤ edist (T.pos v) z + ⨆ t, edist z ((c p.2).path t)
        refine (hpa.trans (hp _)).trans (iSup_le fun t => ?_)
        exact (edist_triangle _ z _).trans (add_le_add le_rfl (le_iSup (fun t => edist z ((c p.2).path t)) t))
    _ ≤ Q.map Prod.snd {ω | a ≤ edist (T.pos v) z + ⨆ t, edist z ((c ω).path t)} :=
        Measure.le_map_apply measurable_snd.aemeasurable _
    _ = _ := by rw [hsnd]

end Transfer

/-! ## In the setting of §1.4 -/

section Setting

variable {G : ℕ → OrthogonalTiling d} {U V D : Set (Euc d)}

/-- The reference graph of `V` is connected, for every `n` (blueprint W1 Remark 1.4.A with `V` in place of `U`). -/
theorem connected_refGraph_V (h : Domains d U V D) (hG : IsTilingSequenceFor G D) (n : ℕ) :
    (refGraph (G n) (hG.locallyFinite n) V).toSimpleGraph.Connected :=
  hG.connected_refGraph h.two_le h.isOpen_V h.isConnected_V h.V_subset_D n

/-- The reference graph of `U` is connected, for every `n`. -/
theorem connected_refGraph_U (h : Domains d U V D) (hG : IsTilingSequenceFor G D) (n : ℕ) :
    (refGraph (G n) (hG.locallyFinite n) U).toSimpleGraph.Connected :=
  hG.connected_refGraph h.two_le h.isOpen_U h.isConnected_U h.U_subset_D n

/-- **The walk of §1.4 exists for all large `n`**, for an admissible measure in the sense of the frozen `IsAdmissible`
(in particular for `μ = λ_d`, `isAdmissible_volume_restrict`). -/
theorem eventually_exists_walk (h : Domains d U V D) (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)}
    (hμ : IsAdmissible D μ) :
    ∀ᶠ n in atTop, ∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V), IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧 :=
  hμ.eventually_exists_isParamWalk hG h.two_le h.isOpen_D h.bounded_D h.isOpen_V h.isConnected_V h.bounded_V
    h.closure_V_subset

/-- The vertex of `V̄[U]` seen in `V̄[V]` is the same vertex. -/
@[simp] lemma coe_includeCells (T : OrthogonalTiling d) {U V : Set (Euc d)} (h : U ⊆ V) (l : closedCellsMeeting T U) :
    ((includeCells T h l : closedCellsMeeting T V) : T.V) = l := rfl

open Classical in
/-- **The start selection into `V̄_n[U]` that follows the printed rule**: `z^n` (`startRule`) when it lies in `V̄_n[U]`,
otherwise the value of a given selection `s₀`. -/
noncomputable def ruleSelection (G : ℕ → OrthogonalTiling d) {U V : Set (Euc d)} (hUV : U ⊆ V)
    (e : (n : ℕ) → (G n).V → ℕ) (s₀ : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) (n : ℕ) (z : Euc d) :
    closedCellsMeeting (G n) U :=
  if h : ∃ l : closedCellsMeeting (G n) U, startRule (G n) V (e n) z = some (includeCells (G n) hUV l)
  then h.choose else s₀ n z

theorem startRule_eq_ruleSelection {G : ℕ → OrthogonalTiling d} {U V : Set (Euc d)} {hUV : U ⊆ V}
    {e : (n : ℕ) → (G n).V → ℕ} {s₀ : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} {n : ℕ} {z : Euc d}
    (h : ∃ l : closedCellsMeeting (G n) U, startRule (G n) V (e n) z = some (includeCells (G n) hUV l)) :
    startRule (G n) V (e n) z = some (includeCells (G n) hUV (ruleSelection G hUV e s₀ n z)) := by
  classical
  simp only [ruleSelection, h, dite_true]
  exact h.choose_spec

theorem ruleSelection_of_not {G : ℕ → OrthogonalTiling d} {U V : Set (Euc d)} {hUV : U ⊆ V}
    {e : (n : ℕ) → (G n).V → ℕ} {s₀ : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} {n : ℕ} {z : Euc d}
    (h : ¬ ∃ l : closedCellsMeeting (G n) U, startRule (G n) V (e n) z = some (includeCells (G n) hUV l)) :
    ruleSelection G hUV e s₀ n z = s₀ n z := by
  classical
  simp only [ruleSelection, h, dite_false]

/-- `ruleSelection` is a start selection (`IsStartSelection`) if `s₀` is one. -/
theorem isStartSelection_ruleSelection (h : Domains d U V D) (hG : IsTilingSequenceFor G D)
    (e : (n : ℕ) → (G n).V → ℕ) {s₀ : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} (hs₀ : IsStartSelection G U s₀) :
    IsStartSelection G U (ruleSelection G h.subset_V e s₀) := by
  intro ε hε
  filter_upwards [eventually_dist_startRule_le h hG e hε, hs₀ ε hε] with n h1 h2 z hz
  by_cases hin : ∃ l : closedCellsMeeting (G n) U,
      startRule (G n) V (e n) z = some (includeCells (G n) h.subset_V l)
  · have key := h1 z (h.subset_V hz) _ (startRule_eq_ruleSelection (s₀ := s₀) hin)
    rwa [coe_includeCells] at key
  · rw [ruleSelection_of_not hin]
    exact h2 z hz

/-- **Paper Lemma 2.22 in the setting of §1.4** (gap M1, law form): from a start `l ∈ V̄_n[U]`, the walk on `(V̄_n[V], Ē_n[V])`
stopped at the exit from `U` has the law of the walk on `(V̄_n[U], Ē_n[U])` stopped there, in the two forms of
`Lemma222Input` (`denseSample`, and the stopped continuous versions). -/
theorem lemma222_outer (h : Domains d U V D) (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)} (hμD : μ Dᶜ = 0)
    {δ C : ℝ} (hdec : DecayCondition D μ δ C) (n : ℕ) (𝓨 : ProcessFamily (closedCellsMeeting (G n) U))
    (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (hwU : IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓨)
    (hwV : IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧) (l : closedCellsMeeting (G n) U) :
    AEMeasurable (fun ω => denseSample (fun v : closedCellsMeeting (G n) U => (G n).pos v) U (𝓨.trajectory ω))
        (𝓨.P l) ∧
      AEMeasurable (fun ω => denseSample (fun v : closedCellsMeeting (G n) V => (G n).pos v) U (𝓧.trajectory ω))
        (𝓧.P (includeCells (G n) h.subset_V l)) ∧
      (𝓨.P l).map (fun ω => denseSample (fun v : closedCellsMeeting (G n) U => (G n).pos v) U (𝓨.trajectory ω)) =
        (𝓧.P (includeCells (G n) h.subset_V l)).map
          (fun ω => denseSample (fun v : closedCellsMeeting (G n) V => (G n).pos v) U (𝓧.trajectory ω)) ∧
      ∀ (Y : 𝓨.Ω → C(ℝ≥0, Euc d)) (Y' : 𝓧.Ω → C(ℝ≥0, Euc d)),
        IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) U μ l 𝓨 Y →
        IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ (includeCells (G n) h.subset_V l) 𝓧 Y' →
        (𝓨.P l).map (walkPath U 𝓨 Y) =
          (𝓧.P (includeCells (G n) h.subset_V l)).map
            (fun ω => stoppedVersion (fun v : closedCellsMeeting (G n) V => (G n).pos v) U (𝓧.trajectory ω) (Y' ω)) := by
  have hd1 : 1 ≤ d := by have := h.two_le; omega
  exact lemma222Input d (G n) (hG.locallyFinite n) U V μ h.subset_V h.isOpen_U (connected_refGraph_U h hG n)
    (connected_refGraph_V h hG n) (summable_cellMass_refGraph hdec hμD hd1 h.bounded_D (G n) U)
    (summable_cellMass_refGraph hdec hμD hd1 h.bounded_D (G n) V) 𝓨 𝓧 hwU hwV l

end Setting

end ParameterizedWalk.Revised
