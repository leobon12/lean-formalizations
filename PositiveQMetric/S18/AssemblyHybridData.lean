import PositiveQMetric.S18.AssemblyHybridCurves
import PositiveQMetric.S18.AssemblyLedgerBuild

/-!
# The per-output ledger data (`S18HybridLedgerData`) from nested restoration windows

For each output `Z` and label `i ∈ Z` a restoration window `[ra Z i, rb Z i]` of the common path
(pairwise disjoint within `Z`). If every active shortcut of a label outside `Z` either misses all
of `Z`'s windows or lies inside one of them (**nesting**), the swallowed shortcuts of `i` are those
inside its window (`s18Swallowed`) and the retained ones those missing all windows
(`s18Retained`). `hybridLedgerData_of_nested` proves the retained/swallowed fields of
`S18HybridLedgerData` (subsets, cover, disjointness, inclusion, disjointness from the windows); the
target weight's conditions, the per-window hybrid costs (`hhybrid_of_swallowed`) and the
near-maximal lower bound are its inputs.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

open Classical in
/-- The shortcuts swallowed by the window of `i`: active shortcuts of labels outside `Z` inside it. -/
def s18Swallowed {α : Type*} [DecidableEq α] (Act Z : Finset α) (sa sb ra rb : α → ℝ) (i : α) :
    Finset α :=
  (Act \ Z).filter fun j => ra i ≤ sa j ∧ sb j ≤ rb i

open Classical in
/-- The retained shortcuts: active shortcuts of labels outside `Z` missing all windows of `Z`. -/
def s18Retained {α : Type*} [DecidableEq α] (Act Z : Finset α) (sa sb ra rb : α → ℝ) :
    Finset α :=
  (Act \ Z).filter fun j => ∀ i ∈ Z, Disjoint (Icc (sa j) (sb j)) (Icc (ra i) (rb i))

open Classical in
/-- **`S18HybridLedgerData` from nested restoration windows.** -/
theorem hybridLedgerData_of_nested {X α : Type*} [DecidableEq α] (E : ExtMetric X) (K : Set X)
    (fam : Finset (Finset α)) (q δ Cl c₁ Arest : ℝ) (P : ℝ → X) (L S : ℝ)
    (activeOf : Finset α → Finset α) (sa sb : α → ℝ) (U : α → Set X)
    (hsab : ∀ j ∈ fam.biUnion activeOf, sa j ≤ sb j)
    (ra rb : Finset α → α → ℝ) (hrab : ∀ Z ∈ fam, ∀ i ∈ Z, ra Z i ≤ rb Z i)
    (hsubZ : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧ rb Z i ≤ L)
    (hdisjZZ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i')))
    (hnest : ∀ Z ∈ fam, ∀ j ∈ fam.biUnion activeOf \ Z,
      (∀ i ∈ Z, Disjoint (Icc (sa j) (sb j)) (Icc (ra Z i) (rb Z i))) ∨
        ∃ i ∈ Z, ra Z i ≤ sa j ∧ sb j ≤ rb Z i)
    (w : Finset α → X → ℝ)
    (hweight : ∀ Z ∈ fam, ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ s18Retained (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z),
        Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra Z i) (rb Z i))) → ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1)
    (hwU : ∀ Z ∈ fam, ∀ j ∈ s18Retained (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z),
      ∀ z ∈ U j, w Z z ≤ 1)
    (hhybrid : ∀ Z ∈ fam, ∀ i ∈ Z, E.weightedDistOn (w Z) K (P (ra Z i), P (rb Z i)) ≤
      ENNReal.ofReal (Cl * ((rb Z i - ra Z i) -
          ∑ j ∈ s18Swallowed (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z) i, (sb j - sa j)) +
        c₁ * ∑ j ∈ s18Swallowed (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z) i, (sb j - sa j) +
        2 * Arest * q * S))
    (hlower : ∀ Z ∈ fam, ENNReal.ofReal (Cl * L - δ * S) ≤ E.weightedDistOn (w Z) K (P 0, P L)) :
    S18HybridLedgerData E K fam q δ Cl c₁ Arest P L S activeOf sa sb U := by
  set Act := fam.biUnion activeOf with hAct
  refine ⟨w, fun Z => s18Retained Act Z sa sb (ra Z) (rb Z),
    fun Z i => s18Swallowed Act Z sa sb (ra Z) (rb Z) i, ra, rb, ?_, ?_, ?_, ?_, ?_, hrab, ?_,
    hsubZ, ?_, hdisjZZ, hweight, hwU, hhybrid, hlower⟩
  · intro Z _; exact Finset.filter_subset _ _
  · intro Z _ i _; exact Finset.filter_subset _ _
  · intro Z hZ j hj
    rcases hnest Z hZ j hj with h | ⟨i, hi, h⟩
    · left; exact Finset.mem_filter.mpr ⟨hj, h⟩
    · right; exact ⟨i, hi, Finset.mem_filter.mpr ⟨hj, h⟩⟩
  · intro Z _ i hi
    refine Finset.disjoint_left.mpr fun j hjR hjS => ?_
    have hR := (Finset.mem_filter.mp hjR).2 i hi
    obtain ⟨hjA, h1, h2⟩ := Finset.mem_filter.mp hjS
    have hjAct : j ∈ Act := (Finset.mem_sdiff.mp hjA).1
    exact Set.disjoint_left.mp hR ⟨le_rfl, hsab j hjAct⟩ ⟨h1, (hsab j hjAct).trans h2⟩
  · intro Z hZ i hi i' hi' hii'
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨hjA, h1, h2⟩ := Finset.mem_filter.mp hj
    obtain ⟨-, h1', h2'⟩ := Finset.mem_filter.mp hj'
    have hjAct : j ∈ Act := (Finset.mem_sdiff.mp hjA).1
    exact Set.disjoint_left.mp (hdisjZZ Z hZ i hi i' hi' hii') ⟨h1, (hsab j hjAct).trans h2⟩
      ⟨h1', (hsab j hjAct).trans h2'⟩
  · intro Z _ i _ j hj
    exact (Finset.mem_filter.mp hj).2
  · intro Z _ j hj i hi
    exact (Finset.mem_filter.mp hj).2 i hi

open Classical in
/-- **`S18HybridLedgerData` from S17's hybrid obligations** per restoration window: the swallowed
shortcuts' inserted curves are extracted from their strict weight-1 costs
(`exists_curve_of_weightedDistOn_one_lt`), each window's hybrid cost comes from
`hhybrid_of_swallowed`, and the retained/swallowed bookkeeping from `hybridLedgerData_of_nested`. -/
theorem hybridLedgerData_of_obligations {X S α : Type*} [MetricSpace X] [MeasurableSpace S]
    [DecidableEq α] (Dm Em : S → LSCMetric X) (s : S) (hval : Continuous (Em s).toExtMetric.val)
    (K : Set X) (fam : Finset (Finset α)) {q δ Cl c₁ Arest S' : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hbudget : 0 ≤ 2 * Arest * q * S')
    (hcomp : ∀ x y, (Em s).toExtMetric (x, y) ≤ ENNReal.ofReal Cl * (Dm s).toExtMetric (x, y))
    (P : ℝ → X) {L : ℝ} (hunit : HasUnitSpeedOn ((Dm s).toExtMetric.pt ∘ P) (Icc 0 L))
    (activeOf : Finset α → Finset α) (sa sb : α → ℝ) (U : α → Set X)
    (hsab : ∀ j ∈ fam.biUnion activeOf, sa j ≤ sb j)
    (hmaps : ∀ j ∈ fam.biUnion activeOf, MapsTo P (Icc (sa j) (sb j)) (U j))
    (hstrict : ∀ j ∈ fam.biUnion activeOf, (Em s).toExtMetric.weightedDistOn (fun _ => 1) (U j)
      (P (sa j), P (sb j)) < ENNReal.ofReal (c₁ * (sb j - sa j)))
    (hsdisj : ∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
      Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j')))
    (hUK : ∀ j ∈ fam.biUnion activeOf, U j ⊆ K)
    -- restoration windows, nested with the shortcuts
    (ra rb : Finset α → α → ℝ) (hrab : ∀ Z ∈ fam, ∀ i ∈ Z, ra Z i < rb Z i)
    (hsubZ : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧ rb Z i ≤ L)
    (hdisjZZ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i')))
    (hnest : ∀ Z ∈ fam, ∀ j ∈ fam.biUnion activeOf \ Z,
      (∀ i ∈ Z, Disjoint (Icc (sa j) (sb j)) (Icc (ra Z i) (rb Z i))) ∨
        ∃ i ∈ Z, ra Z i ≤ sa j ∧ sb j ≤ rb Z i)
    -- per window: the code, S17's data and obligation
    (O : Finset α → α → C(unitInterval, X))
    (hOcode : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ σ : unitInterval,
      O Z i σ = P (ra Z i + (σ : ℝ) * (rb Z i - ra Z i)))
    (hOE : ∀ Z ∈ fam, ∀ i ∈ Z,
      ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one (O Z i)) (Icc 0 1))
    (hOK : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, O Z i u ∈ K)
    (f : α → X → ℝ) (w : Finset α → X → ℝ)
    (hOw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, f i (O Z i u) ≤ 0 → w Z (O Z i u) ≤ 1)
    (hUw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ fam.biUnion activeOf \ Z, ∀ z ∈ U j,
      f i z ≤ 0 → w Z z ≤ 1)
    (wS : α → X → ℝ) (B W Bt U' : α → Set X) (A b' c1' : α → ℝ) (Oth : Finset α → α → Set X)
    (hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ fam.biUnion activeOf \ Z, U j ⊆ Oth Z i)
    (buffers : α → ℕ → Set X)
    (hcostT : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ k x y, x ∈ K → y ∈ K →
      (Em s).toExtMetric.weightedDistOn (w Z) K (x, y) ≤
        S17.restorationEndpointCost (Em s).toExtMetric (buffers i k) x y)
    (hadm : ∀ Z ∈ fam, ∀ i ∈ Z, (s, O Z i) ∈ S17.localAdmissibleCodes Dm Em (wS i) (B i) (W i) (A i))
    (rI : α → ℝ≥0∞)
    (hobl : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (n : ℕ) (c : S17.FiniteHybridCode X n),
      (s, c) ∈ S17.localHybridDomain Dm Em (wS i) (B i) (W i) (Bt i) (A i) (fun _ => Oth Z i) →
      (s, c) ∈ S17.localHybridObligation Dm Em (wS i) (U' i) (b' i) (c1' i) (f i) (buffers i) (rI i)
        (ENNReal.ofReal (2 * Arest * q * S')))
    -- the target weight off the windows and retained shortcuts, and near-maximality
    (hweight : ∀ Z ∈ fam, ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ s18Retained (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z),
        Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra Z i) (rb Z i))) → ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1)
    (hwU : ∀ Z ∈ fam, ∀ j ∈ s18Retained (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z),
      ∀ z ∈ U j, w Z z ≤ 1)
    (hlower : ∀ Z ∈ fam, ENNReal.ofReal (Cl * L - δ * S') ≤
      (Em s).toExtMetric.weightedDistOn (w Z) K (P 0, P L)) :
    S18HybridLedgerData (Em s).toExtMetric K fam q δ Cl c₁ Arest P L S' activeOf sa sb U := by
  set Act := fam.biUnion activeOf with hAct
  -- the inserted curves of all active shortcuts
  have hcurve : ∀ j ∈ Act, ∃ Q : C(unitInterval, X), Q 0 = P (sa j) ∧ Q 1 = P (sb j) ∧
      (∀ u, Q u ∈ U j) ∧ ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one Q) (Icc 0 1) ∧
      (Em s).toExtMetric.len (IccExtend zero_le_one Q) 0 1 < ENNReal.ofReal (c₁ * (sb j - sa j)) :=
    fun j hj => exists_curve_of_weightedDistOn_one_lt (Em s).toExtMetric hval (U j)
      (hmaps j hj ⟨le_rfl, hsab j hj⟩) (hmaps j hj ⟨hsab j hj, le_rfl⟩) (hstrict j hj)
  have : Nonempty C(unitInterval, X) := ⟨ContinuousMap.const _ (P 0)⟩
  choose! Ins hI0 hI1 hIU hIE hIlen using hcurve
  refine hybridLedgerData_of_nested (Em s).toExtMetric K fam q δ Cl c₁ Arest P L S' activeOf sa sb U
    hsab ra rb (fun Z hZ i hi => (hrab Z hZ i hi).le) hsubZ hdisjZZ hnest w hweight hwU ?_ hlower
  intro Z hZ i hi
  set Sw := s18Swallowed Act Z sa sb (ra Z) (rb Z) i with hSw
  have hSwA : ∀ j ∈ Sw, j ∈ Act \ Z := fun j hj => (Finset.mem_filter.mp hj).1
  have hSwAct : ∀ j ∈ Sw, j ∈ Act := fun j hj => (Finset.mem_sdiff.mp (hSwA j hj)).1
  exact hhybrid_of_swallowed Dm Em s (wS i) (B i) (W i) (Bt i) (U' i) (Oth Z i) (A i) (b' i) (c1' i)
    K (w Z) (f i) P hCl hc₁ hcomp hunit (hsubZ Z hZ i hi).1 (hrab Z hZ i hi) (hsubZ Z hZ i hi).2
    (O Z i) (hOcode Z hZ i hi) Sw sa sb
    (fun j hj => ⟨(Finset.mem_filter.mp hj).2.1, hsab j (hSwAct j hj), (Finset.mem_filter.mp hj).2.2⟩)
    (fun j hj j' hj' hjj' => hsdisj j (hSwAct j hj) j' (hSwAct j' hj') hjj')
    Ins (fun j hj => hI0 j (hSwAct j hj)) (fun j hj => hI1 j (hSwAct j hj))
    (fun j hj => (hIlen j (hSwAct j hj)).le) (hOE Z hZ i hi) (fun j hj => hIE j (hSwAct j hj))
    (hOK Z hZ i hi) (fun j hj u => hUK j (hSwAct j hj) (hIU j (hSwAct j hj) u))
    (hOw Z hZ i hi) (fun j hj u => hUw Z hZ i hi j (hSwA j hj) _ (hIU j (hSwAct j hj) u))
    (fun j hj u _ => hOth Z hZ i hi j (hSwA j hj) (hIU j (hSwAct j hj) u)) (buffers i) hbudget
    (hcostT Z hZ i hi) (hadm Z hZ i hi) (rI i) (hobl Z hZ i hi Sw.card)

end PositiveQMetric

#print axioms PositiveQMetric.hybridLedgerData_of_nested
#print axioms PositiveQMetric.hybridLedgerData_of_obligations
