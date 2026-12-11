import PositiveQMetric.S18.AssemblyLabelGeometry
import PositiveQMetric.S18.AssemblyNesting
import PositiveQMetric.S18.AssemblyHybridData
import PositiveQMetric.S18.AssemblyAdmissible

/-!
# The ledger's hybrid data from restoration windows and the cubical geometry

`hybridLedgerData_of_obligations` (run e) needs, besides S17's hybrid obligations, the
**separation facts** of the target weight `w_Z = e^{ξ F_Z}`, `F_Z = Σ_{i∈Z} f_i`:
`w_Z ≤ 1` off the restoration windows, on the buffers, on the other labels' activity regions and
on the window codes where `f_i ≤ 0`; window **nesting**; the window codes, their continuity and
admissibility. `s18_hybridLedgerData_windows` derives all of them from:
- the cubical geometry: activity regions `U j ⊆ s18CBall (z j) (wm rad j)`, positive supports
  inside `s18CBall (z i) (wm rad i)` and inside S17's working region `W i`, color separation
  `wm (rad i + rad j) < ρ(z i − z j)`;
- restoration windows `[ra Z i, rb Z i]` of the common path that contain every visit of the
  insertion region `s18CBall (z i) (wm rad i)` (first and last visits), are pairwise disjoint
  within `Z`, and have endpoints outside `W i` (S17's admissible codes);
- the buffers inside `K` and inside the insertion region, where `f_i ≤ 0`;
- S17's weight bound on the window (`wS ≤ W₀`, `W₀ (rb − ra) ≤ A`), its hybrid obligation, and
  the near-maximal lower bound.

With color separation no active shortcut of a label outside `Z` meets an insertion region of
`Z`, so every such shortcut is retained (nothing is swallowed).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- `e^{ξ F} ≤ 1` where every summand of `F = Σ f_i` is `≤ 0`. -/
theorem s18_expSum_le_one {d : ℕ} {α : Type*} (Z : Finset α) (f : α → Space d → ℝ) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (x : Space d) (hx : ∀ i ∈ Z, f i x ≤ 0) :
    Real.exp (ξ * ∑ i ∈ Z, f i x) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hξ (Finset.sum_nonpos hx)

/-- Continuity of the `E`-image of a curve from `E ≤ C·D` and continuity of its `D`-image. -/
theorem s18_continuousOn_pt_of_comparison {X : Type*} (D E : ExtMetric X) {C : ℝ}
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) (P : ℝ → X) (s : Set ℝ)
    (hP : ContinuousOn (D.pt ∘ P) s) : ContinuousOn (E.pt ∘ P) s := by
  have hlip : LipschitzWith (Real.toNNReal C) (fun z : D.Space => E.pt (D.val z)) := by
    intro u v
    change E (D.val u, D.val v) ≤ (Real.toNNReal C : ℝ≥0∞) * D (D.val u, D.val v)
    exact hcomp _ _
  have h := hlip.continuous.comp_continuousOn hP
  refine h.congr fun τ _ => ?_
  simp only [Function.comp_apply, ExtMetric.val_pt]

/-- A unit-speed curve is continuous on its interval. -/
theorem s18_continuousOn_of_unitSpeed {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : HasUnitSpeedOn f (Icc a b)) : ContinuousOn f (Icc a b) := by
  have hlip : LipschitzOnWith 1 f (Icc a b) := by
    intro x hx y hy
    rw [ENNReal.coe_one, one_mul]
    rcases le_total x y with hxy | hxy
    · have h1 := eVariationOn.edist_le f (s := Icc a b ∩ Icc x y) ⟨hx, le_rfl, hxy⟩
        ⟨hy, hxy, le_rfl⟩
      rw [hf hx hy] at h1
      rw [edist_dist x y, Real.dist_eq, abs_of_nonpos (by linarith)]
      simpa using h1
    · have h1 := eVariationOn.edist_le f (s := Icc a b ∩ Icc y x) ⟨hy, le_rfl, hxy⟩
        ⟨hx, hxy, le_rfl⟩
      rw [hf hy hx] at h1
      rw [edist_comm, edist_dist x y, Real.dist_eq, abs_of_nonneg (by linarith)]
      simpa using h1
  exact hlip.continuousOn

open Classical in
/-- **The ledger's per-output hybrid data from restoration windows**, in the cubical geometry. -/
theorem s18_hybridLedgerData_windows {S : Type*} [MeasurableSpace S] {d : ℕ}
    (Dm Em : S → LSCMetric (Space d)) (s : S) (hval : Continuous (Em s).toExtMetric.val)
    (K : Set (Space d)) {α : Type*} [DecidableEq α] (labels : Finset α)
    (fam : Finset (Finset α)) (hfamL : ∀ Z ∈ fam, Z ⊆ labels)
    {q δ Cl c₁ Arest S' ξ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁) (hbudget : 0 ≤ 2 * Arest * q * S')
    (hξ : 0 ≤ ξ)
    (hcomp : ∀ x y, (Em s).toExtMetric (x, y) ≤ ENNReal.ofReal Cl * (Dm s).toExtMetric (x, y))
    (P : ℝ → Space d) (hPc : Continuous P) {L : ℝ}
    (hunit : HasUnitSpeedOn ((Dm s).toExtMetric.pt ∘ P) (Icc 0 L)) (hPK : MapsTo P (Icc 0 L) K)
    -- the active labels and their shortcuts
    (activeOf : Finset α → Finset α) (hactZ : ∀ Z ∈ fam, activeOf Z ⊆ Z)
    (sa sb : α → ℝ) (U : α → Set (Space d))
    (hsab : ∀ j ∈ fam.biUnion activeOf, sa j ≤ sb j)
    (hmaps : ∀ j ∈ fam.biUnion activeOf, MapsTo P (Icc (sa j) (sb j)) (U j))
    (hstrict : ∀ j ∈ fam.biUnion activeOf, (Em s).toExtMetric.weightedDistOn (fun _ => 1) (U j)
      (P (sa j), P (sb j)) < ENNReal.ofReal (c₁ * (sb j - sa j)))
    (hsdisj : ∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
      Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j')))
    (hssub : ∀ j ∈ fam.biUnion activeOf, 0 ≤ sa j ∧ sb j ≤ L)
    (hUK : ∀ j ∈ fam.biUnion activeOf, U j ⊆ K)
    -- the cubical geometry
    (z : α → Space d) (rad : α → ℝ) (wm : ℝ)
    (hcolor : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    (hUsub : ∀ j ∈ labels, U j ⊆ s18CBall (z j) (wm * rad j))
    (f : α → Space d → ℝ)
    (hposB : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ s18CBall (z i) (wm * rad i))
    (Fof : Finset α → Space d → ℝ) (hFof : ∀ Z ∈ fam, ∀ x, Fof Z x = ∑ i ∈ Z, f i x)
    -- restoration windows: all visits of the insertion regions, disjoint within `Z`
    (ra rb : Finset α → α → ℝ) (hrab : ∀ Z ∈ fam, ∀ i ∈ Z, ra Z i < rb Z i)
    (hsubZ : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧ rb Z i ≤ L)
    (hdisjZZ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i')))
    (hra : ∀ Z ∈ fam, ∀ i ∈ Z, P (ra Z i) ∈ s18CBall (z i) (wm * rad i))
    (hrb : ∀ Z ∈ fam, ∀ i ∈ Z, P (rb Z i) ∈ s18CBall (z i) (wm * rad i))
    (hout : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc 0 L, P τ ∈ s18CBall (z i) (wm * rad i) →
      τ ∈ Icc (ra Z i) (rb Z i))
    -- S17's data: working regions, the window's weight bound, buffers, obligation
    (wS : α → Space d → ℝ) (B W Bt U' : α → Set (Space d)) (A b' c1' W₀ : α → ℝ)
    (hposW : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ W i)
    (hendW : ∀ Z ∈ fam, ∀ i ∈ Z, P (ra Z i) ∉ W i ∧ P (rb Z i) ∉ W i)
    (hW₀ : ∀ i ∈ labels, 0 ≤ W₀ i)
    (hwS : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc (ra Z i) (rb Z i), wS i (P τ) ≤ W₀ i)
    (hAw : ∀ Z ∈ fam, ∀ i ∈ Z, W₀ i * (rb Z i - ra Z i) ≤ A i)
    (Oth : Finset α → α → Set (Space d))
    (hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ fam.biUnion activeOf \ Z, U j ⊆ Oth Z i)
    (buffers : α → ℕ → Set (Space d)) (hbufK : ∀ i ∈ labels, ∀ k, buffers i k ⊆ K)
    (hbufB : ∀ i ∈ labels, ∀ k, buffers i k ⊆ s18CBall (z i) (wm * rad i))
    (hbuff : ∀ i ∈ labels, ∀ k, ∀ w ∈ buffers i k, f i w ≤ 0)
    (rI : α → ℝ≥0∞)
    (hobl : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (n : ℕ) (c : S17.FiniteHybridCode (Space d) n),
      (s, c) ∈ S17.localHybridDomain Dm Em (wS i) (B i) (W i) (Bt i) (A i) (fun _ => Oth Z i) →
      (s, c) ∈ S17.localHybridObligation Dm Em (wS i) (U' i) (b' i) (c1' i) (f i) (buffers i) (rI i)
        (ENNReal.ofReal (2 * Arest * q * S')))
    -- the near-maximal lower bound at the target weight
    (hlower : ∀ Z ∈ fam, ENNReal.ofReal (Cl * L - δ * S') ≤
      (Em s).toExtMetric.weightedDistOn (fun x => Real.exp (ξ * Fof Z x)) K (P 0, P L)) :
    S18HybridLedgerData (Em s).toExtMetric K fam q δ Cl c₁ Arest P L S' activeOf sa sb U := by
  set Act := fam.biUnion activeOf with hAct
  set w : Finset α → Space d → ℝ := fun Z x => Real.exp (ξ * Fof Z x) with hwdef
  have hActL : ∀ j ∈ Act, j ∈ labels := by
    intro j hj
    obtain ⟨Z, hZ, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact hfamL Z hZ (hactZ Z hZ hjZ)
  -- the weight is `≤ 1` where every label of `Z` has `f_i ≤ 0`
  have hw1 : ∀ Z ∈ fam, ∀ x, (∀ i ∈ Z, f i x ≤ 0) → w Z x ≤ 1 := by
    intro Z hZ x hx
    simp only [hwdef]
    rw [hFof Z hZ x]
    exact s18_expSum_le_one Z f hξ x hx
  -- insertion regions of distinct labels are disjoint
  have hballs : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j →
      Disjoint (s18CBall (z i) (wm * rad i)) (s18CBall (z j) (wm * rad j)) := by
    intro i hi j hj hij
    refine s18CBall_disjoint ?_
    have := hcolor i hi j hj hij
    linarith
  -- a point of another label's insertion region has `f_i ≤ 0`
  have hfoff : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → ∀ x ∈ s18CBall (z j) (wm * rad j),
      f i x ≤ 0 := by
    intro i hi j hj hij x hx
    by_contra hpos
    exact Set.disjoint_left.mp (hballs i hi j hj hij) (hposB i hi x (lt_of_not_ge hpos)) hx
  -- activity regions of labels outside `Z` carry no positive part of `Z`'s profiles
  have hUoff : ∀ Z ∈ fam, ∀ j ∈ Act \ Z, ∀ x ∈ U j, ∀ i ∈ Z, f i x ≤ 0 := by
    intro Z hZ j hj x hx i hi
    obtain ⟨hjA, hjZ⟩ := Finset.mem_sdiff.mp hj
    have hij : i ≠ j := fun h => hjZ (h ▸ hi)
    exact hfoff i (hfamL Z hZ hi) j (hActL j hjA) hij x (hUsub j (hActL j hjA) hx)
  -- a path time where `f_i > 0` lies in the window of `i`
  have hinwin : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc 0 L, 0 < f i (P τ) → τ ∈ Icc (ra Z i) (rb Z i) :=
    fun Z hZ i hi τ hτ hpos => hout Z hZ i hi τ hτ (hposB i (hfamL Z hZ hi) _ hpos)
  -- the window codes
  have hOc : ∀ Z : Finset α, ∀ i : α, Continuous fun σ : unitInterval =>
      P (ra Z i + (σ : ℝ) * (rb Z i - ra Z i)) := fun Z i => by fun_prop
  let O : Finset α → α → C(unitInterval, Space d) := fun Z i => ⟨_, hOc Z i⟩
  have hOcode : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ σ : unitInterval,
      O Z i σ = P (ra Z i + (σ : ℝ) * (rb Z i - ra Z i)) := fun _ _ _ _ _ => rfl
  have hφ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ σ ∈ Icc (0 : ℝ) 1,
      ra Z i + σ * (rb Z i - ra Z i) ∈ Icc (ra Z i) (rb Z i) := by
    intro Z hZ i hi σ hσ
    have h1 := (hrab Z hZ i hi).le
    constructor <;> nlinarith [hσ.1, hσ.2]
  have hwinL : ∀ Z ∈ fam, ∀ i ∈ Z, Icc (ra Z i) (rb Z i) ⊆ Icc 0 L := fun Z hZ i hi =>
    Icc_subset_Icc (hsubZ Z hZ i hi).1 (hsubZ Z hZ i hi).2
  have hExt : ∀ Z ∈ fam, ∀ i ∈ Z, EqOn (IccExtend zero_le_one (O Z i))
      (P ∘ fun σ => ra Z i + σ * (rb Z i - ra Z i)) (Icc 0 1) := by
    intro Z _ i _ σ hσ
    simp only [Function.comp_apply]
    rw [IccExtend_of_mem zero_le_one _ hσ]
    rfl
  have hPE : ContinuousOn ((Em s).toExtMetric.pt ∘ P) (Icc 0 L) :=
    s18_continuousOn_pt_of_comparison _ _ hcomp P _ (s18_continuousOn_of_unitSpeed hunit)
  have hOE : ∀ Z ∈ fam, ∀ i ∈ Z,
      ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one (O Z i)) (Icc 0 1) := by
    intro Z hZ i hi
    have hmaps' : MapsTo (fun σ : ℝ => ra Z i + σ * (rb Z i - ra Z i)) (Icc 0 1) (Icc 0 L) :=
      fun σ hσ => hwinL Z hZ i hi (hφ Z hZ i hi σ hσ)
    have h := hPE.comp (by fun_prop : Continuous fun σ : ℝ => ra Z i + σ * (rb Z i - ra Z i)).continuousOn
      hmaps'
    refine h.congr fun σ hσ => ?_
    simp only [Function.comp_apply]
    rw [hExt Z hZ i hi hσ]
    rfl
  have hOK : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, O Z i u ∈ K := by
    intro Z hZ i hi u
    rw [hOcode Z hZ i hi u]
    exact hPK (hwinL Z hZ i hi (hφ Z hZ i hi u ⟨u.2.1, u.2.2⟩))
  -- `w ≤ 1` on the window codes where `f_i ≤ 0`
  have hOw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, f i (O Z i u) ≤ 0 → w Z (O Z i u) ≤ 1 := by
    intro Z hZ i hi u hfi
    refine hw1 Z hZ _ fun i' hi' => ?_
    by_cases hii' : i' = i
    · exact hii' ▸ hfi
    · by_contra hpos
      rw [hOcode Z hZ i hi u] at hpos
      have hτ := hφ Z hZ i hi u ⟨u.2.1, u.2.2⟩
      have h' := hinwin Z hZ i' hi' _ (hwinL Z hZ i hi hτ) (lt_of_not_ge hpos)
      exact Set.disjoint_left.mp (hdisjZZ Z hZ i hi i' hi' (Ne.symm hii')) hτ h'
  have hUw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ Act \ Z, ∀ x ∈ U j, f i x ≤ 0 → w Z x ≤ 1 :=
    fun Z hZ _ _ j hj x hx _ => hw1 Z hZ x (hUoff Z hZ j hj x hx)
  -- endpoint costs: `w ≤ 1` on the buffers
  have hcostT : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ k x y, x ∈ K → y ∈ K →
      (Em s).toExtMetric.weightedDistOn (w Z) K (x, y) ≤
        S17.restorationEndpointCost (Em s).toExtMetric (buffers i k) x y := by
    intro Z hZ i hi
    refine hcostT_of_buffers (Em s).toExtMetric K (w Z) (buffers i) (hbufK i (hfamL Z hZ hi))
      fun k x hx => hw1 Z hZ x fun i' hi' => ?_
    by_cases hii' : i' = i
    · exact hii' ▸ hbuff i (hfamL Z hZ hi) k x hx
    · exact hfoff i' (hfamL Z hZ hi') i (hfamL Z hZ hi) hii' x (hbufB i (hfamL Z hZ hi) k hx)
  -- admissibility of the window codes
  have hadm : ∀ Z ∈ fam, ∀ i ∈ Z,
      (s, O Z i) ∈ S17.localAdmissibleCodes Dm Em (wS i) (B i) (W i) (A i) := by
    intro Z hZ i hi
    exact s18_admissible_visitCode Dm Em (wS i) (B i) (W i) (A i) s P hunit hcomp
      (hsubZ Z hZ i hi).1 (hrab Z hZ i hi).le (hsubZ Z hZ i hi).2 (O Z i) (hOcode Z hZ i hi)
      (hW₀ i (hfamL Z hZ hi)) (hwS Z hZ i hi) (hAw Z hZ i hi) (hendW Z hZ i hi).1
      (hendW Z hZ i hi).2
  -- nesting: every active shortcut outside `Z` misses `Z`'s insertion regions
  have hnest := hnest_of_regions P fam activeOf sa sb U hsab hssub hmaps
    (fun i => s18CBall (z i) (wm * rad i)) ra rb hra hrb hout (fun Z hZ i hi j hj => by
      right
      obtain ⟨hjA, hjZ⟩ := Finset.mem_sdiff.mp hj
      have hij : i ≠ j := fun h => hjZ (h ▸ hi)
      exact ((hballs i (hfamL Z hZ hi) j (hActL j hjA) hij).mono_right
        (hUsub j (hActL j hjA))).symm)
  -- the weight off the windows
  have hweight : ∀ Z ∈ fam, ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ s18Retained Act Z sa sb (ra Z) (rb Z), Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra Z i) (rb Z i))) → ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1 := by
    intro Z hZ
    refine hweight_of_offWindows (w Z) P Z _ sa sb (ra Z) (rb Z) fun τ hτ hoff => ?_
    refine hw1 Z hZ _ fun i hi => ?_
    by_contra hpos
    have hpos' := lt_of_not_ge hpos
    have hwin := hinwin Z hZ i hi τ hτ hpos'
    have hpW := hposW i (hfamL Z hZ hi) _ hpos'
    rcases eq_or_lt_of_le hwin.1 with h1 | h1
    · exact (hendW Z hZ i hi).1 (h1 ▸ hpW)
    rcases eq_or_lt_of_le hwin.2 with h2 | h2
    · exact (hendW Z hZ i hi).2 (h2 ▸ hpW)
    exact hoff i hi ⟨h1, h2⟩
  have hwU : ∀ Z ∈ fam, ∀ j ∈ s18Retained Act Z sa sb (ra Z) (rb Z), ∀ x ∈ U j, w Z x ≤ 1 :=
    fun Z hZ j hj x hx => hw1 Z hZ x (hUoff Z hZ j (Finset.mem_filter.mp hj).1 x hx)
  exact hybridLedgerData_of_obligations Dm Em s hval K fam hCl hc₁ hbudget hcomp P hunit activeOf
    sa sb U hsab hmaps hstrict hsdisj hUK ra rb hrab hsubZ hdisjZZ hnest O hOcode hOE hOK f w hOw
    hUw wS B W Bt U' A b' c1' Oth hOth buffers hcostT hadm rI hobl hweight hwU hlower

end PositiveQMetric

#print axioms PositiveQMetric.s18_continuousOn_of_unitSpeed
#print axioms PositiveQMetric.s18_hybridLedgerData_windows
