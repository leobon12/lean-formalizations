import PositiveQMetric.S18.AssemblyActivityLink
import PositiveQMetric.S17.LocalWorkingEvent

/-!
# Local admissibility of a label's visit code (the domain of S17's path obligation)

S17's path obligation (`localPathObligation`) is quantified over the **locally admissible codes**
(`localAdmissibleCodes D E w B W A`): locally rectifiable in the data buffer `B` for `D` and `E`,
local budget `≤ A`, endpoints outside the insertion region `W`. For a visit code of a label along
a finite-length path:

* `s18_sum_weightedLen_le`: an ordered list of disjoint subintervals of `[a, b]` has total
  weighted length at most that of `[a, b]`;
* `s18_localBudget_le_weightedLen`: the local budget of a continuous locally rectifiable code is
  at most its total weighted length;
* `s18_localRectifiableIn_of_len`: a finite-length code is locally rectifiable in every set;
* `s18_admissible_code`: a continuous code with finite `D`- and `E`-length, total `w`-weighted
  `D`-length `≤ A` and endpoints outside `W` is locally admissible. So the remaining
  admissibility input of a label's visit is a **span bound** (weighted length of the visit
  `≤ A`) and the **choice of the visit window** with endpoints outside `W`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- An ordered list of disjoint subintervals of `[a, b]` has total weighted length at most that
of `[a, b]`. -/
theorem s18_sum_weightedLen_le {X : Type*} (D : ExtMetric X) (w : X → ℝ) (P : ℝ → X)
    (l : List (ℚ × ℚ)) :
    ∀ (a b : ℝ), l.Pairwise (fun p q => p.2 ≤ q.1) →
      (∀ p ∈ l, a ≤ (p.1 : ℝ) ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ b) → a ≤ b →
      (l.map (fun p => D.weightedLen w P p.1 p.2)).sum ≤ D.weightedLen w P a b := by
  induction l with
  | nil => intro a b _ _ _; simp
  | cons p l ih =>
    intro a b hpw hbd hab
    rw [List.pairwise_cons] at hpw
    obtain ⟨hp1, hp12, hp2⟩ := hbd p List.mem_cons_self
    have hp12' : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hp12
    have hrest : (l.map (fun p => D.weightedLen w P p.1 p.2)).sum ≤
        D.weightedLen w P p.2 b := by
      refine ih p.2 b hpw.2 (fun q hq => ?_) hp2
      obtain ⟨-, hq12, hq2⟩ := hbd q (List.mem_cons_of_mem _ hq)
      exact ⟨by exact_mod_cast hpw.1 q hq, hq12, hq2⟩
    rw [List.map_cons, List.sum_cons]
    calc D.weightedLen w P p.1 p.2 + (l.map (fun p => D.weightedLen w P p.1 p.2)).sum
        ≤ D.weightedLen w P p.1 p.2 + D.weightedLen w P p.2 b := add_le_add le_rfl hrest
      _ = D.weightedLen w P p.1 b := D.weightedLen_add w P hp12' hp2
      _ ≤ D.weightedLen w P a p.1 + D.weightedLen w P p.1 b := le_add_self
      _ = D.weightedLen w P a b := D.weightedLen_add w P hp1 (hp12'.trans hp2)

/-- The local budget of a continuous locally rectifiable code is at most its total weighted
length. -/
theorem s18_localBudget_le_weightedLen {X : Type*} [TopologicalSpace X] (D : LSCMetric X)
    (w : X → ℝ) (B W : Set X) (P : ℝ → X) (hP : Continuous P)
    (hlocal : S17.LocalRectifiableIn D.toExtMetric B P) :
    S17.LocalBudget D.toExtMetric w B W P ≤ D.toExtMetric.weightedLen w P 0 1 := by
  rw [S17.localBudget_eq_original D w B W P hP hlocal]
  refine iSup_le fun l => iSup_le fun hl => ?_
  refine s18_sum_weightedLen_le D.toExtMetric w P l 0 1 hl.1 (fun p hp => ?_) zero_le_one
  obtain ⟨h0, h12, h2, -⟩ := hl.2 p hp
  exact ⟨h0, h12, h2⟩

/-- A finite-length code is locally rectifiable in every set. -/
theorem s18_localRectifiableIn_of_len {X : Type*} (D : ExtMetric X) (B : Set X) (P : ℝ → X)
    (hlen : D.len P 0 1 < ∞) : S17.LocalRectifiableIn D B P := by
  intro a b ha hab hb _
  calc D.len P a b ≤ D.len P 0 1 :=
        LQGMetric.MetricGeometry.curveLength_mono (D.pt ∘ P) ha hb
    _ < ∞ := hlen

/-- **Local admissibility of a visit code**: continuous, finite `D`- and `E`-length, total
`w`-weighted `D`-length `≤ A`, endpoints outside `W`. -/
theorem s18_admissible_code {S X : Type*} [MeasurableSpace S] [MetricSpace X]
    (D E : S → LSCMetric X) (w : X → ℝ) (B W : Set X) (A : ℝ) (s : S)
    (code : C(unitInterval, X))
    (hDlen : (D s).toExtMetric.len (IccExtend zero_le_one code) 0 1 < ∞)
    (hElen : (E s).toExtMetric.len (IccExtend zero_le_one code) 0 1 < ∞)
    (hbudget : (D s).toExtMetric.weightedLen w (IccExtend zero_le_one code) 0 1 ≤
      ENNReal.ofReal A)
    (hend0 : code 0 ∉ W) (hend1 : code 1 ∉ W) :
    (s, code) ∈ S17.localAdmissibleCodes D E w B W A := by
  have hcont : Continuous (IccExtend (zero_le_one' ℝ) code) :=
    (ContinuousMap.IccExtendCM code).continuous
  have hlocD := s18_localRectifiableIn_of_len (D s).toExtMetric B _ hDlen
  refine ⟨⟨hlocD, ?_, ?_, ?_⟩, s18_localRectifiableIn_of_len (E s).toExtMetric B _ hElen⟩
  · exact (s18_localBudget_le_weightedLen (D s) w B W _ hcont hlocD).trans hbudget
  · rw [IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one)]
    exact hend0
  · rw [IccExtend_of_mem zero_le_one _ (right_mem_Icc.mpr zero_le_one)]
    exact hend1

/-- Lengths under a comparison `E ≤ C·D`. -/
theorem s18_len_le_of_comparison {X : Type*} (D E : ExtMetric X) {C : ℝ}
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) (P : ℝ → X) (a b : ℝ) :
    E.len P a b ≤ ENNReal.ofReal C * D.len P a b := by
  have hlip : LipschitzWith (Real.toNNReal C) (fun z : D.Space => E.pt (D.val z)) := by
    intro u v
    change E (D.val u, D.val v) ≤ (Real.toNNReal C : ℝ≥0∞) * D (D.val u, D.val v)
    exact hcomp _ _
  have h := (hlip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := D.pt ∘ P)
    (s := Icc a b) (mapsTo_univ _ _)
  exact h

/-- **Admissibility of a label's visit code on a unit-speed path**: the code
`σ ↦ P(u + σ(v − u))` of a window `[u, v] ⊆ [0, L]` of a unit-speed `D`-path, with `E ≤ C·D`,
weight `≤ W₀` along the window, `W₀ (v − u) ≤ A`, and window endpoints outside `W`. -/
theorem s18_admissible_visitCode {S X : Type*} [MeasurableSpace S] [MetricSpace X]
    (D E : S → LSCMetric X) (w : X → ℝ) (B W : Set X) (A : ℝ) (s : S) (P : ℝ → X) {L : ℝ}
    (hunit : HasUnitSpeedOn ((D s).toExtMetric.pt ∘ P) (Icc 0 L)) {C : ℝ}
    (hcomp : ∀ x y, (E s).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D s).toExtMetric (x, y))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) (code : C(unitInterval, X))
    (hcode : ∀ σ : unitInterval, code σ = P (u + (σ : ℝ) * (v - u)))
    {W₀ : ℝ} (hW₀ : 0 ≤ W₀) (hw : ∀ τ ∈ Icc u v, w (P τ) ≤ W₀) (hA : W₀ * (v - u) ≤ A)
    (hend0 : P u ∉ W) (hend1 : P v ∉ W) :
    (s, code) ∈ S17.localAdmissibleCodes D E w B W A := by
  set γ : ℝ → X := IccExtend zero_le_one code with hγ
  set φ : ℝ → ℝ := fun σ => u + σ * (v - u) with hφ
  have hext : EqOn γ (P ∘ φ) (Icc 0 1) := by
    intro σ hσ
    simp only [hγ, Function.comp_apply]
    rw [IccExtend_of_mem zero_le_one _ hσ, hcode]
  have hmono : MonotoneOn φ (Icc 0 1) := by
    intro a _ c _ hac; simp only [hφ]; nlinarith
  have hφc : ContinuousOn φ (Icc 0 1) := by fun_prop
  -- the code's `D`-length is the window length
  have hlenD : (D s).toExtMetric.len γ 0 1 = ENNReal.ofReal (v - u) := by
    unfold ExtMetric.len
    rw [LQGMetric.MetricGeometry.curveLength_congr (fun σ hσ => by
      simp only [Function.comp_apply]; rw [hext hσ])]
    change LQGMetric.MetricGeometry.curveLength (((D s).toExtMetric.pt ∘ P) ∘ φ) 0 1 = _
    rw [LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one hφc
      hmono]
    simp only [hφ, zero_mul, add_zero, one_mul, add_sub_cancel]
    exact curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv
  have hDfin : (D s).toExtMetric.len γ 0 1 < ∞ := by rw [hlenD]; exact ENNReal.ofReal_lt_top
  have hEfin : (E s).toExtMetric.len γ 0 1 < ∞ :=
    (s18_len_le_of_comparison _ _ hcomp γ 0 1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin)
  -- the weighted length is at most `W₀ (v − u)`
  have hwγ : ∀ σ ∈ Icc (0 : ℝ) 1, w ((D s).toExtMetric.val (((D s).toExtMetric.pt ∘ γ) σ)) ≤ W₀ := by
    intro σ hσ
    simp only [Function.comp_apply, ExtMetric.val_pt]
    rw [hext hσ]
    refine hw _ ⟨?_, ?_⟩ <;> simp only [hφ] <;> nlinarith [hσ.1, hσ.2]
  have hbudget : (D s).toExtMetric.weightedLen w γ 0 1 ≤ ENNReal.ofReal A := by
    unfold ExtMetric.weightedLen
    calc HigherDimLQGMetric.weightedLength (w ∘ (D s).toExtMetric.val)
          ((D s).toExtMetric.pt ∘ γ) 0 1
        ≤ ENNReal.ofReal W₀ * LQGMetric.MetricGeometry.curveLength
            ((D s).toExtMetric.pt ∘ γ) 0 1 :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength hwγ
      _ = ENNReal.ofReal W₀ * ENNReal.ofReal (v - u) := by
          rw [show LQGMetric.MetricGeometry.curveLength ((D s).toExtMetric.pt ∘ γ) 0 1 =
            (D s).toExtMetric.len γ 0 1 from rfl, hlenD]
      _ = ENNReal.ofReal (W₀ * (v - u)) := (ENNReal.ofReal_mul hW₀).symm
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hA
  have hc0 : code 0 = P u := by rw [hcode]; simp
  have hc1 : code 1 = P v := by rw [hcode]; simp
  exact s18_admissible_code D E w B W A s code hDfin hEfin hbudget (hc0 ▸ hend0) (hc1 ▸ hend1)

end PositiveQMetric

#print axioms PositiveQMetric.s18_sum_weightedLen_le
#print axioms PositiveQMetric.s18_localBudget_le_weightedLen
#print axioms PositiveQMetric.s18_localRectifiableIn_of_len
#print axioms PositiveQMetric.s18_admissible_code
#print axioms PositiveQMetric.s18_len_le_of_comparison
#print axioms PositiveQMetric.s18_admissible_visitCode
