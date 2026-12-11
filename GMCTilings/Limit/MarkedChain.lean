import GMCTilings.Limit.JumpChain

/-!
# Freezing a marked chain at its exit from a set (bridge 4, T6 Remark 7.7.b(4))

A chain with jump probabilities and holding times is compared with another that has the same data on a set `W` of vertices. `freeze W` keeps the sequence up to
the first index outside `W`, and then stays there with unit holding times. Its law depends only on the prefix probabilities up to the first exit (`map_freeze_eq`).
By `stoppedPath_freeze`, the path stopped at its exit from `U` does not see the freezing, as soon as the vertices outside `W` lie outside `U`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Limit

open BouRabeeGwynne ParameterizedWalk ReflectedWalk ReflectedWalk.Theorem16

section Freeze

variable {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]

open Classical in
/-- The sequence frozen at its first exit from `W`. -/
noncomputable def frozen (W : Set C) (x : ℕ → C) : ℕ → C
  | 0 => x 0
  | j + 1 => if frozen W x j ∈ W then x (j + 1) else frozen W x j

open Classical in
/-- The holding times of the frozen sequence: unit after the first exit. -/
noncomputable def frozenTimes (W : Set C) (x : ℕ → C) (τ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if frozen W x j ∈ W then τ j else 1

/-- The frozen chain. -/
noncomputable def freeze (W : Set C) (p : (ℕ → C) × (ℕ → ℝ)) : (ℕ → C) × (ℕ → ℝ) :=
  (frozen W p.1, frozenTimes W p.1 p.2)

lemma measurable_frozen_apply (W : Set C) (j : ℕ) : Measurable fun x : ℕ → C => frozen W x j := by
  classical
  have hW : ∀ A : Set C, MeasurableSet A := fun A => A.to_countable.measurableSet
  induction j with
  | zero => exact measurable_pi_apply 0
  | succ j ih =>
    have hm : MeasurableSet {x : ℕ → C | frozen W x j ∈ W} := ih (hW W)
    simp only [frozen]
    exact Measurable.ite hm (measurable_pi_apply _) ih

lemma measurable_freeze (W : Set C) : Measurable (freeze W) := by
  classical
  have hW : ∀ A : Set C, MeasurableSet A := fun A => A.to_countable.measurableSet
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => (measurable_frozen_apply W j).comp measurable_fst) ?_
  refine measurable_pi_iff.2 fun j => ?_
  have hm : MeasurableSet {p : (ℕ → C) × (ℕ → ℝ) | frozen W p.1 j ∈ W} :=
    ((measurable_frozen_apply W j).comp measurable_fst) (hW W)
  simp only [frozenTimes]
  exact Measurable.ite hm ((measurable_pi_apply j).comp measurable_snd) measurable_const

lemma frozen_eq_of_forall_mem {W : Set C} {x : ℕ → C} {j : ℕ} (h : ∀ i < j, x i ∈ W) : frozen W x j = x j := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    simp only [frozen, h', h j (Nat.lt_succ_self j), ite_true]

/-- The preimage under `freeze` of a prefix rectangle is a prefix rectangle up to the first exit of the pattern, or empty. -/
theorem freeze_preimage (W : Set C) (g : ℕ → C) (B : ℕ → Set ℝ) (m : ℕ) :
    ∃ (n : ℕ) (c : Prop), n ≤ m ∧ (∀ i < n, g i ∈ W) ∧ (n < m → g n ∉ W ∧ (c → g m = g n)) ∧
      ∀ p, p ∈ freeze W ⁻¹' pairRect m g B ↔ c ∧ p ∈ pairRect n g B := by
  classical
  induction m with
  | zero =>
    refine ⟨0, True, le_rfl, by simp, by simp, fun p => ?_⟩
    simp [pairRect, freeze, frozen]
  | succ m ih =>
    obtain ⟨n, c, hnm, hnW, hexit, hset⟩ := ih
    have hrect : ∀ q : (ℕ → C) × (ℕ → ℝ), q ∈ pairRect (m + 1) g B ↔
        q ∈ pairRect m g B ∧ q.1 (m + 1) = g (m + 1) ∧ q.2 m ∈ B m := by
      intro q
      simp only [pairRect, mem_prod, mem_ofPred_eq, Finset.coe_range, Set.mem_pi, mem_Iio]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun j hj => h1 j (Nat.le_succ_of_le hj), fun j hj => h2 j (Nat.lt_succ_of_lt hj)⟩, h1 _ le_rfl, h2 _ (Nat.lt_succ_self m)⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rcases Nat.le_succ_iff.1 hj with hj | rfl
          · exact h1 j hj
          · exact h3
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact h2 j hj
          · exact h4
    have hm : ∀ p, p ∈ freeze W ⁻¹' pairRect m g B → frozen W p.1 m = g m := by
      intro p hp
      exact hp.1 m le_rfl
    by_cases hA : n = m ∧ g m ∈ W
    · obtain ⟨rfl, hgm⟩ := hA
      refine ⟨n + 1, c, le_rfl, fun i hi => ?_, fun h => absurd h (lt_irrefl _), fun p => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hnW i hi
        · exact hgm
      · rw [Set.mem_preimage, hrect (freeze W p), hrect p, ← Set.mem_preimage, hset p]
        constructor
        · rintro ⟨⟨hc, hp⟩, h1, h2⟩
          have hf : frozen W p.1 n = g n := hm p ((hset p).2 ⟨hc, hp⟩)
          simp only [freeze, frozen, frozenTimes, hf, hgm, ite_true] at h1 h2
          exact ⟨hc, hp, h1, h2⟩
        · rintro ⟨hc, hp, h1, h2⟩
          have hf : frozen W p.1 n = g n := hm p ((hset p).2 ⟨hc, hp⟩)
          refine ⟨⟨hc, hp⟩, ?_, ?_⟩
          · simp only [freeze, frozen, hf, hgm, ite_true]; exact h1
          · simp only [freeze, frozenTimes, hf, hgm, ite_true]; exact h2
    · refine ⟨n, c ∧ g (m + 1) = g m ∧ (1 : ℝ) ∈ B m, Nat.le_succ_of_le hnm, hnW, fun _ => ?_, fun p => ?_⟩
      · have hgn : g n ∉ W := by
          rcases hnm.eq_or_lt with rfl | hlt
          · exact fun h => hA ⟨rfl, h⟩
          · exact (hexit hlt).1
        refine ⟨hgn, fun hc => ?_⟩
        rcases hnm.eq_or_lt with rfl | hlt
        · exact hc.2.1
        · rw [hc.2.1, (hexit hlt).2 hc.1]
      · have hgm : c → g m ∉ W := by
          intro hc
          rcases hnm.eq_or_lt with rfl | hlt
          · exact fun h => hA ⟨rfl, h⟩
          · rw [(hexit hlt).2 hc]
            exact (hexit hlt).1
        rw [Set.mem_preimage, hrect (freeze W p), ← Set.mem_preimage, hset p]
        constructor
        · rintro ⟨⟨hc, hp⟩, h1, h2⟩
          have hf : frozen W p.1 m = g m := hm p ((hset p).2 ⟨hc, hp⟩)
          simp only [freeze, frozen, frozenTimes, hf, hgm hc, ite_false] at h1 h2
          exact ⟨⟨hc, h1.symm, h2⟩, hp⟩
        · rintro ⟨⟨hc, h1, h2⟩, hp⟩
          have hf : frozen W p.1 m = g m := hm p ((hset p).2 ⟨hc, hp⟩)
          refine ⟨⟨hc, hp⟩, ?_, ?_⟩
          · simp only [freeze, frozen, hf, hgm hc, ite_false]; exact h1.symm
          · simp only [freeze, frozenTimes, hf, hgm hc, ite_false]; exact h2

/-- Two laws with the same prefix probabilities up to the first exit from `W` have the same frozen law. -/
theorem map_freeze_eq [Nonempty C] {L₁ L₂ : Measure ((ℕ → C) × (ℕ → ℝ))} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    {W : Set C} (h : ∀ (n : ℕ) (g : ℕ → C) (B : ℕ → Set ℝ), (∀ j, MeasurableSet (B j)) → (∀ i < n, g i ∈ W) →
      L₁ (pairRect n g B) = L₂ (pairRect n g B)) :
    L₁.map (freeze W) = L₂.map (freeze W) := by
  classical
  have hF := measurable_freeze (C := C) W
  have : IsProbabilityMeasure (L₁.map (freeze W)) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  refine MeasureTheory.ext_of_generate_finite (pairRects C)
    (generateFrom_pairRects (Classical.arbitrary C)).symm isPiSystem_pairRects ?_ ?_
  · rintro _ ⟨m, g, B, hB, rfl⟩
    have hR := measurableSet_pairRect m g hB
    rw [Measure.map_apply hF hR, Measure.map_apply hF hR]
    obtain ⟨n, c, -, hnW, -, hset⟩ := freeze_preimage W g B m
    by_cases hc : c
    · have : freeze W ⁻¹' pairRect m g B = pairRect n g B := by
        ext p; rw [hset p]; simp [hc]
      rw [this]
      exact h n g B hB hnW
    · have : freeze W ⁻¹' pairRect m g B = ∅ := by
        ext p; rw [hset p]; simp [hc]
      rw [this]; simp
  · simp [Measure.map_apply hF MeasurableSet.univ]

end Freeze

section Stop

variable {d : ℕ}

lemma pathExitTime_le_of_notMem {U : Set (Euc d)} {y : C(ℝ≥0, Euc d)} {a : ℝ≥0} (ha : y a ∉ U) : pathExitTime U y ≤ a :=
  iInf_le_of_le ⟨a, by simpa using ha⟩ le_rfl

/-- The path stopped at its exit from `U` only depends on the path up to any time at which it is outside `U`. -/
lemma stoppedPath_congr {U : Set (Euc d)} {y y' : C(ℝ≥0, Euc d)} {a : ℝ≥0} (h : ∀ t ≤ a, y t = y' t) (ha : y a ∉ U) :
    stoppedPath U y = stoppedPath U y' := by
  have ha' : y' a ∉ U := by rwa [← h a le_rfl]
  have hτ : pathExitTime U y = pathExitTime U y' := by
    refine le_antisymm (le_iInf fun t => ?_) (le_iInf fun t => ?_)
    · have ht : y' t.1 ∉ U := by simpa using t.2
      by_cases hta : t.1 ≤ a
      · exact pathExitTime_le_of_notMem (by rwa [h _ hta])
      · exact (pathExitTime_le_of_notMem ha).trans (by exact_mod_cast (not_le.1 hta).le)
    · have ht : y t.1 ∉ U := by simpa using t.2
      by_cases hta : t.1 ≤ a
      · exact pathExitTime_le_of_notMem (by rwa [← h _ hta])
      · exact (pathExitTime_le_of_notMem ha').trans (by exact_mod_cast (not_le.1 hta).le)
  have hle : pathExitTime U y ≤ a := pathExitTime_le_of_notMem ha
  have htop : pathExitTime U y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hle' : (pathExitTime U y).toNNReal ≤ a := by
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
  unfold stoppedPath
  rw [← hτ]
  refine congrArg PathSpace.mk (ContinuousMap.ext fun t => ?_)
  rw [stopAt_apply, stopAt_apply]
  simp only [htop, ↓reduceIte]
  exact h _ ((min_le_right _ _).trans hle')

variable {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]

/-- The natural-clock path of a chain with holding times, stopped at its exit from `U`. -/
noncomputable def stoppedNat (U : Set (Euc d)) (pos : C → Euc d) (p : (ℕ → C) × (ℕ → ℝ)) : PathSpace d :=
  stoppedPath U (natPath (jumpTimes p.2) (fun j => pos (p.1 j))).path

lemma natPath_at_times {A : ℕ → ℝ≥0} (hA : GoodTimes A) (x : ℕ → Euc d) (n : ℕ) : (natPath A x).path (A n) = x n := by
  rw [natPath_apply_of_mem hA x le_rfl (hA.strictMono (Nat.lt_succ_self n))]
  simp

/-- Freezing at the first exit from `W` does not change the path stopped at its exit from `U`, if the vertices off `W` are off `U`. -/
theorem stoppedNat_freeze {U : Set (Euc d)} {pos : C → Euc d} {W : Set C} (hW : ∀ c, c ∉ W → pos c ∉ U)
    {p : (ℕ → C) × (ℕ → ℝ)} (hA : GoodTimes (jumpTimes p.2)) :
    stoppedNat U pos (freeze W p) = stoppedNat U pos p := by
  classical
  obtain ⟨x, τ⟩ := p
  by_cases halive : ∀ j, x j ∈ W
  · have h1 : frozen W x = x := funext fun j => frozen_eq_of_forall_mem fun i _ => halive i
    have h2 : frozenTimes W x τ = τ := funext fun j => by simp [frozenTimes, h1, halive j]
    simp [freeze, h1, h2]
  · have hex : ∃ j, x j ∉ W := by simpa using halive
    set J := Nat.find hex with hJ
    have hJW : x J ∉ W := Nat.find_spec hex
    have hltJ : ∀ i < J, x i ∈ W := fun i hi => not_not.1 (Nat.find_min hex hi)
    have hfr : ∀ j ≤ J, frozen W x j = x j := fun j hj =>
      frozen_eq_of_forall_mem fun i hi => hltJ i (lt_of_lt_of_le hi hj)
    have hfrge : ∀ k, frozen W x (J + k) = x J := by
      intro k
      induction k with
      | zero => exact hfr J le_rfl
      | succ k ih =>
        rw [← add_assoc]
        simp only [frozen, ih, hJW, ite_false]
    have htlt : ∀ j < J, frozenTimes W x τ j = τ j := fun j hj => by
      simp [frozenTimes, hfr j hj.le, hltJ j hj]
    have htge : ∀ k, frozenTimes W x τ (J + k) = 1 := fun k => by
      simp [frozenTimes, hfrge k, hJW]
    set τ' := frozenTimes W x τ with hτ'
    have hA'le : ∀ j ≤ J, jumpTimes τ' j = jumpTimes τ j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [jumpTimes_succ, jumpTimes_succ, ih (Nat.le_of_succ_le hj), htlt j hj]
    have hA'ge : ∀ k : ℕ, jumpTimes τ' (J + k) = jumpTimes τ J + k := by
      intro k
      induction k with
      | zero => simpa using hA'le J le_rfl
      | succ k ih =>
        rw [← add_assoc, jumpTimes_succ, ih, htge k]
        simp [add_assoc]
    have hinc : ∀ j, jumpTimes τ' j < jumpTimes τ' (j + 1) := by
      intro j
      rw [jumpTimes_succ]
      refine lt_add_of_pos_right _ ?_
      by_cases hj : j < J
      · rw [htlt j hj]
        have := hA.strictMono (Nat.lt_succ_self j)
        rw [jumpTimes_succ] at this
        exact pos_of_lt_add_right this
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
        rw [htge k]
        simp
    have hA' : GoodTimes (jumpTimes τ') := by
      refine ⟨by simp, strictMono_nat_of_lt_succ hinc, ?_⟩
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (J + ⌈b⌉₊)] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hmono := (strictMono_nat_of_lt_succ hinc).monotone (Nat.le_add_right (J + ⌈b⌉₊) k)
      refine le_trans ?_ hmono
      rw [hA'ge]
      exact le_add_of_le_right (Nat.le_ceil b)
    set a := jumpTimes τ J with ha
    set X : ℕ → Euc d := fun j => pos (x j) with hX
    set X' : ℕ → Euc d := fun j => pos (frozen W x j) with hX'
    have hXeq : ∀ j ≤ J, X' j = X j := fun j hj => by simp only [hX, hX', hfr j hj]
    have hagree : ∀ t ≤ a, (natPath (jumpTimes τ') X').path t = (natPath (jumpTimes τ) X).path t := by
      intro t ht
      rcases ht.eq_or_lt with rfl | hlt
      · rw [show a = jumpTimes τ' J from (hA'le J le_rfl).symm]
        rw [natPath_at_times hA', hA'le J le_rfl, natPath_at_times hA]
        exact hXeq J le_rfl
      · obtain ⟨n, hn1, hn2⟩ := hA.exists_piece t
        have hnJ : n < J := by
          by_contra hcon
          exact absurd (lt_of_lt_of_le hlt (hA.monotone (not_lt.1 hcon))) (not_lt.2 hn1)
        rw [natPath_apply_of_mem hA X hn1 hn2]
        have e1 := hA'le n hnJ.le
        have e2 := hA'le (n + 1) hnJ
        rw [natPath_apply_of_mem hA' X' (by rwa [e1]) (by rwa [e2]), e1, e2, hXeq n hnJ.le, hXeq (n + 1) hnJ]
    have hout : (natPath (jumpTimes τ') X').path a ∉ U := by
      rw [hagree a le_rfl, natPath_at_times hA]
      exact hW _ hJW
    exact stoppedPath_congr hagree hout

end Stop

end GMCTilings.Limit
