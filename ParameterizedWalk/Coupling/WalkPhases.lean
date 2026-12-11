import ParameterizedWalk.Coupling.WalkStep
import ParameterizedWalk.Coupling.StepCount
import ParameterizedWalk.Joint.WindowSequence
import ParameterizedWalk.Path.WalkVersion

/-!
# The walk along its chain (Paper Theorem 7.1: the event `G₂` and the oscillation of the walk)

Blueprint W4, proof of Theorem 7.1. `walkPhase k γ` is the trajectory after `k` steps of the walk chain. The properties used by the coupling are not cylinder events, so the Markov property applies only
to the measurable event `stepBad`, which detects by dyadic times that the walk moved far before the sampling time. On a right regular trajectory, the complement of `stepBad` gives the real-time statement.

* `measure_stepBad_le`: `P_v[stepBad] ≤ P_v[Win > w]`, for `v ∈ V[B]` (properties (W4), (W5) and Lemma 6.B);
* `law_exists_phase_bad_le`: the union bound along the chain (`G₂`);
* `walkChain_facts`: on the complement, the walk chain at each step: `γ(T_k)` is the vertex `x_k`, and the walk stays near `ω_k` on `[T_k, T_{k+1}]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

universe u

variable {V : Type u} {d : ℕ}

/-! ### The phases of the chain -/

section Phases

variable {X : Type*} [Zero X] (pos : V → X) (A₀ : Set V) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0)

/-- The trajectory after `k` steps of the walk chain. -/
noncomputable def walkPhase (k : ℕ) (γ : Trajectory V) : Trajectory V :=
  match k with
  | 0 => γ
  | k + 1 => (walkGridShift active S δ)^[k] (walkShift A₀ δ γ)

lemma walkPhase_succ_succ (k : ℕ) (γ : Trajectory V) :
    walkPhase A₀ active S δ (k + 2) γ = walkGridShift active S δ (walkPhase A₀ active S δ (k + 1) γ) := by
  simp only [walkPhase, Function.iterate_succ_apply']

lemma stepValues_eq_iterate {E W : Type*} (val : W → E) (shift : W → W) (k : ℕ) (f : W) :
    stepValues val shift k f = val (shift^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [stepValues, ih, Function.iterate_succ_apply]

/-- The states of the chain tuple, read at the phases. -/
lemma walkChainTuple_zero (m : ℕ) (γ : Trajectory V) :
    walkChainTuple pos A₀ active S δ m γ 0 = walkVal pos A₀ δ γ := rfl

lemma walkChainTuple_succ (m : ℕ) (γ : Trajectory V) (i : Fin (m + 1)) :
    walkChainTuple pos A₀ active S δ m γ i.succ =
      walkGridVal pos active S δ (walkPhase A₀ active S δ (i + 1) γ) := by
  change stepValues (walkGridVal pos active S δ) (walkGridShift active S δ) i (walkShift A₀ δ γ) = _
  rw [stepValues_eq_iterate]
  rfl

lemma walkShift_apply (γ : Trajectory V) (s : ℝ≥0) : walkShift A₀ δ γ s = γ (s + (walkVal pos A₀ δ γ).2) := rfl

lemma walkGridShift_apply (γ : Trajectory V) (s : ℝ≥0) :
    walkGridShift active S δ γ s = γ (s + (walkGridVal pos active S δ γ).2) := by
  rw [walkGridShift, walkGridVal]
  rcases hγ : γ 0 with _ | v
  · simp
  · by_cases hv : active v
    · simp [hv, walkShift, walkVal]
    · simp [hv]

lemma walkVal_fst (γ : Trajectory V) : (walkVal pos A₀ δ γ).1 = (walkShift A₀ δ γ 0).elim 0 pos := by
  simp [walkVal, walkShift]

lemma walkGridVal_fst (γ : Trajectory V) :
    (walkGridVal pos active S δ γ).1 = (walkGridShift active S δ γ 0).elim 0 pos := by
  rw [walkGridShift, walkGridVal]
  rcases hγ : γ 0 with _ | v
  · simp [hγ]
  · by_cases hv : active v
    · simpa [hv] using walkVal_fst pos (S v) δ γ
    · simp [hv, hγ]

end Phases

/-! ### The measurable event -/

section Bad

variable [Countable V] {E : Type*} [SeminormedAddCommGroup E] (pos : V → E)

/-- The event, detected along dyadic times: the walk is at `∞` at the sampling time of `A`, or at a vertex at distance `> C` from `c` at the sampling time or at a dyadic time before it. -/
def stepBad (A : Set V) (δ : ℝ≥0) (c : E) (C : ℝ) : Set (Trajectory V) :=
  {θ | θ (detTime A δ θ) = none} ∪ {θ | ∃ y, θ (detTime A δ θ) = some y ∧ C < ‖pos y - c‖} ∪
    ⋃ k, ⋃ j, {θ | dyadicTime k j ≤ detTime A δ θ ∧ ∃ y, θ (dyadicTime k j) = some y ∧ C < ‖pos y - c‖}

omit [Countable V] in
lemma measurable_eval_detTime (A : Set V) (δ : ℝ≥0) : Measurable fun θ : Trajectory V => θ (detTime A δ θ) :=
  measurable_at_detCount (F := fun n γ => γ ((n : ℝ≥0) * δ)) A δ fun _ => measurable_pi_apply _

omit [Countable V] in
lemma measurableSet_stepBad (A : Set V) (δ : ℝ≥0) (c : E) (C : ℝ) : MeasurableSet (stepBad pos A δ c C) := by
  have h₁ : MeasurableSet {θ : Trajectory V | θ (detTime A δ θ) = none} :=
    (measurable_eval_detTime A δ) (measurableSet_singleton none)
  have h₂ : MeasurableSet {θ : Trajectory V | ∃ y, θ (detTime A δ θ) = some y ∧ C < ‖pos y - c‖} := by
    have : {θ : Trajectory V | ∃ y, θ (detTime A δ θ) = some y ∧ C < ‖pos y - c‖} =
        (fun θ : Trajectory V => θ (detTime A δ θ)) ⁻¹' (some '' {y | C < ‖pos y - c‖}) := by
      ext θ
      simp only [mem_ofPred_eq, mem_preimage, mem_image]
      constructor
      · rintro ⟨y, hy, hc⟩
        exact ⟨y, hc, hy.symm⟩
      · rintro ⟨y, hc, hy⟩
        exact ⟨y, hy.symm, hc⟩
    rw [this]
    exact (measurable_eval_detTime A δ) MeasurableSpace.measurableSet_top
  refine (h₁.union h₂).union (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => ?_)
  have h₃ : MeasurableSet {θ : Trajectory V | dyadicTime k j ≤ detTime A δ θ} :=
    measurableSet_le measurable_const (measurable_detTime A δ)
  have h₄ : MeasurableSet {θ : Trajectory V | ∃ y, θ (dyadicTime k j) = some y ∧ C < ‖pos y - c‖} := by
    have : {θ : Trajectory V | ∃ y, θ (dyadicTime k j) = some y ∧ C < ‖pos y - c‖} =
        (fun θ : Trajectory V => θ (dyadicTime k j)) ⁻¹' (some '' {y | C < ‖pos y - c‖}) := by
      ext θ
      simp only [mem_ofPred_eq, mem_preimage, mem_image]
      constructor
      · rintro ⟨y, hy, hc⟩
        exact ⟨y, hc, hy.symm⟩
      · rintro ⟨y, hc, hy⟩
        exact ⟨y, hy.symm, hc⟩
    rw [this]
    exact (measurable_pi_apply _) MeasurableSpace.measurableSet_top
  exact h₃.inter h₄

variable {pos}

omit [Countable V] in
/-- Off `stepBad`, for a trajectory which is right constant at the vertex times: the sampling time is a vertex time, and the walk is within `C` of `c` before it. -/
theorem forall_le_of_notMem_stepBad {A : Set V} {δ : ℝ≥0} {c : E} {C : ℝ} {θ : Trajectory V} (hθ : θ ∉ stepBad pos A δ c C)
    (hrc : ∀ t, (∃ v, θ t = some v) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), θ s = θ t) :
    (∃ v, θ (detTime A δ θ) = some v) ∧ ∀ s ≤ detTime A δ θ, ∀ y, θ s = some y → ‖pos y - c‖ ≤ C := by
  simp only [stepBad, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hθ
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hθ
  refine ⟨Option.ne_none_iff_exists'.1 h₁, fun s hs y hy => ?_⟩
  rcases hs.eq_or_lt with rfl | hlt
  · exact h₂ y hy
  · obtain ⟨ε, hε, hc⟩ := hrc s ⟨y, hy⟩
    obtain ⟨k, j, hk₁, hk₂⟩ := exists_dyadicTime_mem_Ioo (lt_min hlt (lt_add_of_pos_right s hε))
    have hval : θ (dyadicTime k j) = some y := by
      rw [hc _ ⟨hk₁.le, hk₂.trans_le (min_le_right _ _)⟩, hy]
    exact h₃ k j (hk₂.trans_le (min_le_left _ _)).le y hval

end Bad

/-! ### The Markov property along the chain -/

section Union

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}
  {X : Type*} [Zero X] [MeasurableSpace X] [MeasurableSingletonClass X] {pos : V → X} (hpos : Function.Injective pos) (base : V)

instance instIsProbabilityMeasureLaw (v : V) : IsProbabilityMeasure (𝓧.law v) := by
  rw [ProcessFamily.law]
  exact (Measure.isProbabilityMeasure_map_iff 𝓧.measurable_trajectory.aemeasurable).mpr inferInstance

include hpos base in
/-- A bound for all starts is preserved by the chain: if `P_v[𝒲] ≤ η` for all `v`, the phases of the chain lie in `𝒲` with probability at most `η`. -/
theorem law_iterate_mem_le (h : IsReflectedWalk G w hmin 𝓧) {active : V → Prop} {S : V → Set V}
    (hS : ∀ v, active v → (S v).Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) {𝒲 : Set (Trajectory V)} (h𝒲 : MeasurableSet 𝒲) {η : ℝ≥0∞}
    (hη : ∀ v, 𝓧.law v 𝒲 ≤ η) (i : ℕ) (v : V) : 𝓧.law v {γ | (walkGridShift active S δ)^[i] γ ∈ 𝒲} ≤ η := by
  induction i generalizing v with
  | zero => simpa using hη v
  | succ i ih =>
    have hm : MeasurableSet {γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲} :=
      ((measurable_walkGridShift active S δ).iterate i) h𝒲
    have hM := firstStepMarkov_walkGrid (pos := pos) h (walkKernel_apply hpos base) hS hδ v
      (fun p => ({γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲}).indicator 1 p.2)
      ((measurable_one.indicator hm).comp measurable_snd)
    have hL : ∫⁻ f, ({γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲}).indicator (1 : Trajectory V → ℝ≥0∞)
        (walkGridShift active S δ f) ∂𝓧.law v = 𝓧.law v {γ | (walkGridShift active S δ)^[i + 1] γ ∈ 𝒲} := by
      have hset : {γ : Trajectory V | (walkGridShift active S δ)^[i + 1] γ ∈ 𝒲} =
          (walkGridShift active S δ) ⁻¹' {γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲} := by
        ext γ
        simp [Function.iterate_succ_apply]
      rw [hset, ← lintegral_indicator_one ((measurable_walkGridShift active S δ) hm)]
      rfl
    rw [← hL, hM]
    calc _ ≤ ∫⁻ _, η ∂𝓧.law v := by
          refine lintegral_mono fun f => ?_
          rw [lintegral_indicator_one hm]
          exact ih _
      _ = η := by simp

include hpos base in
/-- The same after a first step of the chain, sampling `A₀`. -/
theorem law_iterate_shift_mem_le (h : IsReflectedWalk G w hmin 𝓧) {active : V → Prop} {S : V → Set V}
    (hS : ∀ v, active v → (S v).Nonempty) {A₀ : Set V} (hA₀ : A₀.Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) {𝒲 : Set (Trajectory V)}
    (h𝒲 : MeasurableSet 𝒲) {η : ℝ≥0∞} (hη : ∀ v, 𝓧.law v 𝒲 ≤ η) (i : ℕ) (v : V) :
    𝓧.law v {γ | (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ 𝒲} ≤ η := by
  have hm : MeasurableSet {γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲} :=
    ((measurable_walkGridShift active S δ).iterate i) h𝒲
  have hM := firstStepMarkov_walk (pos := pos) h (walkKernel_apply hpos base) hA₀ hδ v
    (fun p => ({γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲}).indicator 1 p.2)
    ((measurable_one.indicator hm).comp measurable_snd)
  have hL : ∫⁻ f, ({γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲}).indicator (1 : Trajectory V → ℝ≥0∞)
      (walkShift A₀ δ f) ∂𝓧.law v = 𝓧.law v {γ | (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ 𝒲} := by
    have hset : {γ : Trajectory V | (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ 𝒲} =
        (walkShift A₀ δ) ⁻¹' {γ : Trajectory V | (walkGridShift active S δ)^[i] γ ∈ 𝒲} := rfl
    rw [hset, ← lintegral_indicator_one ((measurable_walkShift A₀ δ) hm)]
    rfl
  rw [← hL, hM]
  calc _ ≤ ∫⁻ _, η ∂𝓧.law v := by
        refine lintegral_mono fun f => ?_
        rw [lintegral_indicator_one hm]
        exact law_iterate_mem_le hpos base h hS hδ h𝒲 hη i _
    _ = η := by simp

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E] {pos' : V → E}

/-- The bad event of a phase: the walk starts at an active vertex `u`, and `stepBad` occurs for the set `S u` and the center `c u`. -/
def phaseBad (pos' : V → E) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) (c : V → E) (C : ℝ) : Set (Trajectory V) :=
  ⋃ u, {θ | θ 0 = some u ∧ active u ∧ θ ∈ stepBad pos' (S u) δ (c u) C}

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma measurableSet_phaseBad (pos' : V → E) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) (c : V → E) (C : ℝ) :
    MeasurableSet (phaseBad pos' active S δ c C) := by
  refine MeasurableSet.iUnion fun u => ?_
  have h₁ : MeasurableSet ((fun θ : Trajectory V => θ 0) ⁻¹' {some u}) :=
    measurable_pi_apply (0 : ℝ≥0) MeasurableSpace.measurableSet_top
  by_cases hu : active u
  · have hset : {θ : Trajectory V | θ 0 = some u ∧ active u ∧ θ ∈ stepBad pos' (S u) δ (c u) C} =
        ((fun θ : Trajectory V => θ 0) ⁻¹' {some u}) ∩ stepBad pos' (S u) δ (c u) C := by
      ext θ
      simp [hu]
    rw [hset]
    exact h₁.inter (measurableSet_stepBad pos' (S u) δ (c u) C)
  · have hset : {θ : Trajectory V | θ 0 = some u ∧ active u ∧ θ ∈ stepBad pos' (S u) δ (c u) C} = ∅ := by
      ext θ
      simp [hu]
    rw [hset]
    exact MeasurableSet.empty

/-- **The union bound of `G₂`**: if `stepBad` has probability at most `η` from each active vertex (for its set and center), and from the start for the first set, then with probability at least
`1 - (m + 2) η` it does not occur at any of the first `m + 2` steps of the chain. -/
theorem law_exists_phase_bad_le (hpos' : Function.Injective pos') (h : IsReflectedWalk G w hmin 𝓧) {active : V → Prop} {S : V → Set V}
    (hS : ∀ v, active v → (S v).Nonempty) {A₀ : Set V} (hA₀ : A₀.Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) {c : V → E} {c₀ : E} {C : ℝ}
    {η : ℝ≥0∞} (hη : ∀ v, active v → 𝓧.law v (stepBad pos' (S v) δ (c v) C) ≤ η) {v₀ : V}
    (hη₀ : 𝓧.law v₀ (stepBad pos' A₀ δ c₀ C) ≤ η) (m : ℕ) :
    𝓧.law v₀ {γ | γ ∈ stepBad pos' A₀ δ c₀ C ∨
      ∃ i ≤ m, (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ phaseBad pos' active S δ c C} ≤ ((m + 2 : ℕ) : ℝ≥0∞) * η := by
  have hphase : ∀ v, 𝓧.law v (phaseBad pos' active S δ c C) ≤ η := by
    intro v
    by_cases hv : active v
    · refine le_trans (measure_mono_ae ?_) (hη v hv)
      filter_upwards [ae_law_zero h v] with θ hθ hmem
      obtain ⟨u, hu, -, hbad⟩ := mem_iUnion.1 hmem
      have huv : u = v := Option.some.inj (hu.symm.trans hθ)
      subst huv
      exact hbad
    · have : 𝓧.law v (phaseBad pos' active S δ c C) = 0 := by
        refine measure_mono_null_ae ?_ (measure_empty (μ := 𝓧.law v))
        filter_upwards [ae_law_zero h v] with θ hθ hmem
        obtain ⟨u, hu, hact, -⟩ := mem_iUnion.1 hmem
        have huv : u = v := Option.some.inj (hu.symm.trans hθ)
        subst huv
        exact hv hact
      rw [this]
      exact zero_le
  have hstep : ∀ i : ℕ, 𝓧.law v₀ {γ | (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ phaseBad pos' active S δ c C} ≤ η :=
    fun i => law_iterate_shift_mem_le hpos' v₀ h hS hA₀ hδ (measurableSet_phaseBad pos' active S δ c C) hphase i v₀
  have hset : {γ | γ ∈ stepBad pos' A₀ δ c₀ C ∨
      ∃ i ≤ m, (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ phaseBad pos' active S δ c C} ⊆
      stepBad pos' A₀ δ c₀ C ∪ ⋃ i ∈ Finset.range (m + 1),
        {γ | (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ phaseBad pos' active S δ c C} := by
    rintro γ (hγ | ⟨i, hi, hγ⟩)
    · exact Or.inl hγ
    · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hγ⟩)
  calc _ ≤ _ := measure_mono hset
    _ ≤ 𝓧.law v₀ (stepBad pos' A₀ δ c₀ C) + 𝓧.law v₀ (⋃ i ∈ Finset.range (m + 1),
        {γ | (walkGridShift active S δ)^[i] (walkShift A₀ δ γ) ∈ phaseBad pos' active S δ c C}) := measure_union_le _ _
    _ ≤ η + ∑ i ∈ Finset.range (m + 1), η := by
        gcongr
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => hstep i)
    _ = ((m + 2 : ℕ) : ℝ≥0∞) * η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end Union

/-! ### The chain along a trajectory -/

section Pathwise

lemma chainTime_zero {m : ℕ} (y : Fin (m + 2) → ChainState d) : chainTime y 0 = 0 := by
  simp [chainTime]

lemma chainTime_succ {m : ℕ} (y : Fin (m + 2) → ChainState d) {k : ℕ} (hk : k < m + 2) :
    chainTime y (k + 1) = chainTime y k + (y ⟨k, hk⟩).2 := by
  classical
  have hsplit : ∀ j : Fin (m + 2), (if (j : ℕ) < k + 1 then (y j).2 else 0) =
      (if (j : ℕ) < k then (y j).2 else 0) + (if j = ⟨k, hk⟩ then (y j).2 else 0) := by
    intro j
    by_cases hj : (j : ℕ) < k
    · have h₁ : (j : ℕ) < k + 1 := by omega
      have h₂ : j ≠ ⟨k, hk⟩ := fun h => by
        rw [h] at hj
        exact lt_irrefl _ hj
      simp [hj, h₁, h₂]
    · by_cases hjk : (j : ℕ) = k
      · have h₂ : j = ⟨k, hk⟩ := Fin.ext hjk
        subst h₂
        simp
      · have h₁ : ¬ (j : ℕ) < k + 1 := by omega
        have h₂ : j ≠ ⟨k, hk⟩ := fun h => hjk (by rw [h])
        simp [hj, h₁, h₂]
  simp only [chainTime, hsplit, Finset.sum_add_distrib]
  simp

lemma chainTime_mono {m : ℕ} (y : Fin (m + 2) → ChainState d) {k : ℕ} (hk : k < m + 2) : chainTime y k ≤ chainTime y (k + 1) := by
  rw [chainTime_succ y hk]
  exact le_self_add

variable (pos : V → Euc d) (A₀ : Set V) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0)

/-- `γ(s + T_k)` is the `k`-th phase at time `s`. -/
theorem walkPhase_apply (m : ℕ) (γ : Trajectory V) {k : ℕ} (hk : k ≤ m + 2) (s : ℝ≥0) :
    walkPhase A₀ active S δ k γ s = γ (s + chainTime (walkChainTuple pos A₀ active S δ m γ) k) := by
  set y := walkChainTuple pos A₀ active S δ m γ with hy
  induction k generalizing s with
  | zero =>
    rw [chainTime_zero, add_zero]
    rfl
  | succ k ih =>
    have hk' : k < m + 2 := by omega
    rw [chainTime_succ y hk']
    cases k with
    | zero =>
      rw [chainTime_zero, zero_add, zero_add]
      change walkShift A₀ δ γ s = γ (s + (walkVal pos A₀ δ γ).2)
      exact walkShift_apply pos A₀ δ γ s
    | succ k =>
      have hyk : y ⟨k + 1, hk'⟩ = walkGridVal pos active S δ (walkPhase A₀ active S δ (k + 1) γ) :=
        walkChainTuple_succ pos A₀ active S δ m γ ⟨k, by omega⟩
      rw [walkPhase_succ_succ, walkGridShift_apply pos active S δ, hyk, ih (by omega), add_right_comm, add_assoc, add_comm (chainTime y (k + 1))]

/-- **The walk along its chain.** Off the bad events, for a trajectory right constant at the vertex times, from `v₀`: each `γ(T_k)` is the vertex with position `x_k`, and the walk stays within `C` of `ω_k` on `[T_k, T_{k+1}]`, if `ω_k` is in the grid. -/
theorem walkChain_facts [Countable V] {h : ℝ} {𝔊 : Set (Euc d)} {γ₀ : Euc d} {bd : Euc d → Set V} {δ : ℝ≥0} {C : ℝ} {m : ℕ}
    {v₀ : V} {γ : Trajectory V}
    (hrc : ∀ t, (∃ v, γ t = some v) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), γ s = γ t)
    (h0 : γ 0 = some v₀) (hγ₀ : γ ∉ stepBad pos (bd γ₀) δ γ₀ C)
    (hbad : ∀ i ≤ m, (walkGridShift (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ)^[i] (walkShift (bd γ₀) δ γ) ∉
      phaseBad pos (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ (fun u => gridRound h (pos u)) C) :
    (∀ k ≤ m + 2, ∃ u, γ (chainTime (walkChainTuple pos (bd γ₀) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ) k) = some u ∧
      chainPos (pos v₀) (walkChainTuple pos (bd γ₀) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ) k = pos u) ∧
    ∀ k ≤ m + 1, chainOmega h γ₀ (walkChainTuple pos (bd γ₀) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ) k ∈ 𝔊 →
      ∀ t, chainTime (walkChainTuple pos (bd γ₀) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ) k ≤ t →
      t ≤ chainTime (walkChainTuple pos (bd γ₀) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ) (k + 1) →
      ∀ u, γ t = some u →
        ‖pos u - chainOmega h γ₀ (walkChainTuple pos (bd γ₀) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => bd (gridRound h (pos u))) δ m γ) k‖ ≤ C := by
  set active : V → Prop := fun u => gridRound h (pos u) ∈ 𝔊 with hactive
  set S : V → Set V := fun u => bd (gridRound h (pos u)) with hS
  set y := walkChainTuple pos (bd γ₀) active S δ m γ with hy
  set ψ : ℕ → Trajectory V := fun k => walkPhase (bd γ₀) active S δ k γ with hψ
  have hψval : ∀ k ≤ m + 2, ∀ s, ψ k s = γ (s + chainTime y k) := fun k hk s => walkPhase_apply pos (bd γ₀) active S δ m γ hk s
  have hrcψ : ∀ k ≤ m + 2, ∀ t, (∃ v, ψ k t = some v) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), ψ k s = ψ k t := by
    intro k hk t ⟨v, hv⟩
    rw [hψval k hk] at hv
    obtain ⟨ε, hε, hc⟩ := hrc _ ⟨v, hv⟩
    refine ⟨ε, hε, fun s hs => ?_⟩
    rw [hψval k hk, hψval k hk]
    refine hc _ ⟨?_, ?_⟩
    · gcongr
      exact hs.1
    · calc s + chainTime y k < t + ε + chainTime y k := by
            gcongr
            exact hs.2
        _ = t + chainTime y k + ε := add_right_comm _ _ _
  -- the state at the next step is read from the next phase
  have hfst₀ : (y ⟨0, by omega⟩).1 = (ψ 1 0).elim 0 pos := walkVal_fst pos (bd γ₀) δ γ
  have hsnd₀ : (y ⟨0, by omega⟩).2 = detTime (bd γ₀) δ γ := rfl
  have hval : ∀ k (hk : k ≤ m), y ⟨k + 1, by omega⟩ = walkGridVal pos active S δ (ψ (k + 1)) := fun k hk =>
    walkChainTuple_succ pos (bd γ₀) active S δ m γ ⟨k, by omega⟩
  have hbad' : ∀ k ≤ m, ψ (k + 1) ∉ phaseBad pos active S δ (fun u => gridRound h (pos u)) C := hbad
  obtain ⟨hγv, hγle⟩ := forall_le_of_notMem_stepBad hγ₀ hrc
  -- the facts at an active phase
  have hphase : ∀ k (hk : k ≤ m), ∀ u, ψ (k + 1) 0 = some u → active u →
      (∃ v, ψ (k + 1) (detTime (S u) δ (ψ (k + 1))) = some v) ∧
      (∀ s ≤ detTime (S u) δ (ψ (k + 1)), ∀ y', ψ (k + 1) s = some y' → ‖pos y' - gridRound h (pos u)‖ ≤ C) ∧
      (y ⟨k + 1, by omega⟩).2 = detTime (S u) δ (ψ (k + 1)) := by
    intro k hk u hu hact
    have hnot : ψ (k + 1) ∉ stepBad pos (S u) δ (gridRound h (pos u)) C := fun hmem =>
      hbad' k hk (mem_iUnion.2 ⟨u, hu, hact, hmem⟩)
    obtain ⟨h₁, h₂⟩ := forall_le_of_notMem_stepBad hnot (hrcψ _ (by omega))
    refine ⟨h₁, h₂, ?_⟩
    rw [hval k hk, walkGridVal, hu]
    simp [hact, walkVal]
  have hchainPos : ∀ k (hk : k < m + 2), chainPos (pos v₀) y (k + 1) = (y ⟨k, hk⟩).1 := by
    intro k hk
    simp [chainPos, hk]
  have hfst : ∀ k (hk : k ≤ m), (y ⟨k + 1, by omega⟩).1 = (ψ (k + 2) 0).elim 0 pos := by
    intro k hk
    rw [hval k hk]
    have := walkGridVal_fst pos active S δ (ψ (k + 1))
    rw [show ψ (k + 2) = walkGridShift active S δ (ψ (k + 1)) from walkPhase_succ_succ _ _ _ _ _ _]
    exact this
  have hA : ∀ k ≤ m + 2, ∃ u, ψ k 0 = some u ∧ chainPos (pos v₀) y k = pos u := by
    intro k hk
    induction k with
    | zero => exact ⟨v₀, h0, rfl⟩
    | succ k ih =>
      have hk' : k < m + 2 := by omega
      cases k with
      | zero =>
        obtain ⟨v, hv⟩ := hγv
        have h1 : ψ 1 0 = some v := by
          change walkShift (bd γ₀) δ γ 0 = some v
          simpa [walkShift] using hv
        refine ⟨v, h1, ?_⟩
        rw [hchainPos 0 hk', hfst₀, h1]
        rfl
      | succ k =>
        have hkm : k ≤ m := by omega
        obtain ⟨u, hu, -⟩ := ih (by omega)
        have hstep : ψ (k + 2) = walkGridShift active S δ (ψ (k + 1)) := walkPhase_succ_succ _ _ _ _ _ _
        have hnext : ∃ v, ψ (k + 2) 0 = some v := by
          by_cases hact : active u
          · obtain ⟨⟨v, hv⟩, -, -⟩ := hphase k hkm u hu hact
            refine ⟨v, ?_⟩
            rw [hstep, walkGridShift, hu]
            simpa [hact, walkShift] using hv
          · refine ⟨u, ?_⟩
            rw [hstep, walkGridShift, hu]
            simpa [hact] using hu
        obtain ⟨v, hv⟩ := hnext
        refine ⟨v, hv, ?_⟩
        rw [hchainPos (k + 1) hk', hfst k hkm, hv]
        rfl
  refine ⟨fun k hk => ?_, fun k hk hω t ht₁ ht₂ u hu => ?_⟩
  · obtain ⟨u, hu, hp⟩ := hA k hk
    refine ⟨u, ?_, hp⟩
    rw [← hu, hψval k hk, zero_add]
  · cases k with
    | zero =>
      have ht : t ≤ detTime (bd γ₀) δ γ := by
        rw [chainTime_succ y (by omega), chainTime_zero, zero_add] at ht₂
        exact ht₂
      exact hγle t ht u hu
    | succ k =>
      have hkm : k ≤ m := by omega
      obtain ⟨u₁, hu₁, hp₁⟩ := hA (k + 1) (by omega)
      have hω' : chainOmega h γ₀ y (k + 1) = gridRound h (pos u₁) := by
        rw [← hp₁, hchainPos k (by omega)]
        simp [chainOmega, show k < m + 2 by omega]
      rw [hω'] at hω ⊢
      obtain ⟨-, h₂, h₃⟩ := hphase k hkm u₁ hu₁ hω
      rw [chainTime_succ y (show k + 1 < m + 2 by omega), h₃] at ht₂
      refine h₂ (t - chainTime y (k + 1)) (tsub_le_iff_left.2 ht₂) u ?_
      rw [hψval (k + 1) (by omega), tsub_add_cancel_of_le ht₁, hu]

end Pathwise

/-! ### On the reference graph -/

section RefGraph

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {W : Set (Euc d)} {μ : Measure (Euc d)}
  {𝓧 : ProcessFamily (closedCellsMeeting T W)}

/-- A vertex of `V[B]`, for `B` a ball, lies within the radius of `B` plus the mesh of its center. -/
lemma norm_pos_sub_lt_of_mem_ballCells {ε : ℝ} (hε : ∀ v, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε)
    {c : Euc d} {ρ : ℝ} {y : closedCellsMeeting T W} (hy : y ∈ ballCells T W (Metric.ball c ρ)) :
    ‖T.pos y - c‖ < ρ + ε := by
  obtain ⟨p, hp₁, hp₂⟩ := hy
  have h₁ : dist (T.pos y) p ≤ ε := hε _ _ (interior_subset (T.pos_mem_interior _)) _ hp₁
  have h₂ : dist p c < ρ := hp₂
  rw [← dist_eq_norm]
  calc dist (T.pos y) c ≤ dist (T.pos y) p + dist p c := dist_triangle _ _ _
    _ < ρ + ε := by linarith

/-- **`stepBad` is controlled by the window oscillation** (properties (W4), (W5) and Lemma 6.B): for a start in `V[B]`, a.s. off `{Win > w}` the walk is within `ρ + ε + w` of the center of `B` until the sampling time. -/
theorem measure_stepBad_le [Nontrivial (closedCellsMeeting T W)] (h : IsParamWalk T hfin W μ 𝓧)
    (hconn : (refGraph T hfin W).toSimpleGraph.Connected) (hmass : ∀ v : closedCellsMeeting T W, 0 < cellMass T μ v)
    (hsum : Summable fun v : closedCellsMeeting T W => cellMass T μ v) {c : Euc d} {ρ ε : ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hε : ∀ v, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε) (hBW : Metric.ball c ρ ⊆ W)
    (hbd : (ballBoundary T W (Metric.ball c ρ)).Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) {v : closedCellsMeeting T W}
    (hv : v ∈ ballCells T W (Metric.ball c ρ)) :
    𝓧.P v {ω | 𝓧.trajectory ω ∈ stepBad (fun v : closedCellsMeeting T W => T.pos v) (ballBoundary T W (Metric.ball c ρ)) δ c (ρ + ε + r)} ≤
      𝓧.P v {ω | WindowExceeds (fun v : closedCellsMeeting T W => T.pos v) (ballBoundary T W (Metric.ball c ρ)) δ r (𝓧.trajectory ω)} := by
  have := countable_closedCellsMeeting (T := T) (U := W)
  set A := ballBoundary T W (Metric.ball c ρ) with hA
  set pos : closedCellsMeeting T W → Euc d := fun v => T.pos v with hpos
  have hv' : v ∉ A := notMem_ballBoundary_of_mem hv
  have hno := h.ae_mem_ballCells_of_lt_hitT hconn hmass hsum hBW hv
  have hgrid := h.ae_grid_mem_ballCells_of_lt_hitT hconn hmass hsum hBW hv δ
  obtain ⟨hmin, hW⟩ := h
  have hcell : ∀ᵐ ω ∂𝓧.P v, ∃ p, 𝓧.trajectory ω ∈ walkCell A δ p :=
    ae_of_ae_map 𝓧.measurable_trajectory.aemeasurable (ae_mem_walkCell hW hbd hδ v)
  refine measure_mono_ae ?_
  filter_upwards [ae_hitT_ne_top hW hbd v, ae_sampling_bounds hW hv' hδ, ae_samplingTime_eq_detTime hW hbd hδ hv', hno, hgrid, hcell]
    with ω hT hb hS hno' hgrid' hcell' hbad
  set θ := 𝓧.trajectory ω with hθ
  obtain ⟨p, hp⟩ := hcell'
  have hdet : detTime A δ θ = ((p.1 + 1 : ℕ) : ℝ≥0) * δ := by
    rw [detTime, hp.1]
  -- the walk visits a far vertex before the sampling time
  have hfar : ∃ s ≤ detTime A δ θ, ∃ y, θ s = some y ∧ ρ + ε + r < ‖pos y - c‖ := by
    rcases hbad with (hnone | ⟨y, hy, hC⟩) | hdy
    · have hnone' : θ (detTime A δ θ) = none := hnone
      rw [hdet, hp.2] at hnone'
      exact absurd hnone' (by simp)
    · exact ⟨_, le_rfl, y, hy, hC⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hdy
      obtain ⟨j, hle, y, hy, hC⟩ := mem_iUnion.1 hk
      exact ⟨_, hle, y, hy, hC⟩
  obtain ⟨s, hsS, y, hy, hC⟩ := hfar
  induction hTθ : hitT A θ using WithTop.recTopCoe with
  | top => exact absurd hTθ hT
  | coe t =>
    obtain ⟨hb₁, hb₂, hb₃⟩ := hb t hTθ
    have hSamp : samplingTime A δ θ = (gridCeil δ t : ℝ≥0) := by
      rw [samplingTime, hTθ]
      rfl
    have hdetS : detTime A δ θ = gridCeil δ t := by
      have := hS
      rw [hSamp] at this
      exact (WithTop.coe_inj.1 this).symm
    obtain ⟨k, hk⟩ := samplingTime_eq_grid hSamp
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      refine ⟨k - 1, ?_⟩
      have hkpos : k ≠ 0 := by
        rintro rfl
        rw [hk] at hb₃
        simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero] at hb₃
        exact hδ.ne' hb₃
      omega
    have hsub : gridCeil δ t - δ = (k' : ℝ≥0) * δ := by
      rw [hk]
      push_cast
      rw [add_mul, one_mul, add_tsub_cancel_right]
    have hk't : (((k' : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) < hitT A θ := by
      rw [hTθ, WithTop.coe_lt_coe, ← hsub]
      exact hb₁
    obtain ⟨y₀, hy₀, hy₀θ⟩ := hgrid' k' hk't
    have hy₀bd := norm_pos_sub_lt_of_mem_ballCells hε hy₀
    by_cases hst : (s : WithTop ℝ≥0) < hitT A θ
    · rcases hno' s hst with hnone | ⟨y', hy', hyθ⟩
      · rw [hy] at hnone
        exact absurd hnone (by simp)
      · have hyy' : y = y' := Option.some.inj (hy.symm.trans hyθ)
        subst hyy'
        have := norm_pos_sub_lt_of_mem_ballCells hε hy'
        have hC' : ρ + ε + r < ‖T.pos y - c‖ := hC
        linarith
    · have hts : t ≤ s := by
        rw [hTθ, WithTop.coe_lt_coe] at hst
        exact not_lt.1 hst
      refine ⟨gridCeil δ t, hSamp, s, ⟨hb₁.le.trans hts, hdetS ▸ hsS⟩, y, y₀, hy, by rw [hsub]; exact hy₀θ, ?_⟩
      have htri : ‖pos y - c‖ ≤ dist (pos y) (pos y₀) + ‖pos y₀ - c‖ := by
        rw [dist_eq_norm]
        calc ‖pos y - c‖ = ‖(pos y - pos y₀) + (pos y₀ - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      have hy₀bd' : ‖pos y₀ - c‖ < ρ + ε := hy₀bd
      linarith

end RefGraph

end ParameterizedWalk
