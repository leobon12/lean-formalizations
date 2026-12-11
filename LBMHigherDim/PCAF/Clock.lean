import LBMHigherDim.PCAF.Paths
import GMCTilings.Clock.JointMeasurable
import GMCTilings.Clock.Markov

/-!
# The limsup clock `pcafClock` along a path (blueprint L2, Theorem L2.10, definition and (b))

For every path: `pcafClock ν ω` is nondecreasing, vanishes at `0`, and `pcafClock ν · t` is `𝓕⁰_t`-measurable (R3-L2#03). On the
set `Λ = {ClockExists ν ·}` of paths along which GMCTilings' dyadic approximations converge locally uniformly, it equals
GMCTilings' `clock` (`coe_clock_eq_pcafClock`, ruling L7's bridge), hence is finite, continuous and additive; `Λ` is Borel and
shift invariant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem pcafClock_stopPath (ν : Measure (Euc d)) (t : ℝ≥0) (ω : BrownianPath d) :
    pcafClock ν (stopPath t ω) t = pcafClock ν ω t := by
  unfold pcafClock
  congr 1
  funext k
  congr 1
  exact clockApprox_congr ν (dyadic_pos k) _ fun u hu => by rw [stopPath_apply, min_eq_left hu]

theorem measurable_pcafClock [IsLocallyFiniteMeasure ν] (t : ℝ≥0) :
    Measurable fun ω : BrownianPath d => pcafClock ν ω t :=
  Measurable.limsup fun k => (measurable_clockApprox_path ν (dyadic_pos k) t).ennreal_ofReal

/-- `F^ν_t` is `𝓕⁰_t`-measurable for every `t` (Theorem L2.10, R3-L2#03). -/
theorem measurable_pcafClock_pathSigma [IsLocallyFiniteMeasure ν] (t : ℝ≥0) :
    Measurable[pathSigma d t] fun ω : BrownianPath d => pcafClock ν ω t :=
  measurable_pathSigma_of_stop (measurable_pcafClock t) fun ω => pcafClock_stopPath ν t ω

theorem measurable_pcafClock_pathSigmaPlus [IsLocallyFiniteMeasure ν] (t : ℝ≥0) :
    Measurable[pathSigmaPlus d t] fun ω : BrownianPath d => pcafClock ν ω t :=
  (measurable_pcafClock_pathSigma t).mono (pathSigma_le_pathSigmaPlus t) le_rfl

/-- `t ↦ F^ν_t(ω)` is nondecreasing for every path. -/
theorem monotone_pcafClock [IsLocallyFiniteMeasure ν] (ω : BrownianPath d) : Monotone (pcafClock ν ω) := by
  intro s t hst
  unfold pcafClock
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
  exact ENNReal.ofReal_le_ofReal (monotone_clockApprox ν (dyadic_pos k) ω hst)

@[simp] theorem pcafClock_zero (ω : BrownianPath d) : pcafClock ν ω 0 = 0 := by
  unfold pcafClock
  simp

/-- On `Λ = ClockExists ν`, the limsup is a limit. -/
theorem ClockExists.tendsto_pcafClock [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (h : ClockExists ν ω) (t : ℝ≥0) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) ω t)) atTop (𝓝 (pcafClock ν ω t)) := by
  have hl : Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) ω t)) atTop
      (𝓝 (ENNReal.ofReal (clock ν ω t))) := ENNReal.tendsto_ofReal (h.tendsto t)
  unfold pcafClock
  rwa [hl.limsup_eq]

/-- **Bridge to GMCTilings' `clock`** (ruling L7; prototype `clock_eq_pcafClock`): on `Λ` they agree. -/
theorem coe_clock_eq_pcafClock [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (h : ClockExists ν ω) (t : ℝ≥0) :
    (clock ν ω t : ℝ≥0∞) = pcafClock ν ω t := by
  have hl : Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) ω t)) atTop
      (𝓝 (ENNReal.ofReal (clock ν ω t))) := ENNReal.tendsto_ofReal (h.tendsto t)
  unfold pcafClock
  rw [hl.limsup_eq, ENNReal.ofReal_coe_nnreal]

theorem ClockExists.pcafClock_ne_top [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (h : ClockExists ν ω) (t : ℝ≥0) :
    pcafClock ν ω t ≠ ⊤ := by
  rw [← coe_clock_eq_pcafClock h]; exact ENNReal.coe_ne_top

theorem ClockExists.continuous_pcafClock [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (h : ClockExists ν ω) :
    Continuous (pcafClock ν ω) := by
  have : pcafClock ν ω = fun t => (clock ν ω t : ℝ≥0∞) := funext fun t => (coe_clock_eq_pcafClock h t).symm
  rw [this]
  exact ENNReal.continuous_coe.comp h.continuous

theorem ClockExists.pcafClock_add [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (h : ClockExists ν ω) (s t : ℝ≥0) :
    pcafClock ν ω (s + t) = pcafClock ν ω s + pcafClock ν (shiftPath s ω) t := by
  rw [← coe_clock_eq_pcafClock h, ← coe_clock_eq_pcafClock h, ← coe_clock_eq_pcafClock (h.shift s), h.clock_add,
    ENNReal.coe_add]

/-- `Λ` is Borel (as GMCTilings' `measurableSet_clockExistsSet`, for a fixed measure). -/
theorem measurableSet_clockExists [IsLocallyFiniteMeasure ν] :
    MeasurableSet {ω : BrownianPath d | ClockExists ν ω} := by
  have e : {ω : BrownianPath d | ClockExists ν ω} = ⋂ n : ℕ, ⋂ m : ℕ, ⋃ K : ℕ, ⋂ j : ℕ, ⋂ k : ℕ, ⋂ q : ℚ,
      {ω : BrownianPath d | (K ≤ j ∧ K ≤ k ∧ (0 : ℚ) ≤ q ∧ q ≤ (n : ℚ)) →
        ω ∈ {ω : BrownianPath d | |clockApprox ν ((1 / 2) ^ j) ω (q : ℝ).toNNReal -
          clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal| ≤ 1 / ((m : ℝ) + 1)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ClockExists,
      exists_tendstoLocallyUniformly_iff fun k => continuous_clockApprox ν (dyadic_pos k) ω, CauchyRat, mem_iInter,
      mem_iUnion]
    constructor
    · intro h n m
      obtain ⟨K, hK⟩ := h n m
      exact ⟨K, fun j k q hc => hK j k q hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
    · intro h n m
      obtain ⟨K, hK⟩ := h n m
      exact ⟨K, fun j k q h1 h2 h3 h4 => hK j k q ⟨h1, h2, h3, h4⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun K =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun q =>
      measurableSet_imp_const _ ?_
  have hm : Measurable fun ω : BrownianPath d => |clockApprox ν ((1 / 2) ^ j) ω (q : ℝ).toNNReal -
      clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal| :=
    ((measurable_clockApprox_path ν (dyadic_pos j) _).sub (measurable_clockApprox_path ν (dyadic_pos k) _)).abs
  exact measurableSet_le hm measurable_const

end LBMHigherDim.PCAF
