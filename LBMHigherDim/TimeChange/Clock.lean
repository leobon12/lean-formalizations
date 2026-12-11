import LBMHigherDim.Prototype.LBM
import LBMHigherDim.Brownian.StrongMarkov

/-!
# The inverse clock `C_t = inf{s : A_s > t}` (blueprint L2A, Lemma L2A.1a(a))

For a clock `A : BrownianPath d → ℝ≥0 → ℝ≥0∞` that is nondecreasing in time for every path and `𝓕⁰_s`-measurable at each time
`s` (as `pcafClock ν`, Theorem L2.10), and for every path:

* `invClock_lt_iff`, `invClock_lt_iff_rat`: `C_t < u ⟺ ∃ s < u, A_s > t` (rational `s` suffice);
* `measurableSet_invClock_lt`: `{C_t < u} ∈ 𝓕⁰_u`; `isStoppingTime_invClock`: `C_t` is an `𝓕⁺`-stopping time;
* `monotone_invClock`, `continuousWithinAt_invClock`: `t ↦ C_t` is nondecreasing and right-continuous;
* `invClockAt A ω S = inf{s : A_s > S}` for `S ∈ [0,∞]` (`= C_S` for finite `S`, `= ∞` for `S = ∞`).

The general right-continuity lemma of `𝓕⁺` used here: `measurableSet_inter_le_of_lt` (`E ∩ {T < u} ∈ 𝓕⁺_u` for all `u > 0`
implies `E ∩ {T ≤ u} ∈ 𝓕⁺_u`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Right-continuity of `𝓕⁺` for sets of the form `E ∩ {T ≤ u}` -/

theorem tendsto_add_mul_half_pow (u w : ℝ≥0) :
    Tendsto (fun n : ℕ => ((u + w * (1 / 2) ^ (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (u : ℝ≥0∞)) := by
  refine ENNReal.tendsto_coe.2 ?_
  have h : Tendsto (fun n : ℕ => w * ((1 : ℝ≥0) / 2) ^ (n + 1)) atTop (𝓝 (w * 0)) :=
    tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))
  rw [mul_zero] at h
  simpa using tendsto_const_nhds.add h

/-- `𝓕⁺` is right-continuous, for sets cut by a time: if `E ∩ {T < u} ∈ 𝓕⁺_u` for every `u > 0`, then
`E ∩ {T ≤ u} ∈ 𝓕⁺_u` for every `u`. -/
theorem measurableSet_inter_le_of_lt {T : BrownianPath d → ℝ≥0∞} {E : Set (BrownianPath d)}
    (h : ∀ u : ℝ≥0, 0 < u → MeasurableSet[pathSigmaPlus d u] (E ∩ {ω | T ω < u})) (u : ℝ≥0) :
    MeasurableSet[pathSigmaPlus d u] (E ∩ {ω | T ω ≤ u}) := by
  simp only [pathSigmaPlus, MeasurableSpace.measurableSet_iInf]
  intro v hv
  set w : ℕ → ℝ≥0 := fun n => u + (v - u) * (1 / 2) ^ (n + 1) with hw
  have hvu : 0 < v - u := tsub_pos_of_lt hv
  have hw_gt : ∀ n, u < w n := fun n => lt_add_of_pos_right _ (mul_pos hvu (pow_pos (by norm_num) _))
  have hw_lt : ∀ n, w n < v := by
    intro n
    have h1 : (v - u) * (1 / 2) ^ (n + 1) < v - u := by
      refine mul_lt_of_lt_one_right hvu (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
    calc w n = u + (v - u) * (1 / 2) ^ (n + 1) := rfl
      _ < u + (v - u) := by gcongr
      _ = v := add_tsub_cancel_of_le hv.le
  have e : E ∩ {ω | T ω ≤ u} = ⋂ n : ℕ, E ∩ {ω | T ω < w n} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨hE, hT⟩ n
      exact ⟨hE, hT.trans_lt (ENNReal.coe_lt_coe.2 (hw_gt n))⟩
    · intro hn
      refine ⟨(hn 0).1, ?_⟩
      exact ge_of_tendsto' (tendsto_add_mul_half_pow u (v - u)) fun n => (hn n).2.le
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  exact pathSigmaPlus_le_pathSigma (hw_lt n) _ (h (w n) ((zero_le).trans_lt (hw_gt n)))

/-! ### The inverse clock -/

variable (A : BrownianPath d → ℝ≥0 → ℝ≥0∞)

theorem invClock_lt_iff (ω : BrownianPath d) (t : ℝ≥0) (u : ℝ≥0∞) :
    invClock A ω t < u ↔ ∃ s : ℝ≥0, (t : ℝ≥0∞) < A ω s ∧ (s : ℝ≥0∞) < u := by
  unfold invClock
  simp only [iInf_lt_iff, exists_prop]

theorem invClock_le_of_lt {ω : BrownianPath d} {t s : ℝ≥0} (h : (t : ℝ≥0∞) < A ω s) : invClock A ω t ≤ s :=
  iInf₂_le s h

theorem monotone_invClock (ω : BrownianPath d) : Monotone (invClock A ω) := by
  intro t t' htt'
  refine le_iInf₂ fun s hs => invClock_le_of_lt A ?_
  exact (ENNReal.coe_le_coe.2 htt').trans_lt hs

variable {A}

/-- Rational times suffice (`A` nondecreasing along the path). -/
theorem invClock_lt_iff_rat {ω : BrownianPath d} (hA : Monotone (A ω)) (t u : ℝ≥0) :
    invClock A ω t < u ↔ ∃ q : ℚ, (q : ℝ).toNNReal < u ∧ (t : ℝ≥0∞) < A ω (q : ℝ).toNNReal := by
  rw [invClock_lt_iff]
  constructor
  · rintro ⟨s, hts, hsu⟩
    obtain ⟨q, hsq, hqu⟩ := exists_rat_btwn (show (s : ℝ) < u from ENNReal.coe_lt_coe.1 hsu)
    refine ⟨q, ?_, hts.trans_le (hA ?_)⟩
    · rw [Real.toNNReal_lt_iff_lt_coe (s.coe_nonneg.trans hsq.le)]
      exact hqu
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (s.coe_nonneg.trans hsq.le)]
      exact hsq.le
  · rintro ⟨q, hqu, ht⟩
    exact ⟨_, ht, ENNReal.coe_lt_coe.2 hqu⟩

/-- `{C_t < u} ∈ 𝓕⁰_u`. -/
theorem measurableSet_invClock_lt (hA : ∀ ω, Monotone (A ω))
    (hAm : ∀ s, Measurable[pathSigma d s] fun ω => A ω s) (t u : ℝ≥0) :
    MeasurableSet[pathSigma d u] {ω | invClock A ω t < u} := by
  have e : {ω | invClock A ω t < u} =
      ⋃ q : ℚ, {ω : BrownianPath d | (q : ℝ).toNNReal < u ∧ (t : ℝ≥0∞) < A ω (q : ℝ).toNNReal} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact invClock_lt_iff_rat (hA ω) t u
  rw [e]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases hq : (q : ℝ).toNNReal < u
  · simp only [hq, true_and]
    exact pathSigma_mono hq.le _ (measurableSet_lt measurable_const (hAm _))
  · simp [hq]

/-- `C_t` is an `𝓕⁺`-stopping time. -/
theorem measurableSet_invClock_le (hA : ∀ ω, Monotone (A ω))
    (hAm : ∀ s, Measurable[pathSigma d s] fun ω => A ω s) (t u : ℝ≥0) :
    MeasurableSet[pathSigmaPlus d u] {ω | invClock A ω t ≤ u} := by
  have h := measurableSet_inter_le_of_lt (E := univ) (T := fun ω => invClock A ω t) (fun v _ => by
    rw [univ_inter]
    exact pathSigma_le_pathSigmaPlus d v _ (measurableSet_invClock_lt hA hAm t v)) u
  rwa [univ_inter] at h

theorem isStoppingTime_invClock (hA : ∀ ω, Monotone (A ω))
    (hAm : ∀ s, Measurable[pathSigma d s] fun ω => A ω s) (t : ℝ≥0) :
    IsStoppingTime (pathFiltPlus d) (fun ω => invClock A ω t) :=
  isStoppingTime_pathFiltPlus_iff.2 fun u => measurableSet_invClock_le hA hAm t u

theorem measurable_invClock (hA : ∀ ω, Monotone (A ω))
    (hAm : ∀ s, Measurable[pathSigma d s] fun ω => A ω s) (t : ℝ≥0) :
    Measurable fun ω => invClock A ω t :=
  (isStoppingTime_invClock hA hAm t).measurable'

/-- `t ↦ C_t` is right-continuous for every path. -/
theorem continuousWithinAt_invClock (ω : BrownianPath d) (t : ℝ≥0) :
    ContinuousWithinAt (invClock A ω) (Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici, (monotone_invClock A ω).continuousWithinAt_Ioi_iff_rightLim_eq,
    (monotone_invClock A ω).rightLim_eq_sInf]
  refine le_antisymm ?_ (le_sInf ?_)
  · by_contra hcon
    push_neg at hcon
    obtain ⟨s, hts, hsb⟩ := (invClock_lt_iff A ω t _).1 hcon
    obtain ⟨r, htr, hrs⟩ := exists_between hts
    have hr : r ≠ ⊤ := ne_top_of_lt hrs
    have htr' : t < r.toNNReal := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hr]; exact htr
    have hle : invClock A ω r.toNNReal ≤ s := invClock_le_of_lt A (by rwa [ENNReal.coe_toNNReal hr])
    exact lt_irrefl _ ((sInf_le (mem_image_of_mem (invClock A ω) (show r.toNNReal ∈ Ioi t from htr'))).trans_lt
      (hle.trans_lt hsb))
  · rintro _ ⟨t', ht', rfl⟩
    exact monotone_invClock A ω (le_of_lt ht')

/-! ### The inverse clock at a `[0,∞]`-valued time -/

variable (A)

/-- `C_S = inf{s : A_s > S}` for `S ∈ [0, ∞]`: `= C_S` for finite `S` (`invClockAt_coe`), `= ∞` for `S = ∞`. -/
noncomputable def invClockAt (ω : BrownianPath d) (S : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : S < A ω s), (s : ℝ≥0∞)

theorem invClockAt_coe (ω : BrownianPath d) (t : ℝ≥0) : invClockAt A ω t = invClock A ω t := rfl

@[simp] theorem invClockAt_top (ω : BrownianPath d) : invClockAt A ω ⊤ = ⊤ := by
  simp [invClockAt]

theorem invClockAt_lt_iff (ω : BrownianPath d) (S u : ℝ≥0∞) :
    invClockAt A ω S < u ↔ ∃ s : ℝ≥0, S < A ω s ∧ (s : ℝ≥0∞) < u := by
  unfold invClockAt
  simp only [iInf_lt_iff, exists_prop]

theorem invClockAt_eq (ω : BrownianPath d) (S : ℝ≥0∞) :
    invClockAt A ω S = if S = ⊤ then ⊤ else invClock A ω S.toNNReal := by
  split_ifs with h
  · rw [h, invClockAt_top]
  · rw [← invClockAt_coe, ENNReal.coe_toNNReal h]

end LBMHigherDim
