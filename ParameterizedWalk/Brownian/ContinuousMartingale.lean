import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import BouRabeeGwynne.BrownianStoppingApprox

/-!
# Continuous martingales: optional stopping and Doob's `L²` inequality

Abstract results for real processes indexed by `ℝ≥0`, used for the Dynkin martingales of Brownian motion
(blueprint W5, Lemma 9.9.A, formula (D); W5 notes (d), item M4). Mathlib only has the discrete-time theory.

* `martingale_of_setIntegral_eq`: the martingale property from integrals over the events of the past.
* `integral_comp_stopping_eq`: `E[M_σ] = E[M_0]` for a bounded stopping time `σ`, if `M` has continuous paths and is
  bounded on bounded time intervals (dyadic stopping times from above and Mathlib's optional sampling).
* `martingale_stoppedAt`: the stopped process `M_{τ ∧ t}` is again a martingale.
* `integral_runMax_sq_le`: Doob's `L²` inequality in discrete time, from a pathwise inequality (Acciaio et al.,
  "A trajectorial interpretation of Doob's martingale inequalities"), so that neither the layer-cake formula nor
  the absorption of a finite second moment is needed.
* `lintegral_iSup_sq_le`: Doob's `L²` inequality in continuous time, `E[sup_{t ≤ T} M_t²] ≤ 4 E[M_T²]`, for continuous
  `L²` martingales.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A process which is bounded, uniformly in `ω`, on every bounded time interval. -/
def BoundedOnBoundedTimes (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ ω, |M t ω| ≤ C

/-- The time `τ ∧ t` as an element of `ℝ≥0`. -/
noncomputable def stopTimeAt (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ≥0 := (min (τ ω) t).toNNReal

lemma coe_stopTimeAt (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    (stopTimeAt τ t ω : ℝ≥0∞) = min (τ ω) t :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

lemma stopTimeAt_le (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : stopTimeAt τ t ω ≤ t := by
  rw [← ENNReal.coe_le_coe, coe_stopTimeAt]
  exact min_le_right _ _

lemma stopTimeAt_mono (τ : Ω → ℝ≥0∞) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    stopTimeAt τ s ω ≤ stopTimeAt τ t ω := by
  rw [← ENNReal.coe_le_coe, coe_stopTimeAt, coe_stopTimeAt]
  exact min_le_min_left _ (ENNReal.coe_le_coe.mpr hst)

lemma stopTimeAt_eq_of_le {τ : Ω → ℝ≥0∞} {t : ℝ≥0} {ω : Ω} (h : (t : ℝ≥0∞) ≤ τ ω) :
    stopTimeAt τ t ω = t := by
  rw [← ENNReal.coe_inj, coe_stopTimeAt, min_eq_right h]

/-- The stopped process `M_{τ ∧ t}`. -/
noncomputable def stoppedAt (M : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M (stopTimeAt τ t ω) ω

lemma continuous_stopTimeAt (τ : Ω → ℝ≥0∞) (ω : Ω) : Continuous fun t => stopTimeAt τ t ω := by
  by_cases h : τ ω = ⊤
  · have : (fun t => stopTimeAt τ t ω) = id := by
      funext t
      exact stopTimeAt_eq_of_le (by simp [h])
    rw [this]
    exact continuous_id
  · have : (fun t => stopTimeAt τ t ω) = fun t => min (τ ω).toNNReal t := by
      funext t
      rw [← ENNReal.coe_inj, coe_stopTimeAt, ENNReal.coe_min, ENNReal.coe_toNNReal h]
    rw [this]
    fun_prop

lemma continuous_stoppedAt {M : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => M t ω)
    (τ : Ω → ℝ≥0∞) (ω : Ω) : Continuous fun t => stoppedAt M τ t ω :=
  (hc ω).comp (continuous_stopTimeAt τ ω)

lemma BoundedOnBoundedTimes.stoppedAt {M : ℝ≥0 → Ω → ℝ} (hb : BoundedOnBoundedTimes M)
    (τ : Ω → ℝ≥0∞) : BoundedOnBoundedTimes (stoppedAt M τ) := by
  intro T
  obtain ⟨C, hC⟩ := hb T
  exact ⟨C, fun t ht ω => hC _ ((stopTimeAt_le τ t ω).trans ht) ω⟩

lemma isStoppingTime_stopTimeAt {𝓕 : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    IsStoppingTime 𝓕 (fun ω => (stopTimeAt τ t ω : ℝ≥0∞)) := by
  have : (fun ω => (stopTimeAt τ t ω : ℝ≥0∞)) = fun ω => min (τ ω) t := by
    funext ω
    exact coe_stopTimeAt τ t ω
  rw [this]
  exact hτ.min_const t

private lemma untopA_coe' (x : ℝ≥0) : ((x : WithTop ℝ≥0)).untopA = x := by
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  rfl

/-- The stopped process of an adapted continuous process is adapted. -/
lemma stronglyAdapted_stoppedAt {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous fun t => M t ω) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime 𝓕 τ) : StronglyAdapted 𝓕 (stoppedAt M τ) := by
  have h := (ha.isStronglyProgressive_of_continuous hc).stronglyAdapted_stoppedProcess hτ
  have heq : stoppedAt M τ = stoppedProcess M τ := by
    funext t ω
    have hval : min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) = (stopTimeAt τ t ω : WithTop ℝ≥0) :=
      (min_comm _ _).trans (coe_stopTimeAt τ t ω).symm
    simp only [stoppedAt, stoppedProcess, hval, untopA_coe']
  rwa [heq]

/-- A criterion for the martingale property, from the integrals over the events of the past. -/
theorem martingale_of_setIntegral_eq [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 M) (hi : ∀ t, Integrable (M t) P)
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A → ∫ ω in A, M t ω ∂P = ∫ ω in A, M s ω ∂P) :
    Martingale M 𝓕 P := by
  refine ⟨ha, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t)
    (fun A _ _ => (hi s).integrableOn) (fun A hA _ => (h s t hst A hA).symm)
    (ha s).aestronglyMeasurable).symm

/-- A process with continuous paths, bounded on bounded time intervals and adapted is integrable at every time. -/
lemma integrable_of_bounded [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 M) (hb : BoundedOnBoundedTimes M) (t : ℝ≥0) : Integrable (M t) P := by
  obtain ⟨C, hC⟩ := hb t
  exact Integrable.of_bound ((ha t).mono (𝓕.le t)).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa using hC t le_rfl ω)

private lemma dyadicStoppingTime_le_add_one {σ : Ω → ℝ≥0} {N : ℝ≥0} (hN : ∀ ω, σ ω ≤ N) (n : ℕ) (ω : Ω) :
    BouRabeeGwynne.dyadicStoppingTime σ n ω ≤ N + 1 := by
  have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
  have hqone : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := one_le_pow₀ (by norm_num)
  unfold BouRabeeGwynne.dyadicStoppingTime
  rw [div_le_iff₀ hq]
  have h1 : ((⌈σ ω * (2 : ℝ≥0) ^ n⌉₊ : ℕ) : ℝ≥0) ≤ σ ω * (2 : ℝ≥0) ^ n + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  calc ((⌈σ ω * (2 : ℝ≥0) ^ n⌉₊ : ℕ) : ℝ≥0) ≤ σ ω * (2 : ℝ≥0) ^ n + 1 := h1
    _ ≤ N * (2 : ℝ≥0) ^ n + (2 : ℝ≥0) ^ n := by
        gcongr
        exact hN ω
    _ = (N + 1) * (2 : ℝ≥0) ^ n := by ring

/-- **Optional stopping at a bounded stopping time** for a martingale with continuous paths, bounded on bounded time
intervals: `E[M_σ] = E[M_0]`. Proof: dyadic stopping times from above have finite range, Mathlib's optional sampling
applies to them; pass to the limit by continuity and dominated convergence. -/
theorem integral_comp_stopping_eq [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun t => M t ω) (hb : BoundedOnBoundedTimes M)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : ℝ≥0∞))) {N : ℝ≥0} (hN : ∀ ω, σ ω ≤ N) :
    ∫ ω, M (σ ω) ω ∂P = ∫ ω, M 0 ω ∂P := by
  classical
  obtain ⟨C, hC⟩ := hb (N + 1)
  let τ : ℕ → Ω → ℝ≥0 := fun n ω => BouRabeeGwynne.dyadicStoppingTime σ n ω
  have hτstop (n : ℕ) : IsStoppingTime 𝓕 (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    BouRabeeGwynne.isStoppingTime_dyadicStoppingTime 𝓕 hσ n
  have hτle (n : ℕ) (ω : Ω) : ((τ n ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((N + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.mpr (dyadicStoppingTime_le_add_one hN n ω)
  have hrange (n : ℕ) : (Set.range fun ω => (τ n ω : WithTop ℝ≥0)).Countable := by
    refine ((BouRabeeGwynne.dyadicStoppingRange N n).countable_toSet.image
      (fun x : ℝ≥0 => (x : WithTop ℝ≥0))).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨τ n ω, BouRabeeGwynne.dyadicStoppingTime_mem_range hN n ω, rfl⟩
  have hsv (n : ℕ) : stoppedValue M (fun ω => (τ n ω : WithTop ℝ≥0)) =ᵐ[P]
      P[M (N + 1) | (hτstop n).measurableSpace] :=
    hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτstop n) (hτle n) (hrange n)
  have hsvapp (n : ℕ) : (fun ω => M (τ n ω) ω) =
      stoppedValue M (fun ω => (τ n ω : WithTop ℝ≥0)) := by
    funext ω
    simp only [stoppedValue, untopA_coe']
  have hmean (n : ℕ) : ∫ ω, M (τ n ω) ω ∂P = ∫ ω, M 0 ω ∂P := by
    rw [hsvapp, integral_congr_ae (hsv n),
      integral_condExp ((hτstop n).measurableSpace_le)]
    have h0 := hM.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ N + 1) MeasurableSet.univ
    simpa using h0.symm
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω => M (τ n ω) ω) P := by
    rw [hsvapp]
    exact integrable_condExp.aestronglyMeasurable.congr (hsv n).symm
  have hlim : Tendsto (fun n => ∫ ω, M (τ n ω) ω ∂P) atTop (𝓝 (∫ ω, M (σ ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) hmeas (integrable_const C)
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · exact hC _ (dyadicStoppingTime_le_add_one hN n ω) ω
    · exact (hc ω).tendsto (σ ω) |>.comp (BouRabeeGwynne.tendsto_dyadicStoppingTime σ ω)
  simp only [hmean] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- A stopped martingale with continuous paths, bounded on bounded time intervals, is a martingale. The proof is the
classical one by the characterisation with bounded stopping times: for `A ∈ F_s`, the time equal to `τ ∧ t` on `A` and
to `τ ∧ s` off `A` is a bounded stopping time. -/
theorem martingale_stoppedAt [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun t => M t ω) (hb : BoundedOnBoundedTimes M)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime 𝓕 τ) : Martingale (stoppedAt M τ) 𝓕 P := by
  classical
  have ha : StronglyAdapted 𝓕 (stoppedAt M τ) := stronglyAdapted_stoppedAt hM.1 hc hτ
  have hint : ∀ t, Integrable (stoppedAt M τ t) P := integrable_of_bounded ha (hb.stoppedAt τ)
  refine martingale_of_setIntegral_eq ha hint fun s t hst A hA => ?_
  have hAm : MeasurableSet A := 𝓕.le s _ hA
  let σ : Ω → ℝ≥0 := A.piecewise (stopTimeAt τ t) (stopTimeAt τ s)
  have hσle : ∀ ω, σ ω ≤ t := fun ω => by
    by_cases hω : ω ∈ A
    · simpa [σ, hω] using stopTimeAt_le τ t ω
    · simpa [σ, hω] using (stopTimeAt_le τ s ω).trans hst
  have hσstop : IsStoppingTime 𝓕 (fun ω => (σ ω : ℝ≥0∞)) := by
    intro r
    change MeasurableSet[𝓕 r] {ω | ((σ ω : ℝ≥0∞) : WithTop ℝ≥0) ≤ r}
    by_cases hr : s ≤ r
    · have hAr : MeasurableSet[𝓕 r] A := 𝓕.mono hr _ hA
      have h1 := isStoppingTime_stopTimeAt hτ t r
      have h2 := isStoppingTime_stopTimeAt hτ s r
      have : {ω | ((σ ω : ℝ≥0∞) : WithTop ℝ≥0) ≤ r} =
          (A ∩ {ω | ((stopTimeAt τ t ω : ℝ≥0∞) : WithTop ℝ≥0) ≤ r}) ∪
            (Aᶜ ∩ {ω | ((stopTimeAt τ s ω : ℝ≥0∞) : WithTop ℝ≥0) ≤ r}) := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [σ, hω]
      rw [this]
      exact (hAr.inter h1).union (hAr.compl.inter h2)
    · have hrs : r < s := lt_of_not_ge hr
      have h1 := hτ r
      have key : ∀ u, s ≤ u → ∀ ω, stopTimeAt τ u ω ≤ r ↔ τ ω ≤ r := by
        intro u hu ω
        rw [← ENNReal.coe_le_coe, coe_stopTimeAt, min_le_iff]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd (ENNReal.coe_le_coe.mp h) (not_le.mpr (hrs.trans_le hu))
        · exact Or.inl
      have : {ω | ((σ ω : ℝ≥0∞) : WithTop ℝ≥0) ≤ r} = {ω | τ ω ≤ r} := by
        ext ω
        by_cases hω : ω ∈ A
        · have := key t hst ω
          simp only [mem_ofPred_eq, σ, Set.piecewise_eq_of_mem _ _ _ hω]
          exact (ENNReal.coe_le_coe.trans this)
        · have := key s le_rfl ω
          simp only [mem_ofPred_eq, σ, Set.piecewise_eq_of_notMem _ _ _ hω]
          exact (ENNReal.coe_le_coe.trans this)
      rw [this]
      exact h1
  have hσ := integral_comp_stopping_eq hM hc hb hσstop hσle
  have hs := integral_comp_stopping_eq hM hc hb (isStoppingTime_stopTimeAt hτ s)
    (fun ω => stopTimeAt_le τ s ω)
  have hsplit : ∫ ω, M (σ ω) ω ∂P =
      ∫ ω in A, stoppedAt M τ t ω ∂P + ∫ ω in Aᶜ, stoppedAt M τ s ω ∂P := by
    have hpw : (fun ω => M (σ ω) ω) = A.piecewise (stoppedAt M τ t) (stoppedAt M τ s) := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [σ, hω, stoppedAt]
    rw [hpw, integral_piecewise hAm (hint t).integrableOn (hint s).integrableOn]
  have htot : ∫ ω, M (stopTimeAt τ s ω) ω ∂P =
      ∫ ω in A, stoppedAt M τ s ω ∂P + ∫ ω in Aᶜ, stoppedAt M τ s ω ∂P :=
    (integral_add_compl hAm (hint s)).symm
  linarith

/-! ### Doob's `L²` inequality -/

/-- The running maximum `max_{j ≤ k} a_j` of a sequence. -/
noncomputable def runningMax (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k + 1 => max (runningMax a k) (a (k + 1))

lemma le_runningMax (a : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) : a j ≤ runningMax a k := by
  induction k, hjk using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  | succ k _ ih => exact ih.trans (le_max_left _ _)

lemma runningMax_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (k : ℕ) : 0 ≤ runningMax a k :=
  (ha k).trans (le_runningMax a le_rfl)

/-- The pathwise form of Doob's `L²` inequality (Acciaio–Beiglböck–Penkner–Schachermayer–Temme): for a nonnegative
sequence with running maximum `S`, `S_n² ≤ 4 a_n² - 4 ∑_{k<n} S_k (a_{k+1} - a_k)`. -/
theorem runningMax_sq_le (a : ℕ → ℝ) (n : ℕ) :
    runningMax a n ^ 2 ≤
      4 * a n ^ 2 - 4 * ∑ k ∈ Finset.range n, runningMax a k * (a (k + 1) - a k) := by
  have inv : ∀ n, -4 * (runningMax a n * a n) + 2 * runningMax a n ^ 2 ≤
      -4 * ∑ k ∈ Finset.range n, runningMax a k * (a (k + 1) - a k) := by
    intro n
    induction n with
    | zero =>
      simp only [runningMax, Finset.range_zero, Finset.sum_empty]
      nlinarith [sq_nonneg (a 0)]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      change -4 * (max (runningMax a n) (a (n + 1)) * a (n + 1)) +
        2 * max (runningMax a n) (a (n + 1)) ^ 2 ≤ _
      rcases le_total (a (n + 1)) (runningMax a n) with h | h
      · rw [max_eq_left h]
        nlinarith
      · rw [max_eq_right h]
        nlinarith [sq_nonneg (runningMax a n - a (n + 1))]
  nlinarith [inv n, sq_nonneg (2 * a n - runningMax a n)]

section Discrete

variable {𝒢 : Filtration ℕ m} {f : ℕ → Ω → ℝ}

lemma stronglyMeasurable_runningMax {a : ℕ → Ω → ℝ} (ha : StronglyAdapted 𝒢 a) (k : ℕ) :
    StronglyMeasurable[𝒢 k] fun ω => runningMax (fun j => a j ω) k := by
  induction k with
  | zero => exact ha 0
  | succ k ih =>
    have h1 : StronglyMeasurable[𝒢 (k + 1)] fun ω => runningMax (fun j => a j ω) k :=
      ih.mono (𝒢.mono (Nat.le_succ k))
    have h2 : StronglyMeasurable[𝒢 (k + 1)] (a (k + 1)) := ha (k + 1)
    exact (Measurable.max h1.measurable h2.measurable).stronglyMeasurable

lemma memLp_runningMax {a : ℕ → Ω → ℝ} (ha : StronglyAdapted 𝒢 a) (hnn : ∀ k ω, 0 ≤ a k ω)
    (hL : ∀ k, MemLp (a k) 2 P) (k : ℕ) : MemLp (fun ω => runningMax (fun j => a j ω) k) 2 P := by
  induction k with
  | zero => exact hL 0
  | succ k ih =>
    refine (ih.add (hL (k + 1))).mono
      ((stronglyMeasurable_runningMax ha (k + 1)).mono (𝒢.le _)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h1 := runningMax_nonneg (a := fun j => a j ω) (fun j => hnn j ω) k
    have h2 := hnn (k + 1) ω
    change ‖max (runningMax (fun j => a j ω) k) (a (k + 1) ω)‖ ≤
      ‖runningMax (fun j => a j ω) k + a (k + 1) ω‖
    rw [Real.norm_of_nonneg (le_max_of_le_left h1), Real.norm_of_nonneg (add_nonneg h1 h2)]
    exact max_le (by linarith) (by linarith)

/-- The absolute value of a martingale satisfies `|f_k| ≤ E[|f_j| | F_k]`. -/
lemma Martingale.abs_le_condExp (hf : Martingale f 𝒢 P) {k j : ℕ} (hkj : k ≤ j) :
    (fun ω => |f k ω|) ≤ᵐ[P] P[fun ω => |f j ω| | 𝒢 k] := by
  filter_upwards [hf.2 k j hkj, abs_condExp_ae_le_condExp_abs (μ := P) (m := 𝒢 k) (f := f j)]
    with ω h1 h2
  rw [← h1]
  exact h2

/-- **Doob's `L²` inequality in discrete time** for an `L²` martingale. -/
theorem integral_runningMax_sq_le [IsProbabilityMeasure P] (hf : Martingale f 𝒢 P) (hL : ∀ k, MemLp (f k) 2 P) (n : ℕ) :
    ∫ ω, runningMax (fun k => |f k ω|) n ^ 2 ∂P ≤ 4 * ∫ ω, f n ω ^ 2 ∂P := by
  let a : ℕ → Ω → ℝ := fun k ω => |f k ω|
  have ha : StronglyAdapted 𝒢 a := fun k => (hf.1 k).norm
  have hLa : ∀ k, MemLp (a k) 2 P := fun k => (hL k).norm
  have hnn : ∀ k ω, 0 ≤ a k ω := fun k ω => abs_nonneg _
  let S : ℕ → Ω → ℝ := fun k ω => runningMax (fun j => a j ω) k
  have hLS : ∀ k, MemLp (S k) 2 P := memLp_runningMax ha hnn hLa
  have hSm : ∀ k, StronglyMeasurable[𝒢 k] (S k) := stronglyMeasurable_runningMax ha
  have hprod : ∀ k j, Integrable (fun ω => S k ω * a j ω) P := fun k j =>
    (hLS k).integrable_mul (hLa j)
  have hdrift : ∀ k, 0 ≤ ∫ ω, S k ω * (a (k + 1) ω - a k ω) ∂P := by
    intro k
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (hSm k) (hprod k (k + 1))
      ((hLa (k + 1)).integrable one_le_two)
    have h1 : ∫ ω, S k ω * a (k + 1) ω ∂P = ∫ ω, S k ω * (P[a (k + 1) | 𝒢 k]) ω ∂P := by
      rw [← integral_condExp (𝒢.le k) (f := fun ω => S k ω * a (k + 1) ω)]
      exact integral_congr_ae hpull
    have hmono : ∫ ω, S k ω * a k ω ∂P ≤ ∫ ω, S k ω * (P[a (k + 1) | 𝒢 k]) ω ∂P := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) ?_ ?_
      · exact mul_nonneg (runningMax_nonneg (fun j => hnn j ω) k) (hnn k ω)
      · refine (integrable_condExp (m := 𝒢 k) (μ := P)
          (f := fun ω => S k ω * a (k + 1) ω)).congr ?_
        exact hpull
      · filter_upwards [Martingale.abs_le_condExp hf (Nat.le_succ k)] with ω hω
        exact mul_le_mul_of_nonneg_left hω (runningMax_nonneg (fun j => hnn j ω) k)
    have hsub : ∫ ω, S k ω * (a (k + 1) ω - a k ω) ∂P =
        ∫ ω, S k ω * a (k + 1) ω ∂P - ∫ ω, S k ω * a k ω ∂P := by
      rw [← integral_sub (hprod k (k + 1)) (hprod k k)]
      simp only [mul_sub]
    rw [hsub, h1]
    linarith
  have hdrifti : ∀ k, Integrable (fun ω => S k ω * (a (k + 1) ω - a k ω)) P := fun k => by
    simp only [mul_sub]
    exact (hprod k (k + 1)).sub (hprod k k)
  have hsq : ∀ k, Integrable (fun ω => a k ω ^ 2) P := fun k => (hLa k).integrable_sq
  have hSsq : Integrable (fun ω => S n ω ^ 2) P := (hLS n).integrable_sq
  have hsum : Integrable (fun ω => ∑ k ∈ Finset.range n, S k ω * (a (k + 1) ω - a k ω)) P :=
    integrable_finsetSum _ fun k _ => hdrifti k
  have hmain : ∫ ω, S n ω ^ 2 ∂P ≤
      ∫ ω, (4 * a n ω ^ 2 - 4 * ∑ k ∈ Finset.range n, S k ω * (a (k + 1) ω - a k ω)) ∂P :=
    integral_mono hSsq (((hsq n).const_mul 4).sub (hsum.const_mul 4)) fun ω =>
      runningMax_sq_le (fun j => a j ω) n
  rw [integral_sub ((hsq n).const_mul 4) (hsum.const_mul 4), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => hdrifti k] at hmain
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, ∫ ω, S k ω * (a (k + 1) ω - a k ω) ∂P :=
    Finset.sum_nonneg fun k _ => hdrift k
  have hasq : ∫ ω, a n ω ^ 2 ∂P = ∫ ω, f n ω ^ 2 ∂P := by simp [a]
  change ∫ ω, S n ω ^ 2 ∂P ≤ _
  rw [← hasq]
  linarith

end Discrete

/-- Every `t ≤ T` is a limit of points `k_n T / 2^n` of the dyadic grids of `[0, T]`, with `k_n ≤ 2^n`. -/
lemma exists_dyadic_grid_tendsto {t T : ℝ≥0} (ht : t ≤ T) :
    ∃ k : ℕ → ℕ, (∀ n, k n ≤ 2 ^ n) ∧
      Tendsto (fun n => (k n : ℝ≥0) * (T / (2 : ℝ≥0) ^ n)) atTop (𝓝 t) := by
  by_cases hT : T = 0
  · subst hT
    have : t = 0 := le_antisymm ht bot_le
    subst this
    exact ⟨fun _ => 0, fun n => Nat.zero_le _, by simp⟩
  have hTpos : 0 < T := pos_iff_ne_zero.mpr hT
  refine ⟨fun n => ⌊t * (2 : ℝ≥0) ^ n / T⌋₊, fun n => ?_, ?_⟩
  · have hle : t * (2 : ℝ≥0) ^ n / T ≤ (2 : ℝ≥0) ^ n := by
      rw [div_le_iff₀ hTpos, mul_comm]
      gcongr
    have hc : ((2 : ℝ≥0) ^ n) = ((2 ^ n : ℕ) : ℝ≥0) := by push_cast; rfl
    calc ⌊t * (2 : ℝ≥0) ^ n / T⌋₊ ≤ ⌊(2 : ℝ≥0) ^ n⌋₊ := Nat.floor_le_floor hle
      _ = 2 ^ n := by rw [hc]; exact Nat.floor_natCast _
  · have hlim : Tendsto (fun n : ℕ => T / (2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ≥0)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one bot_le (by norm_num [← NNReal.coe_lt_coe])
      have h2 := h1.const_mul T
      simpa [div_eq_mul_inv, inv_pow] using h2
    rw [NNReal.tendsto_coe.symm]
    have hup : ∀ n : ℕ, ((⌊t * (2 : ℝ≥0) ^ n / T⌋₊ : ℝ≥0) * (T / (2 : ℝ≥0) ^ n) : ℝ≥0) ≤ t := by
      intro n
      have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
      calc (⌊t * (2 : ℝ≥0) ^ n / T⌋₊ : ℝ≥0) * (T / (2 : ℝ≥0) ^ n)
          ≤ (t * (2 : ℝ≥0) ^ n / T) * (T / (2 : ℝ≥0) ^ n) := by
            gcongr
            exact Nat.floor_le bot_le
        _ = t := by field_simp
    have hlow : ∀ n : ℕ, t ≤ ((⌊t * (2 : ℝ≥0) ^ n / T⌋₊ : ℝ≥0) * (T / (2 : ℝ≥0) ^ n) : ℝ≥0) +
        T / (2 : ℝ≥0) ^ n := by
      intro n
      have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
      have h := (Nat.lt_floor_add_one (t * (2 : ℝ≥0) ^ n / T)).le
      calc t = (t * (2 : ℝ≥0) ^ n / T) * (T / (2 : ℝ≥0) ^ n) := by field_simp
        _ ≤ ((⌊t * (2 : ℝ≥0) ^ n / T⌋₊ : ℝ≥0) + 1) * (T / (2 : ℝ≥0) ^ n) := by gcongr
        _ = _ := by ring
    have hreal : Tendsto (fun n : ℕ => ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.mpr hlim
    have hl2 : Tendsto (fun n : ℕ => (t : ℝ) - ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.sub hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl2 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have := hlow n
      have h' : (t : ℝ) ≤ (((⌊t * (2 : ℝ≥0) ^ n / T⌋₊ : ℝ≥0) * (T / (2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ) +
          ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by exact_mod_cast this
      simp only [tsub_le_iff_right]
      linarith
    · exact_mod_cast hup n

section Continuous

variable {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

/-- The supremum of `M_t²` over `[0, T]` for continuous paths. -/
noncomputable def iSupSq (M : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Iic T, ENNReal.ofReal (M t ω ^ 2)

lemma ofReal_sq_le_iSupSq (M : ℝ≥0 → Ω → ℝ) {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ENNReal.ofReal (M t ω ^ 2) ≤ iSupSq M T ω :=
  le_iSup₂_of_le t ht le_rfl

/-- The filtration along the grid of mesh `h`. -/
private def gridFiltration (𝓕 : Filtration ℝ≥0 m) (h : ℝ≥0) : Filtration ℕ m where
  seq k := 𝓕 ((k : ℝ≥0) * h)
  mono' := fun i j hij => 𝓕.mono (by gcongr)
  le' := fun k => 𝓕.le _

private lemma martingale_grid (hM : Martingale M 𝓕 P) (h : ℝ≥0) :
    Martingale (fun (k : ℕ) ω => M ((k : ℝ≥0) * h) ω) (gridFiltration 𝓕 h) P :=
  ⟨fun k => hM.1 _, fun i j hij => hM.2 _ _ (by gcongr)⟩

/-- `sup_{t ≤ T} M_t²` is measurable for an adapted process with continuous paths, as a countable supremum. -/
theorem measurable_iSupSq (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous fun t => M t ω) (T : ℝ≥0) :
    Measurable (iSupSq M T) := by
  have hmeas (t : ℝ≥0) : Measurable fun ω => ENNReal.ofReal (M t ω ^ 2) :=
    (((ha t).mono (𝓕.le t)).measurable.pow_const 2).ennreal_ofReal
  have heq : iSupSq M T = fun ω => ⨆ (n : ℕ) (k : Fin (2 ^ n + 1)),
      ENNReal.ofReal (M (((k : ℕ) : ℝ≥0) * (T / (2 : ℝ≥0) ^ n)) ω ^ 2) := by
    funext ω
    apply le_antisymm
    · refine iSup₂_le fun t ht => ?_
      obtain ⟨k, hk, hlim⟩ := exists_dyadic_grid_tendsto (show t ≤ T from ht)
      have hl : Tendsto (fun n => ENNReal.ofReal (M ((k n : ℝ≥0) * (T / (2 : ℝ≥0) ^ n)) ω ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (M t ω ^ 2))) :=
        ENNReal.continuous_ofReal.tendsto _ |>.comp
          (((hc ω).tendsto t |>.comp hlim).pow 2)
      refine le_of_tendsto' hl fun n => ?_
      exact le_iSup₂_of_le n ⟨k n, Nat.lt_succ_of_le (hk n)⟩ le_rfl
    · refine iSup₂_le fun n k => ?_
      apply ofReal_sq_le_iSupSq
      have hk : ((k : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by
        have := Nat.le_of_lt_succ k.2
        exact_mod_cast this
      have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
      calc ((k : ℕ) : ℝ≥0) * (T / (2 : ℝ≥0) ^ n) ≤ (2 : ℝ≥0) ^ n * (T / (2 : ℝ≥0) ^ n) := by gcongr
        _ = T := by field_simp
  rw [heq]
  exact Measurable.iSup fun n => Measurable.iSup fun k => hmeas _

/-- **Doob's `L²` inequality in continuous time**: `E[sup_{t ≤ T} M_t²] ≤ 4 E[M_T²]` for an `L²` martingale with
continuous paths. Proof: the discrete inequality on the dyadic grids of `[0, T]`, path continuity and Fatou. -/
theorem lintegral_iSupSq_le [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun t => M t ω)
    (hL : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) :
    ∫⁻ ω, iSupSq M T ω ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (M T ω ^ 2) ∂P := by
  let h : ℕ → ℝ≥0 := fun n => T / (2 : ℝ≥0) ^ n
  let a : ℕ → ℕ → Ω → ℝ := fun n k ω => M ((k : ℝ≥0) * h n) ω
  let S : ℕ → Ω → ℝ := fun n ω => runningMax (fun k => |a n k ω|) (2 ^ n)
  have hmart (n : ℕ) : Martingale (a n) (gridFiltration 𝓕 (h n)) P := martingale_grid hM (h n)
  have hLa (n k : ℕ) : MemLp (a n k) 2 P := hL _
  have hend (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0) * h n = T := by
    have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
    simp only [h]
    push_cast
    field_simp
  have hSm (n : ℕ) : Measurable (S n) :=
    ((stronglyMeasurable_runningMax (𝒢 := gridFiltration 𝓕 (h n))
      (a := fun k ω => |a n k ω|) (fun k => ((hmart n).1 k).norm) (2 ^ n)).mono
      ((gridFiltration 𝓕 (h n)).le _)).measurable
  have hLS (n : ℕ) : MemLp (S n) 2 P :=
    memLp_runningMax (𝒢 := gridFiltration 𝓕 (h n)) (a := fun k ω => |a n k ω|)
      (fun k => ((hmart n).1 k).norm) (fun _ _ => abs_nonneg _) (fun k => (hLa n k).norm) (2 ^ n)
  have hpt (ω : Ω) : iSupSq M T ω ≤ liminf (fun n => ENNReal.ofReal (S n ω ^ 2)) atTop := by
    refine iSup₂_le fun t ht => ?_
    obtain ⟨k, hk, hlim⟩ := exists_dyadic_grid_tendsto (show t ≤ T from ht)
    have hl : Tendsto (fun n => ENNReal.ofReal (M ((k n : ℝ≥0) * h n) ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (M t ω ^ 2))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp (((hc ω).tendsto t |>.comp hlim).pow 2)
    rw [← hl.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |a n (k n) ω| ≤ S n ω :=
      le_runningMax (fun j => |a n j ω|) (hk n)
    calc M ((k n : ℝ≥0) * h n) ω ^ 2 = |a n (k n) ω| ^ 2 := (sq_abs _).symm
      _ ≤ S n ω ^ 2 := by gcongr
  have hbound (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (S n ω ^ 2) ∂P ≤
      4 * ∫⁻ ω, ENNReal.ofReal (M T ω ^ 2) ∂P := by
    have hd := integral_runningMax_sq_le (hmart n) (hLa n) (2 ^ n)
    have hat : a n (2 ^ n) = M T := by
      funext ω
      simp only [a]
      rw [hend n]
    rw [hat] at hd
    rw [← ofReal_integral_eq_lintegral_ofReal (hLS n).integrable_sq
        (Eventually.of_forall fun ω => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hL T).integrable_sq
        (Eventually.of_forall fun ω => sq_nonneg _)]
    calc ENNReal.ofReal (∫ ω, S n ω ^ 2 ∂P) ≤ ENNReal.ofReal (4 * ∫ ω, M T ω ^ 2 ∂P) :=
          ENNReal.ofReal_le_ofReal hd
      _ = 4 * ENNReal.ofReal (∫ ω, M T ω ^ 2 ∂P) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num
  calc ∫⁻ ω, iSupSq M T ω ∂P
      ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (S n ω ^ 2)) atTop ∂P := lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (S n ω ^ 2) ∂P) atTop :=
        lintegral_liminf_le fun n => ((hSm n).pow_const 2).ennreal_ofReal
    _ ≤ 4 * ∫⁻ ω, ENNReal.ofReal (M T ω ^ 2) ∂P := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbound n)

/-- The maximal inequality derived from Doob's: `P[sup_{t ≤ T} |M_t| ≥ a] ≤ E[M_T²] · 4 / a²`, for `a > 0` (used with
Borel–Cantelli in the construction of additive functionals). -/
theorem measure_iSupSq_ge_le [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun t => M t ω)
    (hL : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) :
    P {ω | a ≤ iSupSq M T ω} ≤ 4 * (∫⁻ ω, ENNReal.ofReal (M T ω ^ 2) ∂P) / a :=
  (meas_ge_le_lintegral_div (measurable_iSupSq hM.1 hc T).aemeasurable ha0 hatop).trans
    (ENNReal.div_le_div_right (lintegral_iSupSq_le hM hc hL T) a)

end Continuous

end ParameterizedWalk
