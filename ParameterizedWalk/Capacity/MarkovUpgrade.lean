import ParameterizedWalk.Domain.GaussianDensity
import ParameterizedWalk.Frozen.IsRevuzPCAF
import ParameterizedWalk.Frozen.HasFullSupport
import BouRabeeGwynne.BrownianExitRestart
import ParameterizedWalk.Capacity.Basic

/-!
# From Lebesgue-almost every starting point to every starting point (Remark 1.5; packet PW2-C1)

Remark 1.5 of the revised paper (PDF p. 4): "`A` is almost surely strictly increasing on `[0, τ_D)` for quasi-every
starting point, hence for every starting point by the Markov property at positive rational times and the absolute
continuity of the killed Brownian transition law."

Sets of zero capacity are Lebesgue-null (`volume_le_brownianCapacity`), so it suffices to start from Lebesgue-almost
every point:

* `map_add_eval_absolutelyContinuous`: the law of `x + W_t` (`t > 0`) is absolutely continuous;
* `ae_startAt_notMem`: `B_s` avoids a fixed Lebesgue-null set, almost surely, for `s > 0`;
* **`hasFullSupport_of_ae`**: if, for Lebesgue-a.e. `y ∈ D`, `P_y`-a.s. `A_t > 0` for all `t > 0`, then this holds for
  every `y ∈ D` (`HasFullSupport D A`), for every `A` with `IsRevuzPCAF D µ A`.

Proof of the last: for `s = 1/(n+1)`, the strong Markov property at the constant time `s`
(`lintegral_mul_shift_startAt`) and the null set give `P_x(s < τ_D, A ∘ θ_s vanishes at a positive rational time) = 0`;
additivity of `A` before `τ_D` (`IsRevuzPCAF.pathwise`) and monotonicity give `A_t > 0` for `t > s`; `τ_D > 0` since
`x ∈ D` is open.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The Gaussian marginal `x + W_t`, `t > 0`, is absolutely continuous with respect to Lebesgue measure. -/
theorem map_add_eval_absolutelyContinuous (x : Euc d) {t : ℝ≥0} (ht : t ≠ 0) :
    (euclideanWienerLaw d).map (fun ω : BrownianPath d => x + ω t) ≪ volume := by
  rw [standardBrownianLaw_map_translated_eval (isStandardBrownianLaw_euclideanWienerLaw d) x t,
    pi_gaussianReal_eq_withDensity _ ht]
  have h1 := (withDensity_absolutelyContinuous (volume : Measure (Fin d → ℝ))
    fun v => ENNReal.ofReal (heatDensity d t (v - WithLp.ofLp x))).map
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  rwa [(PiLp.volume_preserving_toLp (Fin d)).map_eq] at h1

/-- For `s > 0`, `B_s` avoids a fixed Lebesgue-null set almost surely. -/
theorem ae_startAt_notMem {N : Set (Euc d)} (hN : volume N = 0) (x : Euc d) {s : ℝ≥0} (hs : s ≠ 0) :
    ∀ᵐ ω ∂euclideanWienerLaw d, startAt x ω s ∉ N := by
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
  set N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hm : Measurable fun ω : BrownianPath d => x + ω (2 * s) :=
    (by fun_prop : Continuous fun ω : BrownianPath d => x + ω (2 * s)).measurable
  have hmap : (euclideanWienerLaw d).map (fun ω : BrownianPath d => x + ω (2 * s)) N' = 0 :=
    map_add_eval_absolutelyContinuous x h2s hN'
  rw [Measure.map_apply hm (measurableSet_toMeasurable _ _)] at hmap
  refine measure_mono_null (fun ω hω => ?_) hmap
  exact subset_toMeasurable volume N (by simpa [startAt_apply] using hω)

theorem measurable_shiftPath_cap (s : ℝ≥0) : Measurable (shiftPath (d := d) s) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  change Measurable fun f : BrownianPath d => f (s + t)
  exact (continuous_eval_const (s + t)).measurable

/-- The event "the additive functional vanishes at one of the times `1/(k+1)`". -/
def pcafVanishesSomewhere (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Set (BrownianPath d) :=
  ⋃ k : ℕ, {f | A f (1 / ((k : ℝ≥0) + 1)) = 0}

theorem measurableSet_pcafVanishesSomewhere {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : ∀ t, Measurable fun f => A f t) : MeasurableSet (pcafVanishesSomewhere A) :=
  MeasurableSet.iUnion fun _ => (hA _) (measurableSet_singleton 0)

/-- **Remark 1.5, "hence for every starting point"**: if the additive functional is positive at all positive times for
Lebesgue-almost every starting point of `D`, then it is so for every starting point (`HasFullSupport`). -/
theorem hasFullSupport_of_ae {D : Set (Euc d)} (hD : IsOpen D) {μ : Measure (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (h : ∀ᵐ y ∂volume, y ∈ D → ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t → 0 < A (startAt y ω) t) :
    HasFullSupport D A := by
  intro x hx
  set Bad := pcafVanishesSomewhere A with hBad
  have hBadm : MeasurableSet Bad := measurableSet_pcafVanishesSomewhere hA.measurable
  set F : BrownianPath d → ℝ≥0∞ := Bad.indicator 1 with hF
  have hFm : Measurable F := measurable_one.indicator hBadm
  -- The exceptional starting points form a Lebesgue-null set.
  set N : Set (Euc d) := {y | ¬ (y ∈ D → ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t →
    0 < A (startAt y ω) t)} with hNdef
  have hN : volume N = 0 := by
    rw [ae_iff] at h
    exact h
  have hgood : ∀ y ∈ D, y ∉ N → brownianLIntegral y F = 0 := by
    intro y hy hyN
    simp only [hNdef, Set.mem_ofPred_eq, not_not] at hyN
    have hae := hyN hy
    unfold brownianLIntegral
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans (by simp)
    filter_upwards [hae] with ω hω
    rw [hF, indicator_of_notMem]
    · rfl
    · simp only [hBad, pcafVanishesSomewhere, mem_iUnion, Set.mem_ofPred_eq, not_exists]
      intro k hzero
      exact (hω _ (by positivity)).ne' hzero
  -- The Markov step at each time `s = 1/(n+1)`.
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂euclideanWienerLaw d,
      (((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) < pathExitTime D (startAt x ω)) →
        shiftPath (1 / ((n : ℝ≥0) + 1)) (startAt x ω) ∉ Bad := by
    intro n
    set s : ℝ≥0 := 1 / ((n : ℝ≥0) + 1) with hs
    have hs0 : s ≠ 0 := by rw [hs]; positivity
    set E : Set (BrownianPath d) := {ω | (s : ℝ≥0∞) < pathExitTime D (startAt x ω)} with hE
    have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ : BrownianPath d => (s : ℝ≥0∞)) :=
      isStoppingTime_const _ s
    have hms : hτ.measurableSpace = speedTwoFiltration d s := IsStoppingTime.measurableSpace_const _ _
    have hEm : MeasurableSet[speedTwoFiltration d s] E := by
      have hle := (isStoppingTime_pathExitTime hD x).measurableSet_le s
      have : E = {ω | pathExitTime D (startAt x ω) ≤ (s : ℝ≥0∞)}ᶜ := by
        ext ω; simp [hE, not_le]
      rw [this]
      exact hle.compl
    have hg : Measurable[hτ.measurableSpace] (E.indicator fun _ => (1 : ℝ≥0∞)) := by
      rw [hms]
      exact measurable_const.indicator hEm
    have hmain := lintegral_mul_shift_startAt hτ (ae_of_all _ fun _ => ENNReal.coe_ne_top) x hg hFm
    simp only [ENNReal.toNNReal_coe] at hmain
    have hrhs : ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω * brownianLIntegral (startAt x ω s) F
        ∂euclideanWienerLaw d = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans (by simp)
      filter_upwards [ae_startAt_notMem hN x hs0] with ω hω
      by_cases hωE : ω ∈ E
      · rw [indicator_of_mem hωE, one_mul]
        exact hgood _ (mem_of_lt_pathExitTime hωE) hω
      · rw [indicator_of_notMem hωE, zero_mul]
        rfl
    rw [hrhs] at hmain
    have hEm' : MeasurableSet E := (speedTwoFiltration d).le s _ hEm
    have hmeas : Measurable fun ω => E.indicator (fun _ => (1 : ℝ≥0∞)) ω *
        F (shiftPath s (startAt x ω)) :=
      (measurable_const.indicator hEm').mul (hFm.comp ((measurable_shiftPath_cap s).comp (measurable_startAt x)))
    have hzero := (lintegral_eq_zero_iff hmeas).1 hmain
    filter_upwards [hzero] with ω hω hωE
    have hω' := hω
    simp only [Pi.zero_apply] at hω'
    rw [indicator_of_mem (show ω ∈ E from hωE), one_mul] at hω'
    intro hmem
    rw [hF, indicator_of_mem hmem, Pi.one_apply] at hω'
    exact one_ne_zero hω'
  -- Assemble.
  filter_upwards [hA.pathwise x hx, ae_all_iff.2 hstep, ae_startAt_zero x] with ω hpath hsteps h0
  obtain ⟨-, hmono, -, -, hadd⟩ := hpath
  intro t ht
  have hτpos : 0 < pathExitTime D (startAt x ω) := by
    unfold pathExitTime
    exact continuousExitTime_pos_of_mem hD (by simpa [h0] using hx)
  -- choose `n` with `1/(n+1) < min(t, τ_D)`
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, 0 < m ∧ m ≤ t ∧ (m : ℝ≥0∞) ≤ pathExitTime D (startAt x ω) := by
    by_cases htop : pathExitTime D (startAt x ω) = ⊤
    · exact ⟨t, ht, le_rfl, by simp [htop]⟩
    · refine ⟨min t (pathExitTime D (startAt x ω)).toNNReal, lt_min ht ?_, min_le_left _ _, ?_⟩
      · exact ENNReal.toNNReal_pos hτpos.ne' htop
      · calc ((min t (pathExitTime D (startAt x ω)).toNNReal : ℝ≥0) : ℝ≥0∞)
            ≤ ((pathExitTime D (startAt x ω)).toNNReal : ℝ≥0∞) := by exact_mod_cast min_le_right _ _
          _ = pathExitTime D (startAt x ω) := ENNReal.coe_toNNReal htop
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < m from by exact_mod_cast hm.1)
  set s : ℝ≥0 := 1 / ((n : ℝ≥0) + 1) with hs
  have hsm : s < m := by
    rw [← NNReal.coe_lt_coe, hs]
    push_cast
    exact hn
  have hsτ : (s : ℝ≥0∞) < pathExitTime D (startAt x ω) :=
    lt_of_lt_of_le (by exact_mod_cast hsm) hm.2.2
  have hnotbad := hsteps n hsτ
  -- a time `1/(k+1) < t - s`
  have hts : (0 : ℝ) < t - s := by
    have : (s : ℝ) < t := by exact_mod_cast lt_of_lt_of_le hsm hm.2.1
    linarith
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hts
  set r : ℝ≥0 := 1 / ((k : ℝ≥0) + 1) with hr
  have hsrt : s + r ≤ t := by
    rw [← NNReal.coe_le_coe]
    push_cast [hr]
    linarith
  have hθ : A (shiftPath s (startAt x ω)) r ≠ 0 := by
    intro hzero
    exact hnotbad (mem_iUnion.2 ⟨k, hzero⟩)
  calc 0 < A (shiftPath s (startAt x ω)) r := pos_iff_ne_zero.2 hθ
    _ ≤ A (startAt x ω) s + A (shiftPath s (startAt x ω)) r := le_add_self
    _ = A (startAt x ω) (s + r) := (hadd s r hsτ).symm
    _ ≤ A (startAt x ω) t := hmono hsrt

/-- **Remark 1.5, (iv), second half**: if the additive functional is positive at all positive times for quasi-every
starting point (the exceptional set has zero Brownian 1-capacity in `D`), then for every starting point. -/
theorem hasFullSupport_of_brownianCapacity_eq_zero {D : Set (Euc d)} (hD : IsOpen D) {μ : Measure (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (h : brownianCapacity D {y | y ∈ D ∧ ¬ ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t →
      0 < A (startAt y ω) t} = 0) :
    HasFullSupport D A := by
  refine hasFullSupport_of_ae hD hA ?_
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) (volume_eq_zero_of_brownianCapacity_eq_zero h)
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hy
  exact hy

end ParameterizedWalk
