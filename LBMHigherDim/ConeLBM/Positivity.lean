import LBMHigherDim.ConeLBM.Good
import LBMHigherDim.Spectral.Basic
import GMCTilings.GMC.Moll

/-!
# Positivity of the clock by local domination (blueprint L6, Proposition L6.8(c); a simpler route than Lemma L6.7)

* `pcafClock_eq_zero_of_away`: if `ν` is carried by `K` and the path stays at distance `≥ δ > 0` from `K` up to time `t`,
  then `F^ν_t = 0` (the mollified densities vanish along the path once the mollifier radius is `≤ δ`), for every path.
* `pcafClock_pos_of_dominates`: if `c µ|_{B̄(y,r)} ≤ ν` (`0 < c < ∞`, `r > 0`) and the path starts at `y` with `F^µ` positive
  at every positive time, then `F^ν` is positive at every positive time. Deterministic, every path.

Use for Proposition L6.8(c) (`ConeIncreaseInput`): off `0` the cone measure is `φ µ_h` with `φ` continuous and positive on
`ℝ^d ∖ {0}` (Lemma L6.6(c)), so it dominates `c µ_h|_{B̄(y,|y|/2)}` for every `y ≠ 0`, and `F^{µ_h}` increases strictly from every
start (Theorem 5.12 (B3), `ae_strictMono_pcafClock`); hence positivity for every start `y ≠ 0`, a `refLaw`-full set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **The clock does not see mass away from the path**: if `ν(Kᶜ) = 0` and `|w − ω_s| ≥ δ > 0` for all `w ∈ K`, `s ≤ t`,
then `F^ν_t(ω) = 0`. -/
theorem pcafClock_eq_zero_of_away {ν : Measure (Euc d)} {K : Set (Euc d)} (hK : ν Kᶜ = 0) {ω : BrownianPath d}
    {t : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (h : ∀ s ≤ t, ∀ w ∈ K, δ ≤ ‖w - ω s‖) : pcafClock ν ω t = 0 := by
  have hev : ∀ᶠ k : ℕ in atTop, ((1 : ℝ) / 2) ^ k ≤ δ := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    exact this.eventually (ge_mem_nhds hδ)
  have hzero : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (GMCTilings.clockApprox ν ((1 / 2) ^ k) ω t) = 0 := by
    filter_upwards [hev] with k hk
    have hk0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have hint : ∀ u ∈ Set.uIcc (0 : ℝ) t, ∫ w, GMCTilings.mollTest ((1 / 2) ^ k) (ω u.toNNReal) w ∂ν = 0 := by
      intro u hu
      have hu' : u.toNNReal ≤ t := by
        rw [Set.uIcc_of_le (by positivity)] at hu
        exact Real.toNNReal_le_iff_le_coe.2 hu.2
      refine integral_eq_zero_of_ae ?_
      have hKae : ∀ᵐ w ∂ν, w ∈ K := by rw [ae_iff]; exact hK
      filter_upwards [hKae] with w hw
      exact GMCTilings.mollTest_eq_zero hk0 (hk.trans (h _ hu' w hw))
    have : GMCTilings.clockApprox ν ((1 / 2) ^ k) ω t = 0 := by
      unfold GMCTilings.clockApprox
      rw [intervalIntegral.integral_congr hint]
      simp
    rw [this, ENNReal.ofReal_zero]
  unfold pcafClock
  rw [Filter.limsup_congr hzero, limsup_const]

/-- **Positivity by local domination** (every path): if `c µ|_{B̄(y,r)} ≤ ν` with `0 < c < ∞`, `r > 0`, `ω_0 = y`, and `F^µ`
is positive at every time `1/(n+1)`, then so is `F^ν`. -/
theorem pcafClock_pos_of_dominates {μ ν : Measure (Euc d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {y : Euc d} {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hdom : c • μ.restrict (closedBall y r) ≤ ν) {ω : BrownianPath d} (hω0 : ω 0 = y)
    (hpos : ∀ n : ℕ, pcafClock μ ω (1 / ((n : ℝ≥0) + 1)) ≠ 0) (n : ℕ) :
    pcafClock ν ω (1 / ((n : ℝ≥0) + 1)) ≠ 0 := by
  set t : ℝ≥0 := 1 / ((n : ℝ≥0) + 1) with ht
  have ht0 : 0 < t := by positivity
  -- the path stays in `B(y, r/2)` up to a positive time `s₀ ≤ t`
  have hcont : ContinuousAt ω 0 := ω.continuous.continuousAt
  obtain ⟨s₁, hs₁, hball⟩ : ∃ s₁ : ℝ≥0, 0 < s₁ ∧ ∀ s ≤ s₁, dist (ω s) y < r / 2 := by
    have := Metric.continuousAt_iff.1 hcont (r / 2) (by positivity)
    obtain ⟨ε, hε, hεb⟩ := this
    refine ⟨(ε / 2).toNNReal, Real.toNNReal_pos.2 (by positivity), fun s hs => ?_⟩
    rw [← hω0]
    refine hεb ?_
    have : (s : ℝ) ≤ ε / 2 := by
      have := NNReal.coe_le_coe.2 hs
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
    linarith
  set s₀ : ℝ≥0 := min s₁ t with hs₀
  have hs₀pos : 0 < s₀ := lt_min hs₁ ht0
  have hs₀t : s₀ ≤ t := min_le_right _ _
  -- the far part does not contribute up to `s₀`
  have hfar : pcafClock (μ.restrict (closedBall y r)ᶜ) ω s₀ = 0 := by
    refine pcafClock_eq_zero_of_away (K := (closedBall y r)ᶜ) ?_ (δ := r / 2) (by positivity) ?_
    · rw [compl_compl, Measure.restrict_apply measurableSet_closedBall, inter_compl_self, measure_empty]
    · intro s hs w hw
      have h1 : r < dist w y := by simpa using hw
      have h2 : dist (ω s) y < r / 2 := hball s (hs.trans (min_le_left _ _))
      have h3 : dist w y ≤ dist w (ω s) + dist (ω s) y := dist_triangle _ _ _
      rw [← dist_eq_norm]
      linarith
  -- `F^µ_{s₀} > 0`
  have hμpos : 0 < pcafClock μ ω s₀ := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs₀pos
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hpos m)) (PCAF.monotone_pcafClock _ hm.le)
  have hsplit := pcafClock_add_le (μ.restrict (closedBall y r)) (μ.restrict (closedBall y r)ᶜ) ω s₀
  rw [Measure.restrict_add_restrict_compl measurableSet_closedBall, hfar, add_zero] at hsplit
  have hnear : 0 < pcafClock (μ.restrict (closedBall y r)) ω s₀ := lt_of_lt_of_le hμpos hsplit
  have hν : c * pcafClock (μ.restrict (closedBall y r)) ω s₀ ≤ pcafClock ν ω s₀ := by
    rw [← pcafClock_smul hct]
    exact pcafClock_mono_measure hdom ω s₀
  have hνpos : 0 < pcafClock ν ω s₀ :=
    lt_of_lt_of_le (ENNReal.mul_pos hc0 hnear.ne') hν
  exact (lt_of_lt_of_le hνpos (PCAF.monotone_pcafClock _ hs₀t)).ne'

end LBMHigherDim
