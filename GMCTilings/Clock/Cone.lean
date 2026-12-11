import GMCTilings.Clock.TimeChange
import GMCTilings.GMC.ConeInputs
import GMCTilings.GMC.BallBounds
import GMCTilings.Cone.Discharged

/-!
# The clock of the cone from every start (T4 Lemma 5.1, Proposition 5.H(b), T5 Definition 6.G, T7 Lemma 7.8.G)

`ae_isFullClock_cone`: for almost every cone field and **every** start `x`, almost surely the clock is a continuous strictly increasing bijection of `[0, ∞)`.

The inputs are the ball bounds of GST-W4 (T1 Lemma 3.1, on the cone and on the normalized field), the law of the cone under the dilation (`RadialLawInput.scaling`), and the moments of `ν_H`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- The decay condition from the ball bound. -/
theorem isLocallyDecaying_of_isBallBound {μ : Measure (Euc d)} {ℓ : ℕ} (h : ∀ R : ℕ, IsBallBound μ ((d : ℝ) - 3 / 4) ℓ R) :
    IsLocallyDecaying (3 / 4) μ := by
  intro R
  obtain ⟨C, c, hC, hc, hb⟩ := h ⌈R⌉₊
  refine ⟨C, by norm_num, by norm_num, hC, fun z hz r hr0 hr1 => ?_⟩
  have hz' : ‖z‖ ≤ (⌈R⌉₊ : ℝ) := by
    rw [mem_ball_zero_iff] at hz
    exact hz.le.trans (Nat.le_ceil R)
  rcases hr0.eq_or_lt with rfl | hr
  · simp
  · exact (hb z hz' r hr hr1.le).1

theorem isLocallyDecaying_of_mem_gmcGood {β : ℝ} {ℓ : ℕ} {f : DistRd d} (hf : f ∈ gmcGood (d := d) β ((d : ℝ) - 3 / 4) ℓ) :
    IsLocallyDecaying (3 / 4) (gmc β f : Measure (Euc d)) :=
  isLocallyDecaying_of_isBallBound hf.2

/-- The decay condition for the normalized field, in the range (1.1). -/
theorem ae_isLocallyDecaying_normLGF {γ : ℝ} (hγ : InRange d γ) :
    ∀ᵐ f ∂normLGFLaw d, IsLocallyDecaying (3 / 4) (gmc (alpha d γ) f : Measure (Euc d)) := by
  have hd := hγ.three_le
  have hn : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec d (by omega)).2.1
  filter_upwards [IsNormalizedLGF.ae_isBallBound hd hn hγ.alpha_sq_mul_lt] with f hf
  refine isLocallyDecaying_of_isBallBound (ℓ := 2 * d + 1) fun R => ?_
  exact (hf R).mono_exponent (by linarith)

theorem InRange.alpha_sq_lt_one {γ : ℝ} (hγ : InRange d γ) : alpha d γ ^ 2 < 1 := by
  have h0 := hγ.alpha_pos
  have h1 := hγ.alpha_lt_gamma
  have h2 := hγ.lt_quarter
  nlinarith

theorem InRange.alpha_sq_add_two_lt {γ : ℝ} (hγ : InRange d γ) : alpha d γ ^ 2 + 2 < d := by
  have := hγ.alpha_sq_lt_one
  have := hγ.three_le_real
  linarith

section Cone

variable {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)

include hγ H

/-- On the cone, the GMC of parameter `α` is good. -/
theorem ae_mem_gmcGood_alpha : ∀ᵐ ω ∂P, h ω ∈ gmcGood (d := d) (alpha d γ) ((d : ℝ) - 3 / 4) (2 * d + 1) := by
  filter_upwards [ae_mem_gmcGood_gamma_alpha hγ H] with ω hω
  exact hω.2

/-- **The clock of the cone from every start.** -/
theorem ae_isFullClock_cone :
    ∀ᵐ ω ∂P, ∀ x : Euc d, ∀ᵐ w ∂euclideanWienerLaw d,
      ClockExists (gmc (alpha d γ) (h ω)) (pathFrom x w) ∧ IsFullClock (clock (gmc (alpha d γ) (h ω)) (pathFrom x w)) := by
  have hd := hγ.three_le
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hδ : (0 : ℝ) < 3 / 4 := by norm_num
  have hgood := ae_mem_gmcGood_alpha hγ H
  have hgmc : ∀ᵐ ω ∂P, IsGMCLimit (alpha d γ) (h ω) (gmc (alpha d γ) (h ω)) := by
    filter_upwards [hgood] with ω hω
    exact gmc_isGMCLimit hω.1
  have hdec : ∀ᵐ ω ∂P, IsLocallyDecaying (3 / 4) (gmc (alpha d γ) (h ω) : Measure (Euc d)) := by
    filter_upwards [hgood] with ω hω
    exact isLocallyDecaying_of_mem_gmcGood hω
  have hpos := ae_cone_clock_pos hd hγ.alpha_sq_add_two_lt hγ.alpha_sq_lt_one hδ (ae_isLocallyDecaying_normLGF hγ) H hgmc hdec
  obtain ⟨r, hrm, hr0, -, hmove, hlaw⟩ := (Cone.radialLawInput).scaling d γ hγ Ω _ P inferInstance h H (1 / alpha d γ)
  have hdich := ae_totalLocal_eq_zero_or_top hd2 hγ.alpha_pos.ne' hγ.alpha_identity hδ H.measurable hgmc hdec hr0 hmove hlaw
  filter_upwards [hgmc, hdec, hpos, hdich] with ω hg hdc hp hdi
  have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := hg.1
  have hex : ∀ x : Euc d, ∀ᵐ w ∂euclideanWienerLaw d, ClockExists (gmc (alpha d γ) (h ω)) (pathFrom x w) :=
    fun x => ae_clockExists hd2 hδ hdc x
  have hstrict := strictMono_clock_of_ae_refLaw hex hp
  have hdiv0 : ∀ᵐ w ∂euclideanWienerLaw d, Tendsto (clock (gmc (alpha d γ) (h ω)) (pathFrom 0 w)) atTop atTop := by
    filter_upwards [hdi, hex 0, hstrict 0] with w h1 h2 h3
    rw [pathFrom_zero] at h2 h3 ⊢
    rw [totalLocal_eq hg h2] at h1
    have hpos1 : 0 < clock (gmc (alpha d γ) (h ω)) w ((1 : ℕ) : ℝ≥0) := by
      have h4 := h3 (by simp : (0 : ℝ≥0) < ((1 : ℕ) : ℝ≥0))
      rwa [h2.clock_zero] at h4
    have hne : (⨆ n : ℕ, ENNReal.ofReal (clock (gmc (alpha d γ) (h ω)) w (n : ℝ≥0))) ≠ 0 := by
      intro h0
      have h5 : ENNReal.ofReal (clock (gmc (alpha d γ) (h ω)) w ((1 : ℕ) : ℝ≥0)) ≤ 0 := by
        rw [← h0]
        exact le_iSup (fun n : ℕ => ENNReal.ofReal (clock (gmc (alpha d γ) (h ω)) w (n : ℝ≥0))) 1
      rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h5
      have : (0 : ℝ) < clock (gmc (alpha d γ) (h ω)) w ((1 : ℕ) : ℝ≥0) := by exact_mod_cast hpos1
      linarith
    have htop := h1.resolve_left hne
    refine tendsto_atTop_atTop.2 fun b => ?_
    have hlt : ENNReal.ofReal b < ⨆ n : ℕ, ENNReal.ofReal (clock (gmc (alpha d γ) (h ω)) w (n : ℝ≥0)) := by
      rw [htop]
      exact ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
    refine ⟨(n : ℝ≥0), fun a ha => ?_⟩
    have h6 : b < clock (gmc (alpha d γ) (h ω)) w (n : ℝ≥0) := by
      have h7 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.coe_nonneg).1 hn
      exact_mod_cast h7
    exact h6.le.trans (h2.monotone ha)
  have hdiv := tendsto_clock_of_ae_zero hex hdiv0
  intro x
  filter_upwards [hex x, hstrict x, hdiv x, ae_startAt_zero x] with w h1 h2 h3 _
  exact ⟨h1, ⟨h1.clock_zero, h1.continuous, h2, h3⟩⟩

end Cone

end GMCTilings
