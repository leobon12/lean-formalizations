import PositiveQMetric.S09.Inputs
import PositiveQMetric.S07.SourceEnvelopes
import PositiveQMetric.Prelim.E21PolynomialOscillationPairs
import PositiveQMetric.Prelim.E21SharpMoment
import PositiveQMetric.Prelim.E21FixedOscillationMoment

/-!
# §9 inputs discharged by the landed producers (PR-SV-09, bridged)

* **(7.3), SV-07.5** (`f61943b51`): `s08EnvelopeRatiosInput_sharp` proves
  `S08EnvelopeRatiosInput B C (1 - ξQ) η` for the literal §7 envelopes of the sharp
  model (`C = crossingEnvelope c (1-ξQ-η)`, `B = combinedEnvelope A C`) from §7's
  `sharp_reference_envelope_ratios`; its oscillation input is closed by E-21
  (`sharp_field_polynomial_oscillation_pairs`). What remains are §7's own §4 inputs
  `S04WeightedErasureInput` (SV-04.6, Lemma 4.3) and `S04AnnularQuantileRateInput`
  (SV-04.9, Proposition 4.4).
* **Lemma 2.5(1), SV-02.6 / E-21** (`ce0513a2e`): `s02DepthSupMomentInput_sharp` proves
  `S02DepthSupMomentInput` for the literal maximum over depths `j ≤ min(m, N)` of the compact
  suprema of the sharp fields (`sharp_field_exp_sup_abs`).
* **Lemma 2.5, fixed enlargement, SV-02.6 / E-21**: `sharp_coarse_osc_exp_moment` gives the
  SV-09.15 conclusion for the sharp field at depth `K` directly
  (`sharp_field_fixed_oscillation_exp_moment`), in the form `∫ e^{uG_K} ≤ H₀ e^{H₀√K}` used by
  `fineVarianceInput_of_block_structure`. The intermediate single-buffer tail
  `S02BufferOscTailInput` is therefore no longer needed.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PositiveQMetric

open HigherDimLFPP

/-! ### (7.3) from §7 -/

/-- `(2⁻¹)^n = 2^{-n}`. -/
theorem inv_two_pow_eq_rpow_neg (n : ℕ) : ((2 : ℝ)⁻¹) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- **(7.3) for the literal sharp-model envelopes**, from §7 (`sharp_reference_envelope_ratios`)
with its oscillation input closed by E-21. Remaining inputs: §4's `S04WeightedErasureInput` and
`S04AnnularQuantileRateInput`. -/
theorem s08EnvelopeRatiosInput_sharp {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : HigherDimLQGMetric.DGZ.IsDyadicRealization K.1 P W H)
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R) (hη : 0 < η)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P H ξ R (1-ξ*Q) p0) :
    S08EnvelopeRatiosInput
      (combinedEnvelope (referencePointMoment P ξ p H)
        (crossingEnvelope (fun n => LQGMetric.lowerQuantile
          (P.map (fun ω => S07.shellCrossing ξ R (H n · ω))) p0) (1-ξ*Q-η)))
      (crossingEnvelope (fun n => LQGMetric.lowerQuantile
          (P.map (fun ω => S07.shellCrossing ξ R (H n · ω))) p0) (1-ξ*Q-η))
      (1 - ξ*Q) η := by
  have hOsc : E21PolynomialOscillationInput P H :=
    sharp_field_polynomial_oscillation_pairs K.2 hH.whiteNoise
      (fun m => by rw [← inv_two_pow_eq_rpow_neg]; exact hH.band m)
  intro δ hδ
  obtain ⟨Kr, hKr, h⟩ := sharp_reference_envelope_ratios (p := p) K (Nat.pos_of_ne_zero
    (NeZero.ne d)) hH hRK hOsc hErase hξ hR hη hδ hp0 hp1 hθ1 hpSmall hθ hRate
  refine ⟨Kr, lt_of_lt_of_le zero_lt_one hKr, fun n k hkn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h (n - k) k
  rw [Nat.sub_add_cancel hkn] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Lemma 2.5(1): deterministic-depth supremum moments (SV-09.4) -/

/-- The literal `T_{N,m} = max_{0 ≤ j ≤ min(m,N)} sup_{box x₀ R} |H_j|` of SV-09.4. -/
def depthSupMax {d : ℕ} {Ω : Type*} (H : ℕ → Space d → Ω → ℝ) (x₀ : Space d) (R : ℝ)
    (N m : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (min m N + 1)).sup' Finset.nonempty_range_add_one
    (fun j => ⨆ z : Osc.box x₀ R, |H j z ω|)

/-- `exp(q max) ≤ Σ exp(q ·)` over a finite nonempty index set. -/
theorem exp_mul_sup'_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) {q : ℝ}
    (_hq : 0 ≤ q) : Real.exp (q * s.sup' hs f) ≤ ∑ i ∈ s, Real.exp (q * f i) := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]
  exact Finset.single_le_sum (f := fun i => Real.exp (q * f i))
    (fun j _ => (Real.exp_pos _).le) hi

/-- **`S02DepthSupMomentInput` for the sharp fields** (Lemma 2.5(1), E-21's
`sharp_field_exp_sup_abs`): every fixed exponential moment of `T_{N,m}` is at most
`exp(C_q (m+1))`, uniformly in `N`. -/
theorem s02DepthSupMomentInput_sharp {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {H : ℕ → Rd d → Ω → ℝ}
    (hH : ∀ j : ℕ, IsBandVersion P W κ ((2 : ℝ) ^ (-(j : ℝ))) 1 (H j))
    (x₀ : Space d) {R : ℝ} (hR : 0 ≤ R) :
    S02DepthSupMomentInput P (depthSupMax H x₀ R) := by
  intro q hq
  obtain ⟨C, hC, hmom⟩ := sharp_field_exp_sup_abs hκ hR hq
  refine ⟨C + 1, fun N m => ?_⟩
  set s := Finset.range (min m N + 1) with hsdef
  have hS : ∀ j, Integrable (fun ω => Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|)) P ∧
      (∫ ω, Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|) ∂P) ≤
        Real.exp (C * ((j : ℝ) * Real.log 2 + 1)) := by
    intro j
    have ha : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := by positivity
    have ha1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
    obtain ⟨hi, hb⟩ := hmom hW ha ha1 (hH j) x₀
    refine ⟨hi, hb.trans_eq ?_⟩
    congr 2
    rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
  have hpoint : ∀ ω, ENNReal.ofReal (Real.exp (q * depthSupMax H x₀ R N m ω)) ≤
      ∑ j ∈ s, ENNReal.ofReal (Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|)) := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (exp_mul_sup'_le_sum s Finset.nonempty_range_add_one _ hq.le)
  calc (∫⁻ ω, ENNReal.ofReal (Real.exp (q * depthSupMax H x₀ R N m ω)) ∂P)
      ≤ ∫⁻ ω, ∑ j ∈ s, ENNReal.ofReal (Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|)) ∂P :=
        lintegral_mono hpoint
    _ = ∑ j ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|)) ∂P :=
        lintegral_finsetSum' s fun j _ => (hS j).1.aemeasurable.ennreal_ofReal
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal (Real.exp (C * ((m : ℝ) * Real.log 2 + 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : j ≤ m := by
          have := Finset.mem_range.mp hj
          omega
        rw [← ofReal_integral_eq_lintegral_ofReal (hS j).1
          (ae_of_all _ fun _ => (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ((hS j).2.trans (Real.exp_le_exp.mpr ?_))
        have : (j : ℝ) ≤ m := by exact_mod_cast hjm
        have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        exact mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    _ ≤ ENNReal.ofReal (Real.exp ((C + 1) * ((m : ℝ) + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        have hcard : ((min m N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((min m N + 1 : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_natCast]
        rw [hcard, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hmin : ((min m N + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
          have : min m N ≤ m := min_le_left _ _
          push_cast; exact_mod_cast (by omega : min m N + 1 ≤ m + 1)
        have hm1 : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by
          have := Real.add_one_le_exp (m : ℝ); linarith
        have hl : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have hexp : Real.exp (C * ((m : ℝ) * Real.log 2 + 1)) ≤ Real.exp (C * ((m : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
            hC.le)
        calc ((min m N + 1 : ℕ) : ℝ) * Real.exp (C * ((m : ℝ) * Real.log 2 + 1))
            ≤ Real.exp (m : ℝ) * Real.exp (C * ((m : ℝ) + 1)) :=
              mul_le_mul (hmin.trans hm1) hexp (Real.exp_pos _).le (Real.exp_pos _).le
          _ ≤ Real.exp ((C + 1) * ((m : ℝ) + 1)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])

/-! ### Lemma 2.5, fixed enlargement: the SV-09.15 oscillation moment -/

/-- The maximal coarse increment `G_K` over pairs at distance `R 2^{-K}` from a point of the
working box `box x₀ S` (SV-09.15). -/
def coarseBufferOsc {d : ℕ} {Ω : Type*} (H : Space d → Ω → ℝ) (x₀ : Space d) (S R : ℝ)
    (K : ℕ) (ω : Ω) : ℝ :=
  ⨆ p : {p : Space d × Space d × Space d // p.1 ∈ Osc.box x₀ S ∧
      p.2.1 ∈ Osc.box p.1 (R * (2 : ℝ) ^ (-(K : ℝ))) ∧
      p.2.2 ∈ Osc.box p.1 (R * (2 : ℝ) ^ (-(K : ℝ)))}, |H p.1.2.1 ω - H p.1.2.2 ω|

/-- **SV-09.15 for the sharp field** (E-21's `sharp_field_fixed_oscillation_exp_moment`), in
the form `∫ exp(u G_K) ≤ H₀ exp(H₀ √K)` consumed by `fineVarianceInput_of_block_structure`.
`H₀` is chosen before the noise space, `K` and the center. -/
theorem sharp_coarse_osc_exp_moment {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R S u : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hu : 0 < u) :
    ∃ H₀ : ℝ, 0 ≤ H₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ (K : ℕ) {H : Rd d → Ω → ℝ},
      IsBandVersion P W κ ((2 : ℝ) ^ (-(K : ℝ))) 1 H → ∀ x₀ : Rd d,
      Integrable (fun ω => Real.exp (u * coarseBufferOsc H x₀ S R K ω)) P ∧
        (∫ ω, Real.exp (u * coarseBufferOsc H x₀ S R K ω) ∂P) ≤
          H₀ * Real.exp (H₀ * Real.sqrt K) := by
  obtain ⟨C, hC, hmom⟩ := sharp_field_fixed_oscillation_exp_moment hκ hR hS hu
  refine ⟨Real.exp (2 * C) + C, by positivity, ?_⟩
  intro Ω _ P W hW K H hH x₀
  obtain ⟨hi, hb⟩ := hmom hW (Nat.cast_nonneg K) hH x₀
  refine ⟨hi, hb.trans ?_⟩
  have hsq : Real.sqrt ((K : ℝ) + 1) ≤ Real.sqrt K + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K), Real.sqrt_nonneg (K : ℝ)]
  have hsK : 0 ≤ Real.sqrt (K : ℝ) := Real.sqrt_nonneg _
  calc Real.exp (C * Real.sqrt ((K : ℝ) + 1) + C)
      ≤ Real.exp (2 * C) * Real.exp (C * Real.sqrt K) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ (Real.exp (2 * C) + C) * Real.exp ((Real.exp (2 * C) + C) * Real.sqrt K) := by
        apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          (by positivity)
        have : C ≤ Real.exp (2 * C) + C := by linarith [Real.exp_pos (2 * C)]
        exact mul_le_mul_of_nonneg_right this hsK

end PositiveQMetric

#print axioms PositiveQMetric.s08EnvelopeRatiosInput_sharp
#print axioms PositiveQMetric.s02DepthSupMomentInput_sharp
#print axioms PositiveQMetric.sharp_coarse_osc_exp_moment
