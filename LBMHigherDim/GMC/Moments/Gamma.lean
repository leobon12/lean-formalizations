import Mathlib

/-!
# Laplace transforms control negative moments (blueprint L1B, the Gamma identity after Lemma L1B.1)

For `y ≥ 0` and `q > 0`, `y^{-q} = Γ(q)^{-1} ∫_0^∞ s^{q-1} e^{-sy} ds` in `[0, ∞]` (both sides are `∞` at `y = 0`).
Integrating against a probability law and using Tonelli:

* `LBMHigherDim.ofReal_rpow_neg_eq_lintegral` — the identity;
* `LBMHigherDim.lintegral_rpow_neg_eq_laplace` — `E U^{-q} = Γ(q)^{-1} ∫_0^∞ s^{q-1} E e^{-sU} ds`;
* `LBMHigherDim.lintegral_rpow_neg_le_of_laplace` — **if `E e^{-sU} ≤ E e^{-sU'}` for all `s > 0` then
  `E U^{-q} ≤ E U'^{-q}` for all `q > 0`** (blueprint L1B, the sentence after Lemma L1B.1).

Mathlib: `Real.integral_rpow_mul_exp_neg_mul_Ioi` (`∫_{Ioi 0} t^{a-1} e^{-rt} = (1/r)^a Γ(a)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

/-- The Gamma kernel `s ↦ s^{q-1} e^{-ys}`, as an `ℝ≥0∞`-valued function. -/
noncomputable def gammaKer (q y s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (s ^ (q - 1) * Real.exp (-(y * s)))

theorem lintegral_gammaKer_of_pos {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    ∫⁻ s in Ioi (0 : ℝ), gammaKer q y s = ENNReal.ofReal ((1 / y) ^ q * Real.Gamma q) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hq hy
  have hpos : 0 < (1 / y) ^ q * Real.Gamma q :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hq)
  have hint : IntegrableOn (fun s : ℝ => s ^ (q - 1) * Real.exp (-(y * s))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [h]; exact hpos.ne')
  rw [← h, ofReal_integral_eq_lintegral_ofReal hint]
  · rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le

theorem lintegral_gammaKer_zero {q : ℝ} (hq : 0 < q) : ∫⁻ s in Ioi (0 : ℝ), gammaKer q 0 s = ⊤ := by
  have hT : Tendsto (fun y : ℝ => ENNReal.ofReal ((1 / y) ^ q * Real.Gamma q)) (𝓝[>] 0) (𝓝 ⊤) := by
    have h1 : Tendsto (fun y : ℝ => (1 / y) ^ q) (𝓝[>] 0) atTop := by
      refine (tendsto_rpow_atTop hq).comp ?_
      exact (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun y => (one_div y).symm
    exact ENNReal.tendsto_ofReal_atTop.comp (h1.atTop_mul_const (Real.Gamma_pos_of_pos hq))
  have hle : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((1 / y) ^ q * Real.Gamma q) ≤ ∫⁻ s in Ioi (0 : ℝ), gammaKer q 0 s := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← lintegral_gammaKer_of_pos hq hy]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hs) _)
    rw [Real.exp_le_exp]
    have : 0 ≤ y * s := mul_nonneg (le_of_lt hy) (le_of_lt hs)
    simp only [zero_mul, neg_zero]
    linarith
  exact top_le_iff.1 (le_of_tendsto hT hle)

/-- **The Gamma identity** `y^{-q} = Γ(q)^{-1} ∫_0^∞ s^{q-1} e^{-sy} ds` in `[0, ∞]`, `y ≥ 0`, `q > 0`. -/
theorem ofReal_rpow_neg_eq_lintegral {q y : ℝ} (hq : 0 < q) (hy : 0 ≤ y) :
    ENNReal.ofReal y ^ (-q) = ENNReal.ofReal (Real.Gamma q)⁻¹ * ∫⁻ s in Ioi (0 : ℝ), gammaKer q y s := by
  have hΓ := Real.Gamma_pos_of_pos hq
  rcases hy.eq_or_lt with h0 | hpos
  · subst h0
    rw [lintegral_gammaKer_zero hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (by simpa using hΓ)]
  · rw [lintegral_gammaKer_of_pos hq hpos, ← ENNReal.ofReal_mul (inv_nonneg.2 hΓ.le),
      ENNReal.ofReal_rpow_of_pos hpos]
    congr 1
    rw [Real.rpow_neg hpos.le, one_div, Real.inv_rpow hpos.le]
    field_simp

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- `E U^{-q} = Γ(q)^{-1} ∫_0^∞ s^{q-1} E e^{-sU} ds` for `U ≥ 0` a.s., `q > 0`, `P` finite. -/
theorem lintegral_rpow_neg_eq_laplace [IsFiniteMeasure P] {U : Ω → ℝ} (hU : AEMeasurable U P)
    (hU0 : ∀ᵐ ω ∂P, 0 ≤ U ω) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (U ω) ^ (-q) ∂P = ENNReal.ofReal (Real.Gamma q)⁻¹ *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (q - 1)) * ENNReal.ofReal (∫ ω, Real.exp (-(s * U ω)) ∂P) := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (U ω) ^ (-q) ∂P =
      ∫⁻ ω, (ENNReal.ofReal (Real.Gamma q)⁻¹ * ∫⁻ s in Ioi (0 : ℝ), gammaKer q (U ω) s) ∂P :=
    lintegral_congr_ae (hU0.mono fun ω hω => ofReal_rpow_neg_eq_lintegral hq hω)
  have hmeas : AEMeasurable (Function.uncurry fun ω s => gammaKer q (U ω) s)
      (P.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    unfold gammaKer
    have hUf : AEMeasurable (fun p : Ω × ℝ => U p.1) (P.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hU.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    refine (Measurable.aemeasurable ?_).mul ?_
    · exact (measurable_snd.pow_const _)
    · exact Real.measurable_exp.comp_aemeasurable ((hUf.mul measurable_snd.aemeasurable).neg)
  rw [h1, lintegral_const_mul'' _ ?_, lintegral_lintegral_swap hmeas]
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) ≤ s ^ (q - 1) := Real.rpow_nonneg (le_of_lt hs) _
    have hint : Integrable (fun ω => Real.exp (-(s * U ω))) P := by
      refine Integrable.of_bound (C := 1) ?_ ?_
      · exact (Real.measurable_exp.comp_aemeasurable (hU.const_mul s).neg).aestronglyMeasurable
      · filter_upwards [hU0] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (le_of_lt hs) hω
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => (Real.exp_pos _).le),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [gammaKer, ENNReal.ofReal_mul hs0, mul_comm (U ω) s]
  · exact (hmeas.lintegral_prod_right')

/-- **Laplace order implies negative-moment order** (blueprint L1B, after Lemma L1B.1): if `U, U' ≥ 0` a.s. and
`E e^{-sU} ≤ E e^{-sU'}` for every `s > 0`, then `E U^{-q} ≤ E U'^{-q}` in `[0, ∞]` for every `q > 0`. -/
theorem lintegral_rpow_neg_le_of_laplace [IsFiniteMeasure P] [IsFiniteMeasure P'] {U : Ω → ℝ} {U' : Ω' → ℝ}
    (hU : AEMeasurable U P) (hU' : AEMeasurable U' P') (hU0 : ∀ᵐ ω ∂P, 0 ≤ U ω) (hU0' : ∀ᵐ ω ∂P', 0 ≤ U' ω)
    (hlap : ∀ s : ℝ, 0 < s → ∫ ω, Real.exp (-(s * U ω)) ∂P ≤ ∫ ω, Real.exp (-(s * U' ω)) ∂P')
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (U ω) ^ (-q) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (U' ω) ^ (-q) ∂P' := by
  rw [lintegral_rpow_neg_eq_laplace hU hU0 hq, lintegral_rpow_neg_eq_laplace hU' hU0' hq]
  refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun s hs => ?_) zero_le
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hlap s hs)) zero_le

end LBMHigherDim
