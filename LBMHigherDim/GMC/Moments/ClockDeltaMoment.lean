import LBMHigherDim.GMC.Moments.ClockDelta

/-!
# Negative moments of the annulus clock (blueprint L1B, Lemma L1B.9 (a), moment form)

`lintegral_annClock_rpow_neg_le`: for the LBM measure, `E ⊗ E_0[Δ_n^{−q}] ≤ K₀ K₁^n` for every `n`, from
`IsGMCLimitOf.laplace_annulus_le` (Laplace order), MOM's Gamma transfer `lintegral_rpow_neg_le_of_laplace`, the
log-normal moment `E e^{−q(G − v/2)} = e^{(q² + q) v/2}` and Theorem L1B.8 (`lintegral_halfClock_rpow_neg_lt_top`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The log-normal negative moment: `E e^{−q(G − v/2)} = e^{(q² + q) v/2}`, `G ~ N(0, v)`. -/
theorem lintegral_ofReal_exp_rpow_neg_gaussian_eq (v : ℝ≥0) (q : ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (w - v / 2)) ^ (-q) ∂(gaussianReal 0 v) =
      ENNReal.ofReal (Real.exp ((q ^ 2 + q) * v / 2)) := by
  have e : ∀ w : ℝ, ENNReal.ofReal (Real.exp (w - v / 2)) ^ (-q) =
      ENNReal.ofReal (Real.exp (q * v / 2) * Real.exp (-q * w)) := fun w => by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_mul_gaussianReal (-q)).const_mul _)
    (Eventually.of_forall fun w => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le), integral_const_mul]
  have hm : ∫ w, Real.exp (-q * w) ∂(gaussianReal 0 v) = Real.exp (v * (-q) ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (-q)
    simpa [mgf] using this
  rw [hm, ← Real.exp_add]
  congr 2; ring

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **Lemma L1B.9 (a), moment form**: `E Δ_n^{−q} ≤ (κ r²)^{−q} e^{(q² + q) v_n/2} E Y^{−q}`, `r = 2^{−(n+2)}`,
`v_n = β log(1/r) + c₀`, `Y = F_{τ_{1/2}}`. -/
theorem IsGMCLimitOf.lintegral_annClock_rpow_neg_le (hd : 2 ≤ d) (hμ : IsGMCLimitOf P X β μ)
    (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ)
    (hex : ∀ᵐ q ∂(P.prod (bm 0)), GMCTilings.ClockExists (μ q.1) q.2)
    (hann0 : ∀ n, ∀ᵐ q ∂(P.prod (bm 0)), 0 ≤ annClock (μ q.1) n q.2) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (n : ℕ) {q : ℝ}, 0 < q →
      ∫⁻ z, ENNReal.ofReal (annClock (μ z.1) n z.2) ^ (-q) ∂(P.prod (bm 0)) ≤
        ENNReal.ofReal (κ * ((annR n : ℝ≥0) : ℝ) ^ 2) ^ (-q) *
          ENNReal.ofReal (Real.exp ((q ^ 2 + q) * (β * Real.log (1 / ((annR n : ℝ≥0) : ℝ)) + c₀) / 2)) *
          ∫⁻ z, ENNReal.ofReal (halfClock (μ z.1) z.2) ^ (-q) ∂(P.prod (bm 0)) := by
  obtain ⟨c₀, κ, hc₀, hκ, H⟩ := hμ.laplace_annulus_le hd hX hlf hμm hex
  refine ⟨c₀, κ, hc₀, hκ, fun n q hq => ?_⟩
  have hP : IsProbabilityMeasure P := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hr := annR_pos n
  have hr' : (0 : ℝ) < ((annR n : ℝ≥0) : ℝ) := by exact_mod_cast hr
  have hr1 : ((annR n : ℝ≥0) : ℝ) ≤ 1 := by
    rw [coe_annR]; have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  have hv0 : 0 ≤ β * Real.log (1 / ((annR n : ℝ≥0) : ℝ)) + c₀ :=
    add_nonneg (mul_nonneg (hX.nonneg) (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hr').2 hr1))) hc₀
  set v : ℝ≥0 := ⟨β * Real.log (1 / ((annR n : ℝ≥0) : ℝ)) + c₀, hv0⟩ with hv_def
  set c : ℝ := κ * ((annR n : ℝ≥0) : ℝ) ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hYm : Measurable fun z : Ω × BrownianPath d => halfClock (μ z.1) z.2 := measurable_halfClock_family hμm hlf
  have hUm : Measurable fun z : Ω × BrownianPath d => annClock (μ z.1) n z.2 := measurable_annClock_family hμm hlf n
  have hU'm : Measurable fun p : (Ω × BrownianPath d) × ℝ => c * Real.exp (p.2 - v / 2) * halfClock (μ p.1.1) p.1.2 :=
    (measurable_const.mul (Real.measurable_exp.comp (measurable_snd.sub_const _))).mul (hYm.comp measurable_fst)
  have hlap : ∀ s : ℝ, 0 < s → ∫ z, Real.exp (-(s * annClock (μ z.1) n z.2)) ∂(P.prod (bm 0)) ≤
      ∫ p, Real.exp (-(s * (c * Real.exp (p.2 - v / 2) * halfClock (μ p.1.1) p.1.2)))
        ∂((P.prod (bm 0)).prod (gaussianReal 0 v)) := by
    intro s hs
    have h1 := H n s hs.le v rfl
    refine h1.trans (le_of_eq ?_)
    have hint : Integrable (fun p : (Ω × BrownianPath d) × ℝ =>
        Real.exp (-(s * (c * Real.exp (p.2 - v / 2) * halfClock (μ p.1.1) p.1.2))))
        ((P.prod (bm 0)).prod (gaussianReal 0 v)) :=
      integrable_exp_neg_of_nonneg (measurable_const.mul hU'm) fun p =>
        mul_nonneg hs.le (mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (halfClock_nonneg _ _))
    rw [integral_prod_symm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    unfold laplace
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hc_def]
    congr 2
    ring
  have h := lintegral_rpow_neg_le_of_laplace hUm.aemeasurable hU'm.aemeasurable
    (by filter_upwards [hann0 n] with z hz using hz)
    (Eventually.of_forall fun p => mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (halfClock_nonneg _ _)) hlap hq
  refine h.trans (le_of_eq ?_)
  have e : ∀ p : (Ω × BrownianPath d) × ℝ,
      ENNReal.ofReal (c * Real.exp (p.2 - v / 2) * halfClock (μ p.1.1) p.1.2) ^ (-q) =
        ENNReal.ofReal c ^ (-q) * (ENNReal.ofReal (halfClock (μ p.1.1) p.1.2) ^ (-q) *
          ENNReal.ofReal (Real.exp (p.2 - v / 2)) ^ (-q)) := fun p => by
    rw [ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_pos _).le), ENNReal.ofReal_mul hc.le,
      ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    ring
  simp_rw [e]
  rw [lintegral_const_mul _ ?_, lintegral_prod_mul (f := fun z : Ω × BrownianPath d =>
      ENNReal.ofReal (halfClock (μ z.1) z.2) ^ (-q))
      (g := fun w : ℝ => ENNReal.ofReal (Real.exp (w - v / 2)) ^ (-q))
      (hYm.ennreal_ofReal.pow_const _).aemeasurable
      ((Real.measurable_exp.comp (measurable_id.sub_const _)).ennreal_ofReal.pow_const _).aemeasurable,
    lintegral_ofReal_exp_rpow_neg_gaussian_eq]
  · rw [show ((v : ℝ≥0) : ℝ) = β * Real.log (1 / ((annR n : ℝ≥0) : ℝ)) + c₀ from rfl]
    ring
  · exact (hYm.comp measurable_fst).ennreal_ofReal.pow_const _ |>.mul
      ((Real.measurable_exp.comp (measurable_snd.sub_const _)).ennreal_ofReal.pow_const _)

end Generic

end LBMHigherDim
