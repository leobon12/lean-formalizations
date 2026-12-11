import GMCTilings.Clock.Markov

/-!
# The heat kernel of the Brownian marginals

`lintegral_eval_eq_heat`: the law of `x + W_s` has density `y ↦ heatK s (x - y)`, where `heatK s v = (2πs)^{-d/2} exp(-‖v‖²/(2s))`. This is the kernel of the anchor `ae_lintegral_clock`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The heat kernel. -/
noncomputable def heatK (s : ℝ) (v : Euc d) : ℝ := (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * s))

theorem heatK_nonneg {s : ℝ} (hs : 0 ≤ s) (v : Euc d) : 0 ≤ heatK s v := by
  unfold heatK
  positivity

theorem pi_gaussianReal_eq_withDensity (z : Fin d → ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    Measure.pi (fun i => gaussianReal (z i) t) =
      (volume : Measure (Fin d → ℝ)).withDensity fun v => ENNReal.ofReal (∏ i, gaussianPDFReal (z i) t (v i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun v : Fin d → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal (z i) t (v i)) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => ?_)
    exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  set φ : Fin d → ℝ → ℝ := fun i => (s i).indicator (gaussianPDFReal (z i) t) with hφ
  have hφ0 : ∀ i y, 0 ≤ φ i y := fun i y => indicator_nonneg (fun y _ => gaussianPDFReal_nonneg _ _ y) y
  have hφi : ∀ i, Integrable (φ i) := fun i => (integrable_gaussianPDFReal _ _).indicator (hs i)
  have hφa : ∀ i y, y ∈ s i → φ i y = gaussianPDFReal (z i) t y := fun i y h => indicator_of_mem h _
  have hφb : ∀ i y, y ∉ s i → φ i y = 0 := fun i y h => indicator_of_notMem h _
  have hI : Integrable (fun v : Fin d → ℝ => ∏ i, φ i (v i)) volume := Integrable.fintype_prod hφi
  have h1 : ∫⁻ v in (Set.pi univ s : Set (Fin d → ℝ)), ENNReal.ofReal (∏ i, gaussianPDFReal (z i) t (v i)) =
      ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (∏ i, φ i (v i)) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Set.pi univ s
    · rw [indicator_of_mem hv]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hφa i _ (hv i (mem_univ i))]
    · rw [indicator_of_notMem hv]
      obtain ⟨i, -, hi⟩ := not_forall₂.1 hv
      have : ∏ j, φ j (v j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hφb i _ hi)
      rw [this, ENNReal.ofReal_zero]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun v => Finset.prod_nonneg fun i _ => hφ0 i _), integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hφ0 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply _ ht (s i), ofReal_integral_eq_lintegral_ofReal (hφi i) (ae_of_all _ (hφ0 i)),
    ← lintegral_indicator (hs i)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s i
  · rw [indicator_of_mem hy, hφa i y hy, gaussianPDF_def]
  · rw [indicator_of_notMem hy, hφb i y hy, ENNReal.ofReal_zero]

theorem prod_gaussianPDFReal (x y : Euc d) {t : ℝ≥0} (ht : t ≠ 0) :
    ∏ i, gaussianPDFReal (x i) t (y i) = heatK t (x - y) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  have hc : (0 : ℝ) ≤ 2 * Real.pi * t := by positivity
  unfold heatK gaussianPDFReal
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
  congr 1
  · rw [Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hc,
      ← Real.rpow_natCast, ← Real.rpow_mul hc]
    congr 1
    ring
  · congr 1
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [PiLp.sub_apply]
    ring

theorem measurable_heatK (s : ℝ) : Measurable (heatK s : Euc d → ℝ) := by
  unfold heatK
  fun_prop

/-- The law of `x + W_s` has the heat kernel as density. -/
theorem lintegral_eval_eq_heat (x : Euc d) {s : ℝ≥0} (hs : s ≠ 0) {g : Euc d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (x + ω s) ∂euclideanWienerLaw d = ∫⁻ y, g y * ENNReal.ofReal (heatK s (x - y)) := by
  have hm : Measurable fun ω : BrownianPath d => x + ω s :=
    measurable_const.add (continuous_eval_const s).measurable
  have h1 : ∫⁻ ω, g (x + ω s) ∂euclideanWienerLaw d = ∫⁻ y, g y ∂((euclideanWienerLaw d).map fun ω => x + ω s) :=
    (lintegral_map hg hm).symm
  rw [h1, standardBrownianLaw_map_translated_eval isStandard x s, pi_gaussianReal_eq_withDensity _ hs]
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hto : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) := hmp.measurable
  rw [lintegral_map hg hto]
  have hdens : Measurable fun v : Fin d → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal (x i) s (v i)) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => ?_)
    exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  refine (lintegral_withDensity_eq_lintegral_mul (volume : Measure (Fin d → ℝ)) hdens (hg.comp hto)).trans ?_
  have hG : Measurable fun y : Euc d => g y * ENNReal.ofReal (heatK s (x - y)) :=
    hg.mul ((measurable_heatK _).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [← hmp.lintegral_comp hG]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [mul_comm, ← prod_gaussianPDFReal x (WithLp.toLp 2 v) hs]

end GMCTilings
