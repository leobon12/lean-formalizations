import ParameterizedWalk.Brownian.SpeedTwo
import BouRabeeGwynne.BrownianGaussianReference
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Gaussian density of the Brownian marginals and the strong Feller property

Support for Paper Prop 9.7 on a general bounded domain (packet PW2-P1): the interior continuity of
`x ↦ E_x[f(B_{T_U})]` rests on the **strong Feller property** of Brownian motion: for `t > 0` and a bounded
measurable, Lebesgue-integrable `g`, the map `x ↦ E[g(x + W_t)]` is continuous.

* `pi_gaussianReal_eq_withDensity`: `⊗_i N(m_i, t) = λ.withDensity (heatDensity t (· - m))` on `Fin d → ℝ`, with
  `heatDensity t v = ∏_i gaussianPDFReal 0 t (v_i)`;
* `integral_add_eval_eq`: `E[g(x + W_t)] = ∫ heatDensity t (v - x) g(v) dv` (BRG's
  `standardBrownianLaw_map_translated_eval` identifies the marginal);
* `continuous_integral_add_eval`: the strong Feller property (dominated convergence).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The product Gaussian density `∏_i φ_t(v_i)` on `Fin d → ℝ` (variance `t` in each coordinate). -/
noncomputable def heatDensity (d : ℕ) (t : ℝ≥0) (v : Fin d → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 t (v i)

theorem heatDensity_nonneg (t : ℝ≥0) (v : Fin d → ℝ) : 0 ≤ heatDensity d t v :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem gaussianPDFReal_le (m : ℝ) (t : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m t x ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by
  rw [gaussianPDFReal]
  have h1 : Real.exp (-(x - m) ^ 2 / (2 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - m)]) (by positivity)
  have h2 : 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by positivity
  calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * t))
      ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = (Real.sqrt (2 * Real.pi * t))⁻¹ := mul_one _

theorem heatDensity_le (t : ℝ≥0) (v : Fin d → ℝ) :
    heatDensity d t v ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ ^ d := by
  calc heatDensity d t v = ∏ i, gaussianPDFReal 0 t (v i) := rfl
    _ ≤ ∏ _i : Fin d, (Real.sqrt (2 * Real.pi * t))⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _)
          (fun _ _ => gaussianPDFReal_le _ _ _)
    _ = (Real.sqrt (2 * Real.pi * t))⁻¹ ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem continuous_gaussianPDFReal (m : ℝ) (t : ℝ≥0) : Continuous (gaussianPDFReal m t) := by
  rw [gaussianPDFReal_def]
  fun_prop

theorem continuous_heatDensity (t : ℝ≥0) : Continuous (heatDensity d t) := by
  unfold heatDensity
  exact continuous_finsetProd _ fun i _ =>
    (continuous_gaussianPDFReal 0 t).comp (continuous_apply i)

theorem measurable_heatDensity (t : ℝ≥0) : Measurable (heatDensity d t) :=
  (continuous_heatDensity t).measurable

/-- **The product Gaussian has the density `heatDensity`**: `⊗_i N(m_i, t) = λ.withDensity(φ_t(· - m))`. -/
theorem pi_gaussianReal_eq_withDensity (m : Fin d → ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) t) =
      (volume : Measure (Fin d → ℝ)).withDensity fun v => ENNReal.ofReal (heatDensity d t (v - m)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hint : ∀ i, Integrable (fun x => gaussianPDFReal 0 t (x - m i)) (volume.restrict (s i)) :=
    fun i => by
      have : (fun x => gaussianPDFReal 0 t (x - m i)) = gaussianPDFReal (0 + m i) t := by
        funext x; rw [gaussianPDFReal_sub]
      rw [this]
      exact (integrable_gaussianPDFReal _ _).restrict
  have hprod : Integrable (fun v : Fin d → ℝ => ∏ i, gaussianPDFReal 0 t (v i - m i))
      (Measure.pi fun i => volume.restrict (s i)) := Integrable.fintype_prod hint
  have heq : (fun v : Fin d → ℝ => ENNReal.ofReal (heatDensity d t (v - m))) =
      fun v => ENNReal.ofReal (∏ i, gaussianPDFReal 0 t (v i - m i)) := by
    funext v; rfl
  have hfub := integral_fintype_prod_eq_prod (fun i y => gaussianPDFReal 0 t (y - m i))
    (μ := fun i => volume.restrict (s i))
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hprod
    (ae_of_all _ fun v => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
    hfub, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral _ ht]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [gaussianPDFReal_sub, zero_add]

/-- `E[g(x + W_t)] = ∫ φ_t(v - x) g(v) dv` (over `Fin d → ℝ`, `v` read in `ℝ^d` through `toLp`). -/
theorem integral_add_eval_eq {g : Euc d → ℝ} (hg : Measurable g) (x : Euc d) {t : ℝ≥0} (ht : t ≠ 0) :
    ∫ ω, g (x + ω t) ∂euclideanWienerLaw d =
      ∫ v : Fin d → ℝ, heatDensity d t (v - WithLp.ofLp x) * g (WithLp.toLp 2 v) := by
  have hm : Measurable fun ω : BrownianPath d => x + ω t :=
    (by fun_prop : Continuous fun ω : BrownianPath d => x + ω t).measurable
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable,
    standardBrownianLaw_map_translated_eval (isStandardBrownianLaw_euclideanWienerLaw d) x t,
    integral_map (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.aemeasurable
      hg.aestronglyMeasurable]
  have hpi : Measure.pi (fun i : Fin d => gaussianReal (x i) t) =
      (volume : Measure (Fin d → ℝ)).withDensity
        fun v => ENNReal.ofReal (heatDensity d t (v - WithLp.ofLp x)) :=
    pi_gaussianReal_eq_withDensity (WithLp.ofLp x) ht
  rw [hpi, integral_withDensity_eq_integral_toReal_smul
    (f := fun v => ENNReal.ofReal (heatDensity d t (v - WithLp.ofLp x)))
    (((measurable_heatDensity t).comp (measurable_id.sub_const _)).ennreal_ofReal)
    (ae_of_all _ fun v => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (heatDensity_nonneg _ _)]

/-- **The strong Feller property**: for a measurable, Lebesgue-integrable `g` and `t > 0`,
`x ↦ E[g(x + W_t)]` is continuous. -/
theorem continuous_integral_add_eval {g : Euc d → ℝ} (hg : Measurable g) (hgi : Integrable g)
    {t : ℝ≥0} (ht : t ≠ 0) : Continuous fun x : Euc d => ∫ ω, g (x + ω t) ∂euclideanWienerLaw d := by
  simp_rw [integral_add_eval_eq hg _ ht]
  set G : (Fin d → ℝ) → ℝ := fun v => g (WithLp.toLp 2 v) with hG
  have hGi : Integrable G := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    exact (hmp.integrable_comp hg.aestronglyMeasurable).mpr hgi
  set M : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ ^ d with hM
  refine continuous_of_dominated (bound := fun v => M * |G v|) (fun x => ?_) (fun x => ?_)
    (hGi.abs.const_mul M) (ae_of_all _ fun v => ?_)
  · exact (((measurable_heatDensity t).comp (measurable_id.sub_const _)).mul
      (hg.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable)).aestronglyMeasurable
  · refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatDensity_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (heatDensity_le _ _) (abs_nonneg _)
  · exact ((continuous_heatDensity t).comp (continuous_const.sub
      (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)))).mul continuous_const

end ParameterizedWalk
