import GaussianLQG.Probability.GaussianLp.Projection
import LQGMetric.Gaussian.ConcentrationLip
import Mathlib.Probability.Moments.SubGaussian

/-!
Sharp Gaussian concentration for countably many coordinates. The geometric
hypothesis is the Cameron–Martin Lipschitz bound along each finite coordinate
section, for almost every remaining coordinate sequence. No differentiability
or summability of coordinatewise Lipschitz constants is required.

Source: Lemma 2.4, PDF p. 8. The conditional averages and their almost-sure
convergence reuse `GaussianLQG.GaussLp`; the sharp finite bound reuses LQGMetric.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal ENNReal

namespace PositiveQMetric.Lit

private theorem integrable_gaussian_section
    {F : Coord → ℝ} (hFm : Measurable F) (hFi : Integrable F stdP)
    {L : ℝ≥0} (n : ℕ)
    (hL : ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) => F (joinN n x.ofLp y)))
    (x : Fin n → ℝ) : Integrable (fun y => F (joinN n x y)) stdP := by
  obtain ⟨x₀, hx₀⟩ := (integrable_prod_joinN hFi n).prod_right_ae.exists
  refine Integrable.mono'
    (hx₀.abs.add (integrable_const
      ((L : ℝ) * dist (WithLp.toLp 2 x) (WithLp.toLp 2 x₀))))
    (measurable_comp_joinN_left hFm n x).aestronglyMeasurable ?_
  filter_upwards [hL] with y hy
  have hd := hy.dist_le_mul (WithLp.toLp 2 x) (WithLp.toLp 2 x₀)
  rw [Real.dist_eq] at hd
  rw [Real.norm_eq_abs]
  have ht := abs_sub_abs_le_abs_sub (F (joinN n x y)) (F (joinN n x₀ y))
  change |F (joinN n x y)| ≤ |F (joinN n x₀ y)| + _
  linarith

private theorem lipschitz_gaussian_projection
    {F : Coord → ℝ} (hFm : Measurable F) (hFi : Integrable F stdP)
    {L : ℝ≥0} (n : ℕ)
    (hL : ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) => F (joinN n x.ofLp y))) :
    LipschitzWith L (fun x : EuclideanSpace ℝ (Fin n) => projF F n x.ofLp) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.dist_eq, projF, projF,
    ← integral_sub (integrable_gaussian_section hFm hFi n hL x.ofLp)
      (integrable_gaussian_section hFm hFi n hL x'.ofLp), ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ := stdP)
    (f := fun y => F (joinN n x.ofLp y) - F (joinN n x'.ofLp y))
    (C := (L : ℝ) * dist x x') (by
      filter_upwards [hL] with y hy
      simpa only [Real.norm_eq_abs, ← Real.dist_eq] using hy.dist_le_mul x x')
  simpa only [probReal_univ, mul_one] using hb

/-- The sharp Herbst consequence for an integrable function of countably many
independent standard Gaussians. `hL` states the Cameron–Martin Lipschitz bound
on finite sections with their Euclidean norms, almost surely in the tail. -/
theorem countableGaussian_hasSubgaussianMGF
    {F : Coord → ℝ} (hFm : Measurable F) (hFi : Integrable F stdP)
    {L : ℝ≥0}
    (hL : ∀ n : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin n) => F (joinN n x.ofLp y))) :
    HasSubgaussianMGF (fun ω => F ω - ∫ ω', F ω' ∂stdP) (L ^ 2) stdP := by
  have hproj := fun n => lipschitz_gaussian_projection hFm hFi n (hL n)
  have hcont : ∀ n, Continuous (projF F n) := fun n =>
    (hproj n).continuous.comp (PiLp.continuous_toLp 2 _)
  have hlim := tendsto_ae_integral_joinN hFm hFi fun n => (hcont n).measurable
  have hfatou : ∀ t : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (F ω - ∫ ω', F ω' ∂stdP))) ∂stdP ≤
        ENNReal.ofReal (Real.exp (t ^ 2 * (L : ℝ) ^ 2 / 2)) := by
    intro t
    have hm : ∀ n, Measurable fun ω => ENNReal.ofReal
        (Real.exp (t * (projF F n (headN n ω) - ∫ ω', F ω' ∂stdP))) := fun n =>
      (((((hcont n).measurable.comp (measurable_headN n)).sub_const _).const_mul t).exp).ennreal_ofReal
    have hb : ∀ n,
        ∫⁻ ω, ENNReal.ofReal
          (Real.exp (t * (projF F n (headN n ω) - ∫ ω', F ω' ∂stdP))) ∂stdP ≤
          ENNReal.ofReal (Real.exp (t ^ 2 * (L : ℝ) ^ 2 / 2)) := by
      intro n
      rw [(measurePreserving_headN n).lintegral_comp
        (((((hcont n).measurable.sub_const _).const_mul t).exp).ennreal_ofReal)]
      have hmean : ∫ x : EuclideanSpace ℝ (Fin n), projF F n x.ofLp ∂stdGaussian _ =
          ∫ ω, F ω ∂stdP := by
        rw [← map_pi_eq_stdGaussian,
          integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
            (hproj n).continuous.aestronglyMeasurable]
        exact integral_projF hFi n
      have hbound := LQGMetric.GaussConc.lintegral_exp_le_of_lipschitz (hproj n) t
      rw [hmean, ← map_pi_eq_stdGaussian,
        lintegral_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable] at hbound
      exact hbound
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal
          (Real.exp (t * (projF F n (headN n ω) - ∫ ω', F ω' ∂stdP)))) atTop ∂stdP := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with ω hω
        have ht := ENNReal.continuous_ofReal.tendsto
          (Real.exp (t * (F ω - ∫ ω', F ω' ∂stdP)))
        exact (ht.comp (((hω.sub_const _).const_mul t).rexp)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal
          (Real.exp (t * (projF F n (headN n ω) - ∫ ω', F ω' ∂stdP))) ∂stdP) atTop :=
        lintegral_liminf_le' fun n => (hm n).aemeasurable
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hb)
  have hi : ∀ t : ℝ,
      Integrable (fun ω => Real.exp (t * (F ω - ∫ ω', F ω' ∂stdP))) stdP := by
    intro t
    apply (lintegral_ofReal_ne_top_iff_integrable
      (((hFm.sub_const _).const_mul t).exp).aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfatou t)
  refine ⟨hi, fun t => ?_⟩
  rw [mgf, ← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (hi t) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simpa only [NNReal.coe_pow, mul_comm ((L : ℝ) ^ 2)] using hfatou t

end PositiveQMetric.Lit
