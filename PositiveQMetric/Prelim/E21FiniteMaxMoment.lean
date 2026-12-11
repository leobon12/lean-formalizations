import LQGMetric.Gaussian.ConcentrationVector

/-! Exponential moments of finite Gaussian maxima, an internal ingredient
for the local moment estimates of Lemma 2.5. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- A centered finite Gaussian maximum has the sharp exponential-moment
bound with its own mean and the largest marginal variance bound. -/
theorem gaussian_max_exp_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Y : Ω → Fin (n + 1) → ℝ} (hY : HasGaussianLaw Y P)
    (h0 : ∀ i, ∫ ω, Y ω i ∂P = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ i, Var[fun ω => Y ω i; P] ≤ σ ^ 2)
    (u : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (u * (⨆ i, Y ω i))) ∂P ≤
      ENNReal.ofReal (Real.exp
        (u * (∫ ω, (⨆ i, Y ω i) ∂P) + u ^ 2 * σ ^ 2 / 2)) := by
  obtain ⟨v, hv, hmap⟩ := LQGMetric.GaussConc.exists_gramVec_of_centered hY h0
  let s : ℝ≥0 := ⟨σ, hσ⟩
  have hvσ : ∀ i, ‖v i‖ ≤ (s : ℝ) := fun i =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) hσ two_ne_zero).mp
      ((hv i).le.trans (hvar i))
  let G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z => Finset.univ.sup' Finset.univ_nonempty (LQGMetric.GaussConc.gramVec v z)
  have hG : LipschitzWith s G := by
    simpa only [one_mul, G, Function.comp_def] using
      (LQGMetric.GaussConc.lipschitzWith_sup' (n := n + 1) Finset.univ_nonempty).comp
        (LQGMetric.GaussConc.lipschitzWith_gramVec hvσ)
  have hm : Measurable (LQGMetric.GaussConc.gramVec v) :=
    (LQGMetric.GaussConc.lipschitzWith_gramVec hvσ).continuous.measurable
  have hsup : Continuous fun y : Fin (n + 1) → ℝ => ⨆ i, y i := by
    simpa only [Finset.sup'_univ_eq_ciSup] using
      (LQGMetric.GaussConc.lipschitzWith_sup' (n := n + 1) Finset.univ_nonempty).continuous
  have hmean : ∫ ω, (⨆ i, Y ω i) ∂P =
      ∫ z, G z ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← integral_map hY.aemeasurable hsup.aestronglyMeasurable,
      hmap, integral_map hm.aemeasurable hsup.aestronglyMeasurable]
    simp only [G, Finset.sup'_univ_eq_ciSup]
  have heq : (∫⁻ ω, ENNReal.ofReal (Real.exp (u * (⨆ i, Y ω i))) ∂P) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (u * G z))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have he : Measurable fun y : Fin (n + 1) → ℝ =>
        ENNReal.ofReal (Real.exp (u * (⨆ i, y i))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.mul hsup).rexp)).measurable
    rw [← lintegral_map' he.aemeasurable hY.aemeasurable, hmap,
      lintegral_map he hm]
    simp only [G, Finset.sup'_univ_eq_ciSup]
  rw [heq, hmean]
  let c := ∫ z, G z ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
  have hcenter := LQGMetric.GaussConc.lintegral_exp_le_of_lipschitz hG u
  have hidentity : (fun z => ENNReal.ofReal (Real.exp (u * G z))) =
      fun z => ENNReal.ofReal (Real.exp (u * c)) *
        ENNReal.ofReal (Real.exp (u * (G z - c))) := by
    funext z
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [hidentity, lintegral_const_mul _ (by fun_prop)]
  calc
    ENNReal.ofReal (Real.exp (u * c)) *
        (∫⁻ z, ENNReal.ofReal (Real.exp (u * (G z - c)))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))) ≤
      ENNReal.ofReal (Real.exp (u * c)) *
        ENNReal.ofReal (Real.exp (u ^ 2 * (s : ℝ) ^ 2 / 2)) :=
      mul_le_mul_right hcenter _
    _ = ENNReal.ofReal (Real.exp (u * c + u ^ 2 * σ ^ 2 / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      rfl

end PositiveQMetric

#print axioms PositiveQMetric.gaussian_max_exp_moment
