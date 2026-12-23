import NonposCharge.Proofs.S08GaussLaw
import LQGDimension.Gaussian.MaxInequality

/-!
# Lemma 8.4 (`lem:gauss`), Step 2: the bounded part of the gradient

`∫∫ φ(cos θ x - sin θ y) ⟪R(x), y⟫ ≤ (3/2) Λ p √(log(e/p))` for `0 ≤ φ ≤ 1`, `∫ φ = p`, `|R| ≤ Λ`.
Instead of the Gaussian isoperimetric profile we use `φ s ≤ φ l + e^{s-l}` with `s = (t/Λ) ⟪R(x), y⟫`, which is linear in `φ`,
so that no concavity argument is necessary.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open HigherDimLQGMetric.Gauss
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem tail_part (θ : ℝ) {φ : E → ℝ} (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {p : ℝ}
    (hp : ∫ x, φ x ∂(stdGaussian E) = p) (hp0 : 0 < p) {R : E → E} (hR : Measurable R) {Λ : ℝ} (hΛ : ∀ x, ‖R x‖ ≤ Λ) :
    ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪R q.1, q.2⟫ ∂((stdGaussian E).prod (stdGaussian E)) ≤
      3 / 2 * Λ * (p * √(Real.log (Real.exp 1 / p))) := by
  set γ := stdGaussian E with hγ
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0)
  rcases hΛ0.eq_or_lt with h | hΛ1
  · have : ∀ x, R x = 0 := fun x => norm_le_zero_iff.1 (by rw [h]; exact hΛ x)
    simp [this, ← h]
  have hφb : ∀ x, ‖φ x‖ ≤ 1 := fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x
  have hp1 : p ≤ 1 := by
    rw [← hp]
    have := integral_mono (μ := γ) (Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hφb)) (integrable_const 1) h1
    simpa using this
  -- the parameters
  set t := √(Real.log (Real.exp 1 / p)) with ht
  have hlog : Real.log (Real.exp 1 / p) = 1 - Real.log p := by
    rw [Real.log_div (Real.exp_pos 1).ne' hp0.ne', Real.log_exp]
  have hlp : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
  have ht2 : t ^ 2 = 1 - Real.log p := by rw [ht, hlog, Real.sq_sqrt (by linarith)]
  have ht0 : 0 < t := by rw [ht, hlog]; exact Real.sqrt_pos.2 (by linarith)
  set l := t ^ 2 / 2 - Real.log p with hl
  set ψ : E × E → ℝ := fun q => φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) with hψ
  have hψm : Measurable ψ := hφ.comp (by fun_prop)
  have hψi : Integrable ψ (γ.prod γ) := Integrable.of_bound hψm.aestronglyMeasurable 1 (ae_of_all _ fun q => hφb _)
  have hψI : ∫ q, ψ q ∂(γ.prod γ) = p := by
    have hr := measurePreserving_rotation (E := E) (-θ)
    have h2 := integral_map hr.measurable.aemeasurable (f := fun q : E × E => φ q.1) (μ := γ.prod γ)
      (hφ.comp measurable_fst).aestronglyMeasurable
    rw [hr.map_eq, integral_fun_fst (f := φ)] at h2
    simp only [rotation_apply_fst, Real.cos_neg, Real.sin_neg, probReal_univ, one_smul] at h2
    rw [← hp, h2]
  have hint : Integrable (fun q : E × E => ψ q * ⟪R q.1, q.2⟫) (γ.prod γ) := by
    refine (integrable_norm_add_norm_prod.const_mul Λ).mono'
      (hψm.mul ((hR.comp measurable_fst).inner measurable_snd)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφb _)).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul (hΛ _) (by linarith [norm_nonneg q.1]) (norm_nonneg _) hΛ0
  -- the pointwise inequality, integrated in the second variable
  have key : ∀ x, ∫ y, ψ (x, y) * ⟪R x, y⟫ ∂γ ≤ Λ / t * (l * ∫ y, ψ (x, y) ∂γ + p) := fun x => by
    have hψx : Integrable (fun y => ψ (x, y)) γ :=
      Integrable.of_bound (hψm.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun y => hφb _)
    have he := LQGDimension.GaussianMax.integrable_exp_mul_inner (R x) (t / Λ)
    have hE : ∫ y, Real.exp (t / Λ * ⟪R x, y⟫) ∂γ ≤ Real.exp (t ^ 2 / 2) := by
      rw [LQGDimension.GaussianMax.integral_exp_mul_inner]
      apply Real.exp_le_exp.2
      have := pow_le_pow_left₀ (norm_nonneg _) (hΛ x) 2
      rw [div_pow, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg t]
    have hpt : ∀ y, ψ (x, y) * ⟪R x, y⟫ ≤ Λ / t * (l * ψ (x, y) + Real.exp (-l) * Real.exp (t / Λ * ⟪R x, y⟫)) := fun y => by
      set s := t / Λ * ⟪R x, y⟫ with hs
      have h2 : ⟪R x, y⟫ = Λ / t * s := by rw [hs]; field_simp
      have h3 : s - l ≤ Real.exp (-l) * Real.exp s := by
        rw [← Real.exp_add]; linarith [Real.add_one_le_exp (-l + s)]
      have h4 : ψ (x, y) * (s - l) ≤ Real.exp (-l) * Real.exp s := by
        have ha : 0 ≤ ψ (x, y) := h0 _
        have hb : ψ (x, y) ≤ 1 := h1 _
        have hc : 0 < Real.exp (-l) * Real.exp s := by positivity
        nlinarith
      rw [h2, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hlex : Real.exp (-l) * Real.exp (t ^ 2 / 2) = p := by
      rw [← Real.exp_add, hl, show -(t ^ 2 / 2 - Real.log p) + t ^ 2 / 2 = Real.log p by ring, Real.exp_log hp0]
    have hix : Integrable (fun y => ψ (x, y) * ⟪R x, y⟫) γ := by
      refine (integrable_norm_stdGaussian.const_mul Λ).mono'
        ((hψm.comp measurable_prodMk_left).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφb _)).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hΛ _) (norm_nonneg _)))
    refine (integral_mono hix (((hψx.const_mul l).add (he.const_mul _)).const_mul _) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hψx.const_mul l) (he.const_mul _), integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans hlex.le
  rw [integral_prod _ hint]
  have hii : Integrable (fun x => ∫ y, ψ (x, y) ∂γ) γ := hψi.integral_prod_left
  refine (integral_mono hint.integral_prod_left (((hii.const_mul l).add (integrable_const p)).const_mul _) key).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hii.const_mul l) (integrable_const p), integral_const_mul, ← integral_prod _ hψi, hψI]
  simp only [integral_const, probReal_univ, one_smul]
  apply le_of_eq
  have : Real.log p = 1 - t ^ 2 := by linarith
  rw [hl, this]; field_simp; ring

end NonposCharge.Proofs
