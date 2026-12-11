import GMCTilings.GMC.MollCov

/-!
# Exponential moments of the mollified field, and the kernel of the second moment

For the field of Definition 4.A (`IsCovField`):

* `integral_exp_apply`: `E e^{h(φ)} = e^{Var h(φ)/2}`, with its integrability;
* `integral_gmcDens`: `E μ^δ(dx)/dx = exp(β²κ_σ - β²A_δ(x))`, the function `n_δ`;
* `integral_gmcDens_mul`: `E[D_s(x) D_t(y)] = exp(aK β s t x y)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem IsCovField.isProb (hh : IsCovField h P) : IsProbabilityMeasure P := hh.gaussian.isProbabilityMeasure

theorem IsCovField.measurable_apply (hh : IsCovField h P) (φ : TestRd d) : Measurable fun ω => h ω φ :=
  (measurable_distOn_apply φ).comp hh.measurable

theorem IsCovField.hasGaussianLaw (hh : IsCovField h P) (φ : TestRd d) : HasGaussianLaw (fun ω => h ω φ) P :=
  hh.gaussian.hasGaussianLaw_eval φ

theorem IsCovField.variance_apply (hh : IsCovField h P) (φ : TestRd d) : Var[fun ω => h ω φ; P] = covBil φ φ := by
  rw [← hh.cov φ φ, covariance_self (hh.hasGaussianLaw φ).aemeasurable]

theorem IsCovField.covBil_self_nonneg (hh : IsCovField h P) (φ : TestRd d) : 0 ≤ covBil φ φ := by
  rw [← hh.variance_apply]
  exact variance_nonneg _ _

theorem IsCovField.map_apply_eq (hh : IsCovField h P) (φ : TestRd d) :
    P.map (fun ω => h ω φ) = gaussianReal 0 (covBil φ φ).toNNReal := by
  have := hh.isProb
  rw [(hh.hasGaussianLaw φ).map_eq_gaussianReal, hh.centered φ, hh.variance_apply]

theorem IsCovField.integrable_exp_apply (hh : IsCovField h P) (φ : TestRd d) (b : ℝ) :
    Integrable (fun ω => Real.exp (b * h ω φ)) P := by
  have hm := hh.measurable_apply φ
  have h1 : Integrable (fun x : ℝ => Real.exp (b * x)) (gaussianReal 0 (covBil φ φ).toNNReal) :=
    integrable_exp_mul_gaussianReal b
  rw [← hh.map_apply_eq φ] at h1
  exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1 h1

/-- `E e^{b h(φ)} = e^{b² Var h(φ) / 2}`. -/
theorem IsCovField.integral_exp_apply (hh : IsCovField h P) (φ : TestRd d) (b : ℝ) :
    ∫ ω, Real.exp (b * h ω φ) ∂P = Real.exp (b ^ 2 * covBil φ φ / 2) := by
  have hL : HasLaw (fun ω => h ω φ) (gaussianReal 0 (covBil φ φ).toNNReal) P :=
    ⟨(hh.measurable_apply φ).aemeasurable, hh.map_apply_eq φ⟩
  have := mgf_gaussianReal hL b
  unfold mgf at this
  rw [Real.coe_toNNReal _ (hh.covBil_self_nonneg φ)] at this
  rw [show (fun ω => Real.exp (b * h ω φ)) = fun ω => Real.exp (b * h ω φ) from rfl]
  simp only [mul_comm b] at this ⊢
  rw [this]
  congr 1
  ring

theorem IsCovField.memLp_apply (hh : IsCovField h P) (φ : TestRd d) : MemLp (fun ω => h ω φ) 2 P :=
  (hh.hasGaussianLaw φ).memLp_two

/-- `covBil` is the covariance, so it is bilinear. -/
theorem IsCovField.covBil_add_left (hh : IsCovField h P) (φ ψ χ : TestRd d) :
    covBil (φ + ψ) χ = covBil φ χ + covBil ψ χ := by
  have := hh.isProb
  rw [← hh.cov, ← hh.cov, ← hh.cov]
  simp only [map_add]
  exact covariance_add_left (hh.memLp_apply φ) (hh.memLp_apply ψ) (hh.memLp_apply χ)

theorem IsCovField.covBil_comm (hh : IsCovField h P) (φ ψ : TestRd d) : covBil φ ψ = covBil ψ φ := by
  rw [← hh.cov, ← hh.cov, covariance_comm]

theorem IsCovField.covBil_add_add (hh : IsCovField h P) (φ ψ : TestRd d) :
    covBil (φ + ψ) (φ + ψ) = covBil φ φ + 2 * covBil φ ψ + covBil ψ ψ := by
  rw [hh.covBil_add_left, hh.covBil_comm φ (φ + ψ), hh.covBil_comm ψ (φ + ψ), hh.covBil_add_left, hh.covBil_add_left,
    hh.covBil_comm ψ φ]
  ring

/-- `E[e^{b h(φ)} e^{b h(ψ)}]`. -/
theorem IsCovField.integral_exp_mul_exp (hh : IsCovField h P) (φ ψ : TestRd d) (b : ℝ) :
    ∫ ω, Real.exp (b * h ω φ) * Real.exp (b * h ω ψ) ∂P =
      Real.exp (b ^ 2 * (covBil φ φ + 2 * covBil φ ψ + covBil ψ ψ) / 2) := by
  rw [← hh.covBil_add_add, ← hh.integral_exp_apply]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [map_add]
  rw [← Real.exp_add]
  congr 1
  ring

theorem IsCovField.integrable_exp_mul_exp (hh : IsCovField h P) (φ ψ : TestRd d) (b : ℝ) :
    Integrable (fun ω => Real.exp (b * h ω φ) * Real.exp (b * h ω ψ)) P := by
  refine (hh.integrable_exp_apply (φ + ψ) b).congr (ae_of_all _ fun ω => ?_)
  simp only [map_add]
  rw [← Real.exp_add]
  congr 1
  ring

/-! ### The field at the mollifier -/

/-- `Cov(h(ρ_s(x-·)), h(ρ_t(y-·)))`. -/
theorem covBil_mollTest {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Rd d) :
    covBil (mollTest s x) (mollTest t y) =
      logCovRd (mollTest s x) (mollTest t y) - sphA (mollTest s x) - sphA (mollTest t y) + kappaSphere d := by
  unfold covBil
  rw [integral_mollTest hs, integral_mollTest ht]
  ring

/-- `Var h^{(δ)}(x) = -log δ + κ_ρ - 2 A_δ(x) + κ_σ`. -/
theorem covBil_mollTest_self (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    covBil (mollTest δ x) (mollTest δ x) = -Real.log δ + kappaMoll d - 2 * sphA (mollTest δ x) + kappaSphere d := by
  rw [covBil_mollTest hδ hδ, logCovRd_mollTest_self hd hδ]
  ring

/-- The function `n_δ` of T3: the mean density of `μ^δ`. -/
noncomputable def nnK (β δ : ℝ) (x : Rd d) : ℝ := Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * sphA (mollTest δ x))

/-- The exponent of the second moment: `E[D_s(x) D_t(y)] = exp(aK)`. -/
noncomputable def aK (β s t : ℝ) (x y : Rd d) : ℝ :=
  3 * β ^ 2 * kappaSphere d - 2 * β ^ 2 * sphA (mollTest s x) - 2 * β ^ 2 * sphA (mollTest t y) +
    β ^ 2 * logCovRd (mollTest s x) (mollTest t y)

/-- `E D_δ(x) = n_δ(x)` (T3, proof of Lemma 4.C). -/
theorem IsCovField.integral_gmcDens (hd : 1 ≤ d) (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    ∫ ω, gmcDens β (h ω) δ x ∂P = nnK β δ x := by
  unfold gmcDens mollField gmcConst nnK
  rw [integral_const_mul, hh.integral_exp_apply, covBil_mollTest_self hd hδ, Real.rpow_def_of_pos hδ,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The second moment of the density. -/
theorem IsCovField.integral_gmcDens_mul (hd : 1 ≤ d) (hh : IsCovField h P) (β : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Rd d) : ∫ ω, gmcDens β (h ω) s x * gmcDens β (h ω) t y ∂P = Real.exp (aK β s t x y) := by
  have e : ∀ ω, gmcDens β (h ω) s x * gmcDens β (h ω) t y =
      (gmcConst d β * s ^ (β ^ 2 / 2) * (gmcConst d β * t ^ (β ^ 2 / 2))) *
        (Real.exp (β * h ω (mollTest s x)) * Real.exp (β * h ω (mollTest t y))) := fun ω => by
    unfold gmcDens mollField
    ring
  simp_rw [e]
  rw [integral_const_mul, hh.integral_exp_mul_exp, covBil_mollTest_self hd hs, covBil_mollTest_self hd ht,
    covBil_mollTest hs ht]
  unfold gmcConst aK
  rw [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem IsCovField.integrable_gmcDens_mul (hh : IsCovField h P) (β : ℝ) {s t : ℝ} (x y : Rd d) :
    Integrable (fun ω => gmcDens β (h ω) s x * gmcDens β (h ω) t y) P := by
  have e : ∀ ω, gmcDens β (h ω) s x * gmcDens β (h ω) t y =
      (gmcConst d β * s ^ (β ^ 2 / 2) * (gmcConst d β * t ^ (β ^ 2 / 2))) *
        (Real.exp (β * h ω (mollTest s x)) * Real.exp (β * h ω (mollTest t y))) := fun ω => by
    unfold gmcDens mollField
    ring
  simp_rw [e]
  exact (hh.integrable_exp_mul_exp _ _ β).const_mul _

theorem IsCovField.integrable_gmcDens (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (x : Rd d) :
    Integrable (fun ω => gmcDens β (h ω) δ x) P := by
  unfold gmcDens mollField
  exact (hh.integrable_exp_apply _ β).const_mul _

/-- `(ω, x) ↦ D_δ(ω, x)` is jointly measurable. -/
theorem IsCovField.measurable_gmcDens (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : Ω × Rd d => gmcDens β (h p.1) δ p.2 := by
  unfold gmcDens
  have h1 := (measurable_mollField_uncurry (d := d) hδ).comp
    ((hh.measurable.comp measurable_fst).prodMk measurable_snd)
  exact measurable_const.mul ((h1.const_mul β).exp)

/-! ### The second difference of the kernel -/

theorem logCovRd_mollDiff_left (hd : 1 ≤ d) (s t : ℝ) (x : Rd d) (ψ : TestRd d) :
    logCovRd (mollDiff s t x) ψ = logCovRd (mollTest s x) ψ - logCovRd (mollTest t x) ψ := by
  have := markov_logCovRd_sub_const_mul_left hd (mollTest s x) (mollTest t x) ψ 1
  rw [one_smul, one_mul] at this
  exact this

theorem logCovRd_mollDiff_right (hd : 1 ≤ d) (s t : ℝ) (y : Rd d) (φ : TestRd d) :
    logCovRd φ (mollDiff s t y) = logCovRd φ (mollTest s y) - logCovRd φ (mollTest t y) := by
  rw [markov_logCovRd_comm hd, logCovRd_mollDiff_left hd, markov_logCovRd_comm hd _ φ, markov_logCovRd_comm hd _ φ]

/-- `B(η^x, η^y)` is the second difference of `B`. -/
theorem logCovRd_mollDiff_mollDiff (hd : 1 ≤ d) (s t : ℝ) (x y : Rd d) :
    logCovRd (mollDiff s t x) (mollDiff s t y) =
      logCovRd (mollTest s x) (mollTest s y) - logCovRd (mollTest s x) (mollTest t y) -
        logCovRd (mollTest t x) (mollTest s y) + logCovRd (mollTest t x) (mollTest t y) := by
  rw [logCovRd_mollDiff_left hd, logCovRd_mollDiff_right hd, logCovRd_mollDiff_right hd]
  ring

/-- `sphA` of the difference. -/
theorem sphA_mollDiff (hd : 2 ≤ d) (s t : ℝ) (x : Rd d) :
    sphA (mollDiff s t x) = sphA (mollTest s x) - sphA (mollTest t x) := by
  rw [sphA_eq_integral hd, sphA_eq_integral hd, sphA_eq_integral hd]
  have hc := continuous_sphPot hd
  have i1 : Integrable fun v => mollTest s x v * sphPot d v :=
    ((mollTest s x).continuous.mul hc).integrable_of_hasCompactSupport (mollTest s x).hasCompactSupport.mul_right
  have i2 : Integrable fun v => mollTest t x v * sphPot d v :=
    ((mollTest t x).continuous.mul hc).integrable_of_hasCompactSupport (mollTest t x).hasCompactSupport.mul_right
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [mollDiff_apply]
  ring

end GMCTilings
