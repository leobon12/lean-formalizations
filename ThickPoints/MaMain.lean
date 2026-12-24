import ThickPoints.MaSplit

/-!
# Step H7: one starting point

For a band system, `n ≤ N` and the walk from `x₀`: `P(∑_{i<n} Z_i(X_N) ≤ η n √m) ≤ e^{-a η m n}`, if the one-band estimate `Good` holds.
Route: the law of the values seen from the walk (`walk_law`, by H5), conditioning on all gradients at once (`split_bound`),
the deterministic estimate (`main_ineq`), independence of the gradients, and Markov's inequality.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace ENNReal

namespace ThickPoints.Ma
open RT7 (lin ell phi psi walk BandSystem Good)

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ}
  {ℓ₀ σ M : ℝ} {Z : ℕ → Space d → Ω → ℝ} {g : ℕ → Space d → Ω → Space m}

/-- The weight of one band as a function of its gradient. -/
def weight (m : ℕ) (b δ : ℝ) (x : Space m) : ℝ := Real.exp (-(b * m * psi δ (‖x‖ / √m)))

lemma measurable_weight (b δ : ℝ) : Measurable (weight m b δ) := by
  unfold weight psi; fun_prop

lemma integrable_weight {b δ : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ) :
    Integrable (fun x => weight m b δ (σ • x)) (stdGaussian (Space m)) := by
  refine (integrable_exp_norm (b * m * δ * (σ / √m))).mono'
    ((measurable_weight b δ).comp (measurable_const_smul σ)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul, Real.norm_of_nonneg hσ]
  refine Real.exp_le_exp.2 ?_
  have h1 : 0 ≤ b * m * ((σ * ‖x‖ / √m) ^ 2 / (1 + σ * ‖x‖ / √m)) := by positivity
  have h2 : -(b * m * psi δ (σ * ‖x‖ / √m)) = b * m * δ * (σ / √m) * ‖x‖ - b * m * ((σ * ‖x‖ / √m) ^ 2 / (1 + σ * ‖x‖ / √m)) := by
    unfold psi; ring
  linarith

/-- The gradients at `0` are independent with the law of `σ N`. -/
lemma prod_weight (h : BandSystem P j J ℓ₀ σ M Z g) (hσ : 0 < σ) {b : ℝ} (hb : 0 ≤ b) (δ : ℝ) (n : ℕ) :
    ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal (weight m b δ (g i 0 ω)) ∂P =
      ENNReal.ofReal (∫ x, weight m b δ (σ • x) ∂(stdGaussian (Space m))) ^ n := by
  have hF : Measurable fun x : Space m => ENNReal.ofReal (weight m b δ x) := ENNReal.measurable_ofReal.comp (measurable_weight b δ)
  have h1 : iIndepFun (fun i ω => ENNReal.ofReal (weight m b δ (g i 0 ω))) P :=
    (indep_env h).comp (fun _ e => ENNReal.ofReal (weight m b δ (e 0).2)) fun _ =>
      hF.comp (measurable_snd.comp (ContinuousMap.measurable_eval _))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ h1 fun i => hF.comp (h.measG i 0)]
  refine (Finset.prod_congr rfl fun i _ => ?_).trans (by rw [Finset.prod_const, Finset.card_range])
  rw [← lintegral_map (μ := P) hF (h.measG i 0), map_eq_std (h.measG i 0) (gauss_g h i 0) (mean_g h i 0) (h.varG i 0),
    lintegral_map hF (measurable_const_smul σ),
    ofReal_integral_eq_lintegral_ofReal (integrable_weight hb hσ.le) (ae_of_all _ fun x => (Real.exp_pos _).le)]

/-- The exponential moment of the sum of the first `n` bands at the later position. -/
theorem exp_moment (hm : 1 ≤ m) (hJ : 1 ≤ J) (h0 : 0 < ℓ₀) (hσ : 0 < σ) (hM : 0 < M) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (h : BandSystem P j J ℓ₀ σ M Z g) {n N : ℕ} (hn : n ≤ N) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(a * √m) * ∑ i ∈ Finset.range n, Z i (j (later J ℓ₀ θ N i fun l => g l 0 ω)) ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (a ^ 2 * m * (J * Real.log 2) / 2) *
        ∫ x : Space m, Real.exp (-(a * θ * m * psi (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) (σ * ‖x‖ / √m))) ∂(stdGaussian (Space m))) ^ n := by
  set δ := 2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ with hδ
  refine (split_bound h hσ (-(a * √m)) n fun i => (continuous_later J ℓ₀ θ N i).measurable).trans ?_
  have h1 : (-(a * √(m : ℝ))) ^ 2 * (J * Real.log 2) / 2 = a ^ 2 * m * (J * Real.log 2) / 2 := by
    rw [neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h2 : ∀ x : Space m, Real.exp (-(a * θ * m * psi δ (σ * ‖x‖ / √m))) = weight m (a * θ) δ (σ • x) := fun x => by
    rw [weight, norm_smul, Real.norm_of_nonneg hσ.le]
  simp_rw [h2]
  rw [h1, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, ← prod_weight h hσ (by positivity) δ n]
  refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun i hi => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  set γ : ℕ → Space m := fun l => g l 0 ω with hγ
  have hℓ := ell_pos (J := J) h0 i
  have h3 := main_ineq hm hJ h0 hθ hσ hM ((Finset.mem_range.1 hi).trans_le hn) γ (A := ⟪coef h i (later J ℓ₀ θ N i γ), γ i⟫) (by
    rw [real_inner_comm, inner_coef]
    have h4 := h.cross i 0 (γ i) (later J ℓ₀ θ N i γ)
    rw [zero_add] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (σ ^ 2)⁻¹)
    rw [← abs_of_pos (by positivity : (0 : ℝ) < (σ ^ 2)⁻¹), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (σ ^ 2)⁻¹)] at h5
    have e1 : (σ ^ 2)⁻¹ * (cov[fun ω => ⟪γ i, g i 0 ω⟫, Z i (j (later J ℓ₀ θ N i γ)); P] -
        σ ^ 2 / ell J ℓ₀ i * ⟪γ i, later J ℓ₀ θ N i γ⟫) =
        (σ ^ 2)⁻¹ * cov[fun ω => ⟪γ i, g i 0 ω⟫, Z i (j (later J ℓ₀ θ N i γ)); P] -
          ⟪γ i, later J ℓ₀ θ N i γ⟫ / ell J ℓ₀ i := by field_simp
    have e2 : (σ ^ 2)⁻¹ * (σ * M * ‖γ i‖ * ‖later J ℓ₀ θ N i γ‖ ^ 2 / (2 * ell J ℓ₀ i ^ 2)) =
        M * ‖γ i‖ * ‖later J ℓ₀ θ N i γ‖ ^ 2 / (2 * σ * ell J ℓ₀ i ^ 2) := by field_simp
    rwa [e1, e2] at h5)
  have h6 := mul_le_mul_of_nonneg_left h3 ha.le
  have h7 : g i 0 ω = γ i := rfl
  rw [h7]
  linarith

/-- **H7** on any probability space, and without the bound `θ ≤ 1/4`, `η > 0`. -/
theorem one_point (hm : 1 ≤ m) (hJ : 1 ≤ J) (h0 : 0 < ℓ₀) (hσ : 0 < σ) (hM : 0 < M) {θ η a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (h : BandSystem P j J ℓ₀ σ M Z g) (hG : Good σ M J m θ η a) (x₀ : Space d) {n N : ℕ} (hn : n ≤ N) :
    P {ω | ∑ i ∈ Finset.range n, Z i (walk j J ℓ₀ θ g x₀ ω N) ω ≤ η * n * √m} ≤ ENNReal.ofReal (Real.exp (-(a * η * m * n))) := by
  rw [walk_law h θ x₀ hn]
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, Z i (j (later J ℓ₀ θ N i fun l => g l 0 ω)) ω with hS
  have hSm : Measurable S := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable fun ω => j (later J ℓ₀ θ N i fun l => g l 0 ω) :=
      (j.continuous.comp (continuous_later J ℓ₀ θ N i)).measurable.comp (measurable_pi_iff.2 fun l => h.measG l 0)
    have h2 : Measurable fun ω => env h i ω (j (later J ℓ₀ θ N i fun l => g l 0 ω)) :=
      Hd.measurable_evalAt.comp (h1.prodMk (measurable_env h i))
    exact h2.fst
  have hmm : √(m : ℝ) * √m = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(a * √m) * S ω)) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hSm.const_mul _))
  have h1 : P {ω | S ω ≤ η * n * √m} ≤ P {ω | ENNReal.ofReal (Real.exp (-(a * η * m * n))) ≤ f ω} := by
    refine measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := mul_le_mul_of_nonneg_left (show S ω ≤ η * n * √m from hω) (by positivity : 0 ≤ a * √(m : ℝ))
    have h3 : a * √(m : ℝ) * (η * n * √m) = a * η * (√m * √m) * n := by ring
    rw [h3, hmm] at h2; linarith
  have h2 := mul_meas_ge_le_lintegral₀ (μ := P) hfm.aemeasurable (ENNReal.ofReal (Real.exp (-(a * η * m * n))))
  have h3 : ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal (Real.exp (-(2 * a * η * m))) ^ n :=
    (exp_moment hm hJ h0 hσ hM hθ ha h hn).trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hG) n)
  have h4 : ENNReal.ofReal (Real.exp (-(2 * a * η * m))) ^ n =
      ENNReal.ofReal (Real.exp (-(a * η * m * n))) * ENNReal.ofReal (Real.exp (-(a * η * m * n))) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  rw [h4] at h3
  refine h1.trans ?_
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 (h2.trans h3)

/-- **H7.** -/
theorem main_H7 : RT7.StH7 := by
  intro d m hm Ω _ P _ j J ℓ₀ σ M θ η a Z g hJ h0 hσ hM hθ _ _ ha h hG x₀ n N hn
  exact one_point hm hJ h0 hσ hM hθ ha h hG x₀ hn

end ThickPoints.Ma
