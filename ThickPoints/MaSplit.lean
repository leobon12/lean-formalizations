import ThickPoints.MaEnv

/-!
# Step H7, part 4: conditioning on all gradients

`coef h i w ∈ ℝ^m` is the regression coefficient of `Z_i(jw)` on `G_i = g_i(0)`, and `rest h i ω w = Z_i(jw) - ⟨coef h i w, G_i⟩`.
The rests are continuous in `w` and independent of `(G_l)_l`, and independent for different `i`. So `Z_i(j w_i(G))` may be integrated
with the values of `G` frozen (`split_bound`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace ENNReal

namespace ThickPoints.Ma
open RT7 (lin ell phi walk BandSystem)

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ}
  {ℓ₀ σ M : ℝ} {Z : ℕ → Space d → Ω → ℝ} {g : ℕ → Space d → Ω → Space m}

section Basic
omit [IsProbabilityMeasure P]

lemma lin_Z (_h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (x : Space d) : lin Z g (i, x, 1, 0) = Z i x := by
  funext ω; simp [lin]
lemma lin_g (_h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (x : Space d) (t : Space m) :
    lin Z g (i, x, 0, t) = fun ω => ⟪t, g i x ω⟫ := by funext ω; simp [lin]

variable (h : BandSystem P j J ℓ₀ σ M Z g)
include h

lemma gauss_lin (p : ℕ × Space d × ℝ × Space m) : HasGaussianLaw (lin Z g p) P := h.gauss.hasGaussianLaw_eval p
lemma gauss_Z (i : ℕ) (x : Space d) : HasGaussianLaw (Z i x) P := by rw [← lin_Z h]; exact gauss_lin h _
lemma gauss_g (i : ℕ) (x : Space d) (t : Space m) : HasGaussianLaw (fun ω => ⟪t, g i x ω⟫) P := by
  rw [← lin_g h]; exact gauss_lin h _
lemma mean_Z (i : ℕ) (x : Space d) : ∫ ω, Z i x ω ∂P = 0 := by rw [← lin_Z h]; exact h.mean _
lemma mean_g (i : ℕ) (x : Space d) (t : Space m) : ∫ ω, ⟪t, g i x ω⟫ ∂P = 0 := by
  have := h.mean (i, x, 0, t); rwa [lin_g h] at this

end Basic

/-- The covariance of the gradient at one point. -/
lemma cov_g (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (x : Space d) (t t' : Space m) :
    cov[fun ω => ⟪t, g i x ω⟫, fun ω => ⟪t', g i x ω⟫; P] = σ ^ 2 * ⟪t, t'⟫ := by
  have h1 := variance_add (gauss_g h i x t).memLp_two (gauss_g h i x t').memLp_two
  have h2 : ((fun ω => ⟪t, g i x ω⟫) + fun ω => ⟪t', g i x ω⟫) = fun ω => ⟪t + t', g i x ω⟫ := by
    funext ω; simp [inner_add_left]
  rw [h2, h.varG, h.varG, h.varG, norm_add_sq_real] at h1
  linarith

/-- The regression coefficient of `Z_i(jw)` on the gradient `g_i(0)`. -/
def coef (_h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (w : Space m) : Space m :=
  WithLp.toLp 2 fun k => (σ ^ 2)⁻¹ * cov[fun ω => ⟪EuclideanSpace.single k (1 : ℝ), g i 0 ω⟫, Z i (j w); P]

lemma inner_coef (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (w t : Space m) :
    ⟪t, coef h i w⟫ = (σ ^ 2)⁻¹ * cov[fun ω => ⟪t, g i 0 ω⟫, Z i (j w); P] := by
  have h1 : (fun ω => ⟪t, g i 0 ω⟫) = fun ω => ∑ k, t k * ⟪EuclideanSpace.single k (1 : ℝ), g i 0 ω⟫ := by
    funext ω
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h1, covariance_fun_sum_left (fun k => (gauss_g h i 0 _).memLp_two.const_mul _) (gauss_Z h i _).memLp_two, Finset.mul_sum]
  simp only [covariance_const_mul_left, coef, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma continuous_coef (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) : Continuous (coef h i) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_const.mul ?_)
  refine continuous_cov (Y := fun w => Z i (j w)) (gauss_g h i 0 _) (mean_g h i 0 _) (fun w => gauss_Z h i _) (fun w => ?_)
    (fun w => mean_Z h i _) fun ω => (h.contZ i ω).comp j.continuous
  have := h.gauss.hasGaussianLaw_fun_add (s := (i, 0, 0, EuclideanSpace.single k (1 : ℝ))) (t := (i, j w, 1, 0))
  simpa [lin_Z h, lin_g h] using this

/-- The part of `Z_i(jw)` which is not explained by the gradient at `0`. -/
def rest (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (ω : Ω) : C(Space m, ℝ) :=
  ⟨fun w => Z i (j w) ω - ⟪coef h i w, g i 0 ω⟫, ((h.contZ i ω).comp j.continuous).sub
    ((continuous_coef h i).inner continuous_const)⟩

lemma rest_eq (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (w : Space m) :
    (fun ω => rest h i ω w) = fun ω => 1 * lin Z g (i, j w, 1, 0) ω + (-1) * lin Z g (i, 0, 0, coef h i w) ω := by
  funext ω; rw [lin_Z h, lin_g h]; simp [rest]; ring

lemma measurable_rest_eval (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (w : Space m) : Measurable fun ω => rest h i ω w := by
  rw [rest_eq]; exact ((measurable_lin h _).const_mul _).add ((measurable_lin h _).const_mul _)

lemma measurable_rest (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) : Measurable (rest h i) :=
  ContinuousMap.measurable_iff_eval.2 fun w => measurable_rest_eval h i w

lemma gauss_rest (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (w : Space m) : HasGaussianLaw (fun ω => rest h i ω w) P := by
  rw [rest_eq]
  exact (pair_process h.gauss (S := Unit) (fun _ => 1) (fun _ => -1) (fun _ => (i, j w, 1, 0))
    (fun _ => (i, 0, 0, coef h i w))).hasGaussianLaw_eval ()

lemma mean_rest (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (w : Space m) : ∫ ω, rest h i ω w ∂P = 0 := by
  rw [rest_eq, integral_add ((gauss_lin h _).integrable.const_mul _) ((gauss_lin h _).integrable.const_mul _),
    integral_const_mul, integral_const_mul, h.mean, h.mean]
  simp

/-- The rests are uncorrelated with all gradients at `0`. -/
lemma cov_rest (h : BandSystem P j J ℓ₀ σ M Z g) (hσ : 0 < σ) (l i : ℕ) (t w : Space m) :
    cov[fun ω => ⟪t, g l 0 ω⟫, fun ω => rest h i ω w; P] = 0 := by
  have h1 : (fun ω => rest h i ω w) = fun ω => Z i (j w) ω - ⟪coef h i w, g i 0 ω⟫ := rfl
  rw [h1, covariance_fun_sub_right (gauss_g h _ _ _).memLp_two (gauss_Z h _ _).memLp_two (gauss_g h _ _ _).memLp_two]
  rcases eq_or_ne l i with rfl | hli
  · rw [cov_g h, inner_coef]; field_simp; ring
  · have h2 := h.uncorr l i hli 0 (j w) 0 1 t 0
    have h3 := h.uncorr l i hli 0 0 0 0 t (coef h i w)
    rw [lin_Z h, lin_g h] at h2
    rw [lin_g h, lin_g h] at h3
    rw [h2, h3, sub_zero]

lemma var_rest (h : BandSystem P j J ℓ₀ σ M Z g) (hσ : 0 < σ) (i : ℕ) (w : Space m) :
    Var[fun ω => rest h i ω w; P] ≤ J * Real.log 2 := by
  have h1 := variance_add (gauss_g h i 0 (coef h i w)).memLp_two (gauss_rest h i w).memLp_two
  rw [cov_rest h hσ] at h1
  have h2 : ((fun ω => ⟪coef h i w, g i 0 ω⟫) + fun ω => rest h i ω w) = Z i (j w) := by funext ω; simp [rest]
  rw [h2, h.varZ] at h1
  linarith [variance_nonneg (fun ω => ⟪coef h i w, g i 0 ω⟫) P]

/-- **All gradients at `0` are independent of all rests.** -/
theorem indep_rest (h : BandSystem P j J ℓ₀ σ M Z g) (hσ : 0 < σ) :
    IndepFun (fun ω l => g l 0 ω) (fun ω i => rest h i ω) P := by
  let X : ℕ × Space m → Ω → ℝ := fun p ω => ⟪p.2, g p.1 0 ω⟫
  let Y : ℕ × Space m → Ω → ℝ := fun p ω => rest h p.1 ω p.2
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    have h1 := pair_process h.gauss (S := (ℕ × Space m) ⊕ (ℕ × Space m)) (Sum.elim (fun _ => 1) fun _ => 1) (Sum.elim (fun _ => 0) fun _ => -1)
      (Sum.elim (fun p => (p.1, 0, 0, p.2)) fun p => (p.1, j p.2, 1, 0)) (Sum.elim (fun p => (p.1, 0, 0, p.2)) fun p => (p.1, 0, 0, coef h p.1 p.2))
    convert h1 using 1
    funext s
    rcases s with p | p
    · funext ω; simp [X, lin]
    · exact rest_eq h p.1 p.2
  have h2 : IndepFun (fun ω p => X p ω) (fun ω p => Y p ω) P := hXY.indepFun_of_covariance_eq_zero
    (fun p => (h.measG _ _).const_inner.aemeasurable) (fun p => (measurable_rest_eval h _ _).aemeasurable)
    fun p q => cov_rest h hσ p.1 q.1 p.2 q.2
  let D : (ℕ × Space m → ℝ) → ℕ → Space m := fun u l => WithLp.toLp 2 fun k => u (l, EuclideanSpace.single k 1)
  have hD : Measurable D := measurable_pi_iff.2 fun l =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have h3 := h2.comp hD measurable_id
  refine indep_paths (Y := fun i ω => rest h i ω) ?_
  have h4 : (fun ω l => g l 0 ω) = D ∘ fun ω p => X p ω := by
    funext ω l; ext k
    simp [D, X, EuclideanSpace.inner_single_left]
  rw [h4]; exact h3

/-- The exponential moment of the rests at deterministic points. -/
theorem exp_rest (h : BandSystem P j J ℓ₀ σ M Z g) (hσ : 0 < σ) (lam : ℝ) (n : ℕ) (v : ℕ → Space m) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, rest h i ω (v i))) ∂P ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * (J * Real.log 2) / 2)) ^ n := by
  have h1 : iIndepFun (fun i ω => ENNReal.ofReal (Real.exp (lam * rest h i ω (v i)))) P := by
    have hm : ∀ i, Measurable fun e : C(Space d, ℝ × Space m) =>
        ENNReal.ofReal (Real.exp (lam * ((e (j (v i))).1 - ⟪coef h i (v i), (e 0).2⟫))) := fun i => by
      have a1 : Measurable fun e : C(Space d, ℝ × Space m) => (e (j (v i))).1 := measurable_fst.comp (ContinuousMap.measurable_eval _)
      have a2 : Measurable fun e : C(Space d, ℝ × Space m) => (e 0).2 := measurable_snd.comp (ContinuousMap.measurable_eval _)
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((a1.sub a2.const_inner).const_mul _))
    exact (indep_env h).comp _ hm
  have h2 : ∀ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, rest h i ω (v i))) =
      ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (lam * rest h i ω (v i))) := fun ω => by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  simp_rw [h2]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ h1 fun i =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_rest_eval h i _).const_mul _))]
  refine (Finset.prod_le_pow_card _ _ _ fun i _ => ?_).trans_eq (by rw [Finset.card_range])
  rw [lintegral_exp (gauss_rest h i (v i)) (mean_rest h i (v i)) lam]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (var_rest h hσ i (v i)) (sq_nonneg lam)
  linarith

/-- **Conditioning on all gradients**: the points `w_i` may depend on all gradients at `0`. -/
theorem split_bound (h : BandSystem P j J ℓ₀ σ M Z g) (hσ : 0 < σ) (lam : ℝ) (n : ℕ) {w : ℕ → (ℕ → Space m) → Space m}
    (hw : ∀ i, Measurable (w i)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, Z i (j (w i fun l => g l 0 ω)) ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * (J * Real.log 2) / 2)) ^ n *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, ⟪coef h i (w i fun l => g l 0 ω), g i 0 ω⟫)) ∂P := by
  let A : (ℕ → Space m) → ℝ≥0∞ := fun γ => ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, ⟪coef h i (w i γ), γ i⟫))
  let B : (ℕ → Space m) × (ℕ → C(Space m, ℝ)) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, p.2 i (w i p.1)))
  have hA : Measurable A := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _ fun i _ => ?_).const_mul _))
    exact ((continuous_coef h i).measurable.comp (hw i)).inner (measurable_pi_apply i)
  have hB : Measurable B := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _ fun i _ => ?_).const_mul _))
    exact Hd.measurable_evalAt.comp (((hw i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hG : Measurable fun ω l => g l 0 ω := measurable_pi_iff.2 fun l => h.measG l 0
  have h1 : ∀ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, Z i (j (w i fun l => g l 0 ω)) ω)) =
      (fun p => A p.1 * B p) (fun l => g l 0 ω, fun i => rest h i ω) := fun ω => by
    simp only [A, B]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
    simp [rest]
  simp_rw [h1]
  have hAG : Measurable fun ω => ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range n, ⟪coef h i (w i fun l => g l 0 ω), g i 0 ω⟫)) :=
    hA.comp hG
  have hAB : Measurable fun p : (ℕ → Space m) × (ℕ → C(Space m, ℝ)) => A p.1 * B p := (hA.comp measurable_fst).mul hB
  rw [lintegral_indep hG (measurable_pi_iff.2 (measurable_rest h)) (indep_rest h hσ) hAB,
    ← lintegral_const_mul _ hAG]
  refine lintegral_mono fun ω => ?_
  simp only
  have hBG : Measurable fun ω' => B (fun l => g l 0 ω, fun i => rest h i ω') :=
    hB.comp (measurable_const.prodMk (measurable_pi_iff.2 (measurable_rest h)))
  rw [lintegral_const_mul _ hBG, mul_comm]
  exact mul_le_mul_left (exp_rest h hσ lam n fun i => w i fun l => g l 0 ω) _

end ThickPoints.Ma
