import LFPPSmallDisorder.Defs.Guerra
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Matrix.Spectrum

/-!
# U5 — the Gaussian cavity recursion on a separated point set (cube–Jensen)

For an `η`-separated point set `pt : ι → ℝ^D` (in the sup-norm sense of `hsep`), a symmetric
`X` with `X - (Σ_{j ≥ 1} m_j γ_j) I` positive definite, masses `0 = m₀ < m₁, …, m_k` and
`γ_l ≥ 0`, the nested functional of `log Σ_i η^D e^{-⟨p_i, X p_i⟩/2} e^{x_i}` over the Gram levels
`γ_l ⟨p_i, p_j⟩` is bounded by the closed-form quadratic-exponential (Parisi-type) value plus the
cube–Jensen error `tr X · η² / 24` (`LFPPSmallDisorder.P_U5_cavity_cube`).

**Proof.**
* Part A: `∫ exp (a t² + b t + c) dN(0,1) = (1 - 2a)^{-1/2} exp (c + b²/(2(1 - 2a)))`
  (`integral_exp_quad_std`, from `integral_gaussian` by completing the square) and its products on
  `Fin D → ℝ` (`integral_prod_exp_quad`, `integral_prod_exp_lin`, `integral_sum_sq`).
* Part B: `N(0, γ · gram q)` is the image of the standard Gaussian on `Fin D → ℝ` under
  `ζ ↦ (⟨q_i, √γ ζ⟩)_i` (`mvG_gram`, characteristic functions), so every level is computed on the
  lifted space, where the levels act by translation `h ↦ h + √γ ζ` (`nestStep_Qmap`).
* Part C: Jensen on disjoint open cubes `p_i + (-η/2, η/2)^D`, pointwise in the field, in the
  tangent-line form `e^{φ(p) - s}(1 + φ(x) - φ(p) + s) ≤ e^{φ(x)}`, `s = tr X η²/24` being the exact
  second-moment defect of the uniform law on the cube (`cube_one`, `cube_sum`). No Riemann sum.
* Part D: with `X = U diag(λ) Uᵀ` (`Matrix.IsHermitian.spectral_theorem`), the Lebesgue integral
  `∫ e^{-⟨x, X x⟩/2 + ⟨x, U h⟩} dx = Π_c √(2π/λ_c) e^{h_c²/(2λ_c)}`
  (`OrthDiag.lebesgue`, change of variables `Real.map_matrix_volume_pi_eq_smul_volume_pi`), and the
  determinant / inverse-trace identities (`OrthDiag.det`, `OrthDiag.trace_inv`).
* Parts E, F: the invariant `Bnd` (affine lower bound, diagonal quadratic upper bound in the rotated
  coordinates `h`, measurability) is propagated through the levels `m > 0` by the one-dimensional
  formula (`bnd_step`: `(λ - s)⁻¹ ↦ (λ - s - mγ)⁻¹`, constant `+ (2m)⁻¹ Σ_c log ((λ_c - s)/(λ_c - s - mγ))`)
  and closed by the `m = 0` level (`bnd_zero`: `+ γ₀ Σ_c (λ_c - s₁)⁻¹ / 2`).

The hypotheses `hmm` (monotone masses) and `hm1` (`m_{k+1} = 1`) are not used.

Source: BAK5 survey U6 (`blueprint/LS-SURVEY-BAK5.md`); Ko, Lemma 3.4 (Gaussian recursion for
quadratic exponentials). Packet P-LS-U5 of `planning/PACKETS-LS.md`; node `RU:U6` (subsumes
`RU:U3`). Helpers live in `LFPPSmallDisorder.U5`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace LFPPSmallDisorder.U5

/-! ## Part A: one-dimensional and product Gaussian integrals -/

/-- `∫ exp (-a x² + b x + c) dx = √(π/a) exp (c + b²/(4a))`. -/
theorem integral_exp_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2 + b * x + c) = √(π / a) * Real.exp (c + b ^ 2 / (4 * a)) := by
  have h : ∀ x : ℝ, Real.exp (-a * x ^ 2 + b * x + c)
      = Real.exp (-a * (x - b / (2 * a)) ^ 2) * Real.exp (c + b ^ 2 / (4 * a)) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h]
  rw [integral_mul_const, integral_sub_right_eq_self (fun x => Real.exp (-a * x ^ 2)),
    integral_gaussian]

theorem integrable_exp_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 2 + b * x + c)) := by
  have h : (fun x : ℝ => Real.exp (-a * x ^ 2 + b * x + c))
      = fun x => Real.exp (-a * (x - b / (2 * a)) ^ 2) * Real.exp (c + b ^ 2 / (4 * a)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right _).mul_const _

/-- Standard Gaussian: `E exp (a t² + b t + c) = (1 - 2a)^{-1/2} exp (c + b²/(2(1 - 2a)))`. -/
theorem integral_exp_quad_std {a : ℝ} (ha : a < 1 / 2) (b c : ℝ) :
    ∫ t, Real.exp (a * t ^ 2 + b * t + c) ∂(gaussianReal 0 1)
      = (√(1 - 2 * a))⁻¹ * Real.exp (c + b ^ 2 / (2 * (1 - 2 * a))) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, smul_eq_mul]
  have h : ∀ x : ℝ, (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (a * x ^ 2 + b * x + c)
      = (√(2 * π))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2 + b * x + c) := by
    intro x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  have ha' : 0 < 1 / 2 - a := by linarith
  rw [integral_const_mul, integral_exp_quad ha']
  have h1 : 0 < 1 - 2 * a := by linarith
  have e1 : b ^ 2 / (4 * (1 / 2 - a)) = b ^ 2 / (2 * (1 - 2 * a)) := by
    congr 1; ring
  rw [e1, ← mul_assoc]
  congr 1
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem integrable_exp_quad_std {a : ℝ} (ha : a < 1 / 2) (b c : ℝ) :
    Integrable (fun t => Real.exp (a * t ^ 2 + b * t + c)) (gaussianReal 0 1) := by
  by_contra H
  have h := integral_exp_quad_std ha b c
  rw [integral_undef H] at h
  have h1 : 0 < 1 - 2 * a := by linarith
  have : 0 < (√(1 - 2 * a))⁻¹ * Real.exp (c + b ^ 2 / (2 * (1 - 2 * a))) := by positivity
  linarith

/-- Second moment of the standard Gaussian. -/
theorem integral_sq_std : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  simp at h
  exact h

theorem integrable_sq_std : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem integrable_id_std : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl


section Pi

variable {D : ℕ}

/-- The standard Gaussian on `Fin D → ℝ`. -/
abbrev piStd (D : ℕ) : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D => gaussianReal 0 1

theorem integral_eval_std (c : Fin D) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ζ, g (ζ c) ∂(piStd D) = ∫ t, g t ∂(gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) c
  rw [← hmp.map_eq, integral_map (measurable_pi_apply c).aemeasurable hg.aestronglyMeasurable]

theorem integrable_eval_std (c : Fin D) {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun ζ : Fin D → ℝ => g (ζ c)) (piStd D) :=
  (measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) c).integrable_comp_of_integrable hg

/-- One level of the recursion on quadratic exponentials, coordinatewise. -/
theorem integral_prod_exp_quad (m σ : ℝ) (α h : Fin D → ℝ) (hpos : ∀ c, 0 < 1 - m * α c * σ ^ 2) :
    Integrable (fun ζ : Fin D → ℝ => ∏ c, Real.exp (m * α c * (h c + σ * ζ c) ^ 2 / 2)) (piStd D) ∧
    ∫ ζ, ∏ c, Real.exp (m * α c * (h c + σ * ζ c) ^ 2 / 2) ∂(piStd D)
      = ∏ c, (√(1 - m * α c * σ ^ 2))⁻¹ * Real.exp (m * α c * h c ^ 2 / (2 * (1 - m * α c * σ ^ 2))) := by
  have e : ∀ c (t : ℝ), Real.exp (m * α c * (h c + σ * t) ^ 2 / 2)
      = Real.exp ((m * α c * σ ^ 2 / 2) * t ^ 2 + (m * α c * σ * h c) * t + m * α c * h c ^ 2 / 2) := by
    intro c t; congr 1; ring
  have ha : ∀ c, m * α c * σ ^ 2 / 2 < 1 / 2 := by intro c; linarith [hpos c]
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    exact Integrable.fintype_prod (f := fun c t => Real.exp ((m * α c * σ ^ 2 / 2) * t ^ 2
      + (m * α c * σ * h c) * t + m * α c * h c ^ 2 / 2)) fun c => integrable_exp_quad_std (ha c) _ _
  · simp_rw [e]
    rw [integral_fintype_prod_eq_prod (f := fun c t => Real.exp ((m * α c * σ ^ 2 / 2) * t ^ 2
      + (m * α c * σ * h c) * t + m * α c * h c ^ 2 / 2))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [integral_exp_quad_std (ha c)]
    have h1 : 1 - 2 * (m * α c * σ ^ 2 / 2) = 1 - m * α c * σ ^ 2 := by ring
    rw [h1]
    congr 2
    have := hpos c
    field_simp
    ring

/-- Exponential moments of a linear form are `≥ 1`. -/
theorem integral_prod_exp_lin (β : Fin D → ℝ) :
    Integrable (fun ζ : Fin D → ℝ => ∏ c, Real.exp (β c * ζ c)) (piStd D) ∧
    1 ≤ ∫ ζ, ∏ c, Real.exp (β c * ζ c) ∂(piStd D) := by
  have e : ∀ c (t : ℝ), Real.exp (β c * t) = Real.exp (0 * t ^ 2 + β c * t + 0) := by
    intro c t; congr 1; ring
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    exact Integrable.fintype_prod (f := fun c t => Real.exp (0 * t ^ 2 + β c * t + 0))
      fun c => integrable_exp_quad_std ha _ _
  · simp_rw [e]
    rw [integral_fintype_prod_eq_prod (f := fun c t => Real.exp (0 * t ^ 2 + β c * t + 0))]
    refine Finset.one_le_prod₀ fun c _ => ?_
    rw [integral_exp_quad_std ha]
    simp only [mul_zero, sub_zero, Real.sqrt_one, inv_one, one_mul, zero_add]
    exact Real.one_le_exp (by positivity)

/-- The `m = 0` level: second moments. -/
theorem integral_sum_sq (σ : ℝ) (α : Fin D → ℝ) :
    Integrable (fun ζ : Fin D → ℝ => ∑ c, α c * (σ * ζ c) ^ 2 / 2) (piStd D) ∧
    ∫ ζ, ∑ c, α c * (σ * ζ c) ^ 2 / 2 ∂(piStd D) = ∑ c, α c * σ ^ 2 / 2 := by
  have hi : ∀ c, Integrable (fun ζ : Fin D → ℝ => α c * (σ * ζ c) ^ 2 / 2) (piStd D) := by
    intro c
    have := integrable_eval_std (D := D) c (integrable_sq_std.const_mul (α c * σ ^ 2 / 2))
    refine this.congr (Filter.Eventually.of_forall fun ζ => ?_)
    simp only; ring
  refine ⟨integrable_finsetSum _ fun c _ => hi c, ?_⟩
  rw [integral_finsetSum _ fun c _ => hi c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_eval_std c (g := fun t => α c * (σ * t) ^ 2 / 2) (by fun_prop)]
  have : (fun t : ℝ => α c * (σ * t) ^ 2 / 2) = fun t => (α c * σ ^ 2 / 2) * t ^ 2 := by
    funext t; ring
  rw [this, integral_const_mul, integral_sq_std, mul_one]

theorem integrable_sum_lin (β : Fin D → ℝ) (b : ℝ) :
    Integrable (fun ζ : Fin D → ℝ => b + ∑ c, β c * ζ c) (piStd D) := by
  refine (integrable_const b).add (integrable_finsetSum _ fun c _ => ?_)
  exact integrable_eval_std (D := D) c (integrable_id_std.const_mul (β c))

end Pi


/-! ## Part B: lifting `N(0, γ · gram q)` to the standard Gaussian on `Fin D → ℝ` -/


section Lift

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- The Gram matrix of a family of vectors. -/
def gram (q : ι → Fin D → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => q i ⬝ᵥ q j

/-- The field `h ↦ (⟨q_i, h⟩)_i`. -/
def Qmap (q : ι → Fin D → ℝ) (h : Fin D → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => q i ⬝ᵥ h

theorem Qmap_apply (q : ι → Fin D → ℝ) (h : Fin D → ℝ) (i : ι) : Qmap q h i = q i ⬝ᵥ h := rfl

theorem Qmap_add (q : ι → Fin D → ℝ) (h h' : Fin D → ℝ) : Qmap q (h + h') = Qmap q h + Qmap q h' := by
  ext i; simp [Qmap_apply, dotProduct_add]

theorem Qmap_zero (q : ι → Fin D → ℝ) : Qmap q 0 = 0 := by
  ext i; simp [Qmap_apply]

theorem continuous_Qmap (q : ι → Fin D → ℝ) : Continuous (Qmap q) := by
  unfold Qmap
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  simp only [dotProduct]
  fun_prop

theorem posSemidef_gram (q : ι → Fin D → ℝ) : (gram q).PosSemidef := by
  have : gram q = (Matrix.of q) * (Matrix.of q).conjTranspose := by
    ext i j
    simp [gram, Matrix.mul_apply, dotProduct]
  rw [this]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The Gaussian with covariance `γ · gram q` is the image of the standard Gaussian on `Fin D → ℝ`. -/
theorem mvG_gram (q : ι → Fin D → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    multivariateGaussian 0 (γ • gram q) = (piStd D).map (fun ζ => Qmap q (√γ • ζ)) := by
  have hPSD : (γ • gram q).PosSemidef := (posSemidef_gram q).smul hγ
  have hc : Continuous (fun ζ : Fin D → ℝ => Qmap q (√γ • ζ)) :=
    (continuous_Qmap q).comp (continuous_const_smul _)
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_multivariateGaussian hPSD, charFun_apply,
    integral_map hc.aemeasurable (by fun_prop)]
  set v : Fin D → ℝ := fun c => √γ * ∑ i, x i * q i c with hv
  have key : ∀ ζ : Fin D → ℝ, inner ℝ (Qmap q (√γ • ζ)) x = ∑ c, v c * ζ c := by
    intro ζ
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hv, Qmap, dotProduct, Pi.smul_apply, smul_eq_mul, star_trivial, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have key2 : (x : ι → ℝ) ⬝ᵥ (γ • gram q).mulVec x = ∑ c, v c ^ 2 := by
    have e1 : ∀ c, v c ^ 2 = ∑ i, ∑ j, γ * (x i * q i c) * (x j * q j c) := by
      intro c
      rw [hv]
      simp only []
      rw [mul_pow, Real.sq_sqrt hγ, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, gram, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp_rw [key]
  have e1 : ∀ ζ : Fin D → ℝ, Complex.exp (((∑ c, v c * ζ c : ℝ) : ℂ) * Complex.I)
      = ∏ c, Complex.exp (((v c : ℂ) * (ζ c : ℂ)) * Complex.I) := by
    intro ζ
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod (f := fun c (t : ℝ) => Complex.exp (((v c : ℂ) * (t : ℂ)) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [key2, ← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, mul_zero, NNReal.coe_one,
    Complex.ofReal_one, one_mul]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]

end Lift


/-! ## Part C: Jensen on disjoint centred cubes -/

section Cube

variable {D : ℕ}

/-- The exponent `-⟨x, X x⟩/2 + ⟨x, g⟩`. -/
def phiQ (X : Matrix (Fin D) (Fin D) ℝ) (g x : Fin D → ℝ) : ℝ := -(x ⬝ᵥ X.mulVec x) / 2 + x ⬝ᵥ g

/-- The open cube of side `η` centred at `p`. -/
def box (p : Fin D → ℝ) (η : ℝ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun c => Set.Ioo (p c - η / 2) (p c + η / 2)

/-- The open cube of side `η` centred at `0`. -/
def box0 (D : ℕ) (η : ℝ) : Set (Fin D → ℝ) := Set.univ.pi fun _ => Set.Ioo (-(η / 2)) (η / 2)

theorem restrict_box0 (η : ℝ) :
    (volume : Measure (Fin D → ℝ)).restrict (box0 D η)
      = Measure.pi fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioo (-(η / 2)) (η / 2)) := by
  rw [volume_pi, box0, Measure.restrict_pi_pi]

theorem integrable_box0 (η : ℝ) {F : (Fin D → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F ((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) := by
  have h1 : IntegrableOn F (Set.univ.pi fun _ : Fin D => Set.Icc (-(η / 2)) (η / 2)) :=
    hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  exact h1.mono_set (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)

theorem isFiniteMeasure_box0 (η : ℝ) :
    IsFiniteMeasure ((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt (lt_of_le_of_lt (measure_mono
    (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)) ?_))
  exact (isCompact_univ_pi fun _ : Fin D => isCompact_Icc (a := -(η / 2)) (b := η / 2)).measure_lt_top

theorem int1_Ioo {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∫ t in Set.Ioo (-(η / 2)) (η / 2), t ^ n
      = ((η / 2) ^ (n + 1) - (-(η / 2)) ^ (n + 1)) / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), integral_pow]

theorem int1_zero {η : ℝ} (hη : 0 < η) : ∫ _t in Set.Ioo (-(η / 2)) (η / 2), (1 : ℝ) = η := by
  have := int1_Ioo hη 0
  simp only [pow_zero, zero_add, pow_one, Nat.cast_zero, div_one] at this
  rw [this]; ring

theorem int1_one {η : ℝ} (hη : 0 < η) : ∫ t in Set.Ioo (-(η / 2)) (η / 2), t = 0 := by
  have := int1_Ioo hη 1
  simp only [pow_one] at this
  rw [this]; ring

theorem int1_two {η : ℝ} (hη : 0 < η) : ∫ t in Set.Ioo (-(η / 2)) (η / 2), t * t = η ^ 3 / 12 := by
  have := int1_Ioo hη 2
  simp only [← sq] at this ⊢
  rw [this]; push_cast; ring

theorem box_moment0 {η : ℝ} (hη : 0 < η) :
    ∫ _u, (1 : ℝ) ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) = η ^ D := by
  rw [restrict_box0]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun (_ : Fin D) (_ : ℝ) => (1 : ℝ))
    (μ := fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioo (-(η / 2)) (η / 2)))
  simp only [Finset.prod_const_one] at this
  rw [this, int1_zero hη, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem real_univ_box0 {η : ℝ} (hη : 0 < η) :
    ((volume : Measure (Fin D → ℝ)).restrict (box0 D η)).real Set.univ = η ^ D := by
  have := box_moment0 (D := D) hη
  rw [integral_const, smul_eq_mul, mul_one] at this
  exact this

theorem box_moment1 {η : ℝ} (hη : 0 < η) (c : Fin D) :
    ∫ u, u c ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) = 0 := by
  rw [restrict_box0]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun (e : Fin D) (t : ℝ) => if e = c then t else 1)
    (μ := fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioo (-(η / 2)) (η / 2)))
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this]
  apply Finset.prod_eq_zero (Finset.mem_univ c)
  simp only [ite_true]
  exact int1_one hη

theorem box_moment2 {η : ℝ} (hη : 0 < η) (c d : Fin D) :
    ∫ u, u c * u d ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η))
      = if c = d then η ^ D * (η ^ 2 / 12) else 0 := by
  rw [restrict_box0]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun (e : Fin D) (t : ℝ) => (if e = c then t else 1) * (if e = d then t else 1))
    (μ := fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioo (-(η / 2)) (η / 2)))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this]
  split_ifs with hcd
  · subst hcd
    have e : ∀ e : Fin D, ∫ t in Set.Ioo (-(η / 2)) (η / 2),
        (if e = c then t else 1) * (if e = c then t else 1) = η * (if e = c then η ^ 2 / 12 else 1) := by
      intro e
      split_ifs with h
      · rw [int1_two hη]; ring
      · simp only [mul_one]; exact int1_zero hη
    simp_rw [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · apply Finset.prod_eq_zero (Finset.mem_univ c)
    simp only [hcd, ↓reduceIte, mul_one]
    exact int1_one hη

theorem integral_dot_box0 {η : ℝ} (hη : 0 < η) (w : Fin D → ℝ) :
    ∫ u, w ⬝ᵥ u ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun c _ => integrable_box0 η (by fun_prop)]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_const_mul, box_moment1 hη, mul_zero]

theorem integral_quad_box0 {η : ℝ} (hη : 0 < η) (X : Matrix (Fin D) (Fin D) ℝ) :
    ∫ u, u ⬝ᵥ X.mulVec u ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η))
      = η ^ D * (η ^ 2 / 12) * X.trace := by
  have e : ∀ u : Fin D → ℝ, u ⬝ᵥ X.mulVec u = ∑ c, ∑ d, X c d * (u c * u d) := by
    intro u
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => integrable_box0 η (by fun_prop)]
  have h2 : ∀ c, ∫ u, ∑ d, X c d * (u c * u d) ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η))
      = X c c * (η ^ D * (η ^ 2 / 12)) := by
    intro c
    rw [integral_finsetSum _ fun d _ => integrable_box0 η (by fun_prop)]
    simp_rw [integral_const_mul, box_moment2 hη, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  simp_rw [h2, Matrix.trace, Matrix.diag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem phiQ_add (X : Matrix (Fin D) (Fin D) ℝ) (g p u : Fin D → ℝ) :
    phiQ X g (p + u) = phiQ X g p + (u ⬝ᵥ g - (Matrix.vecMul p X ⬝ᵥ u) / 2 - (u ⬝ᵥ X.mulVec p) / 2)
      - (u ⬝ᵥ X.mulVec u) / 2 := by
  simp only [phiQ, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [Matrix.dotProduct_mulVec p X u]
  ring

theorem integral_phiQ_box0 {η : ℝ} (hη : 0 < η) (X : Matrix (Fin D) (Fin D) ℝ) (g p : Fin D → ℝ) :
    ∫ u, phiQ X g (p + u) ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η))
      = η ^ D * (phiQ X g p - X.trace * η ^ 2 / 24) := by
  have := isFiniteMeasure_box0 (D := D) η
  simp_rw [phiQ_add]
  have hc1 : Continuous fun u : Fin D → ℝ => u ⬝ᵥ g := by simp only [dotProduct]; fun_prop
  have hc2 : Continuous fun u : Fin D → ℝ => Matrix.vecMul p X ⬝ᵥ u := by simp only [dotProduct]; fun_prop
  have hc3 : Continuous fun u : Fin D → ℝ => u ⬝ᵥ X.mulVec p := by simp only [dotProduct]; fun_prop
  have hc4 : Continuous fun u : Fin D → ℝ => u ⬝ᵥ X.mulVec u := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  rw [integral_sub, integral_add, integral_sub, integral_sub, integral_const, real_univ_box0 hη,
    integral_div, integral_div, integral_div, integral_quad_box0 hη]
  · have h1 := integral_dot_box0 (D := D) hη g
    have h2 := integral_dot_box0 (D := D) hη (Matrix.vecMul p X)
    have h3 := integral_dot_box0 (D := D) hη (X.mulVec p)
    simp only [dotProduct_comm _ g, dotProduct_comm _ (X.mulVec p)] at *
    rw [h1, h2, h3, smul_eq_mul]
    ring
  all_goals first
    | exact integrable_const _
    | exact integrable_box0 η (by fun_prop)

/-- Jensen on one cube (tangent-line form). -/
theorem cube_one {η : ℝ} (hη : 0 < η) (X : Matrix (Fin D) (Fin D) ℝ) (g p : Fin D → ℝ) :
    η ^ D * Real.exp (phiQ X g p)
      ≤ Real.exp (X.trace * η ^ 2 / 24) * ∫ x in box p η, Real.exp (phiQ X g x) := by
  have := isFiniteMeasure_box0 (D := D) η
  set s := X.trace * η ^ 2 / 24
  set A := phiQ X g p - s
  have htr : ∫ x in box p η, Real.exp (phiQ X g x)
      = ∫ u, Real.exp (phiQ X g (p + u)) ∂((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) := by
    have hpre : (fun u => p + u) ⁻¹' box p η = box0 D η := by
      ext u
      simp only [box, box0, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ioo,
        Pi.add_apply]
      refine forall_congr' fun c => ?_
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← (measurePreserving_add_left volume p).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft p).measurableEmbedding, hpre]
  have hcφ : Continuous fun u : Fin D → ℝ => phiQ X g (p + u) := by
    simp only [phiQ, dotProduct, Matrix.mulVec]; fun_prop
  have hpt : ∀ u, Real.exp A * (phiQ X g (p + u) - A + 1) ≤ Real.exp (phiQ X g (p + u)) := by
    intro u
    have h := Real.add_one_le_exp (phiQ X g (p + u) - A)
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos A).le
    rwa [← Real.exp_add, add_sub_cancel] at this
  have hmono := integral_mono (μ := (volume : Measure (Fin D → ℝ)).restrict (box0 D η))
    (f := fun u => Real.exp A * (phiQ X g (p + u) - A + 1)) (g := fun u => Real.exp (phiQ X g (p + u)))
    (integrable_box0 η (continuous_const.mul ((hcφ.sub continuous_const).add continuous_const)))
    (integrable_box0 η (Real.continuous_exp.comp hcφ)) hpt
  have i1 : Integrable (fun u => phiQ X g (p + u) - A)
      ((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) := integrable_box0 η (hcφ.sub continuous_const)
  have i2 : Integrable (fun u => phiQ X g (p + u))
      ((volume : Measure (Fin D → ℝ)).restrict (box0 D η)) := integrable_box0 η hcφ
  rw [integral_const_mul, integral_add i1 (integrable_const 1), integral_sub i2 (integrable_const A),
    integral_const, integral_const, real_univ_box0 hη, integral_phiQ_box0 hη, smul_eq_mul,
    smul_eq_mul] at hmono
  rw [htr]
  have e : Real.exp A * (η ^ D * (phiQ X g p - s) - η ^ D * A + η ^ D * 1) = Real.exp A * η ^ D := by
    simp only [A]; ring
  rw [e] at hmono
  calc η ^ D * Real.exp (phiQ X g p) = Real.exp s * (Real.exp A * η ^ D) := by
        rw [← mul_assoc, ← Real.exp_add]; simp only [A]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (Real.exp_pos s).le

/-- Cube–Jensen on a separated point set: the point sum is dominated by the integral. -/
theorem cube_sum {ι : Type} [Fintype ι] (pt : ι → Fin D → ℝ) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ i j, i ≠ j → ∃ c, η ≤ |pt i c - pt j c|) (X : Matrix (Fin D) (Fin D) ℝ) (g : Fin D → ℝ)
    (hint : Integrable fun x => Real.exp (phiQ X g x)) :
    ∑ i, η ^ D * Real.exp (phiQ X g (pt i))
      ≤ Real.exp (X.trace * η ^ 2 / 24) * ∫ x, Real.exp (phiQ X g x) := by
  have hmeas : ∀ i, MeasurableSet (box (pt i) η) := fun i =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hdisj : Pairwise (Function.onFun Disjoint fun i => box (pt i) η) := by
    intro i j hij
    obtain ⟨c, hc⟩ := hsep i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo] at hx hx'
    have h1 := hx c
    have h2 := hx' c
    rcases abs_cases (pt i c - pt j c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hc <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc ∑ i, η ^ D * Real.exp (phiQ X g (pt i))
      ≤ ∑ i, Real.exp (X.trace * η ^ 2 / 24) * ∫ x in box (pt i) η, Real.exp (phiQ X g x) :=
        Finset.sum_le_sum fun i _ => cube_one hη X g (pt i)
    _ = Real.exp (X.trace * η ^ 2 / 24) * ∫ x in ⋃ i, box (pt i) η, Real.exp (phiQ X g x) := by
        rw [← Finset.mul_sum, integral_iUnion_fintype hmeas hdisj fun i => hint.integrableOn]
    _ ≤ Real.exp (X.trace * η ^ 2 / 24) * ∫ x, Real.exp (phiQ X g x) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
          (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)) (Real.exp_pos _).le

end Cube


/-! ## Part D: the Lebesgue Gaussian integral after orthogonal diagonalisation -/
section Spectral

variable {D : ℕ}

/-- Data of an orthogonal diagonalisation `X = U diag(lam) Uᵀ`. -/
structure OrthDiag (X : Matrix (Fin D) (Fin D) ℝ) (U : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ) : Prop where
  tu : U.transpose * U = 1
  ut : U * U.transpose = 1
  eq : X = U * Matrix.diagonal lam * U.transpose

variable {X U : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}

theorem OrthDiag.tu_mulVec (hO : OrthDiag X U lam) (v : Fin D → ℝ) :
    U.transpose.mulVec (U.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, hO.tu, Matrix.one_mulVec]

theorem OrthDiag.dot_mulVec (hO : OrthDiag X U lam) (v w : Fin D → ℝ) :
    U.mulVec v ⬝ᵥ U.mulVec w = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hO.tu_mulVec]

theorem OrthDiag.dot_tmulVec (hO : OrthDiag X U lam) (v w : Fin D → ℝ) :
    U.transpose.mulVec v ⬝ᵥ U.transpose.mulVec w = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hO.ut, Matrix.one_mulVec]

theorem OrthDiag.sub (hO : OrthDiag X U lam) (s : ℝ) :
    OrthDiag (X - s • (1 : Matrix (Fin D) (Fin D) ℝ)) U (fun c => lam c - s) := by
  refine ⟨hO.tu, hO.ut, ?_⟩
  have : Matrix.diagonal (fun c => lam c - s) = Matrix.diagonal lam - s • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hO.ut, ← hO.eq]

theorem OrthDiag.quad (hO : OrthDiag X U lam) (v : Fin D → ℝ) :
    v ⬝ᵥ X.mulVec v = ∑ c, lam c * (U.transpose.mulVec v) c ^ 2 := by
  rw [hO.eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem OrthDiag.det (hO : OrthDiag X U lam) : X.det = ∏ c, lam c := by
  rw [hO.eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (U.det), mul_assoc,
    ← Matrix.det_mul, hO.ut, Matrix.det_one, mul_one]

theorem OrthDiag.trace_inv (hO : OrthDiag X U lam) (hne : ∀ c, lam c ≠ 0) :
    X⁻¹.trace = ∑ c, (lam c)⁻¹ := by
  have hinv : X⁻¹ = U * Matrix.diagonal (fun c => (lam c)⁻¹) * U.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [hO.eq]
    calc U * Matrix.diagonal lam * U.transpose * (U * Matrix.diagonal (fun c => (lam c)⁻¹) * U.transpose)
        = U * (Matrix.diagonal lam * (U.transpose * U) * Matrix.diagonal (fun c => (lam c)⁻¹))
          * U.transpose := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hO.tu, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have : (fun c => lam c * (lam c)⁻¹) = fun _ => (1 : ℝ) := funext fun c => mul_inv_cancel₀ (hne c)
        rw [this, Matrix.diagonal_one, Matrix.mul_one, hO.ut]
  rw [hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO.tu, Matrix.one_mul, Matrix.trace_diagonal]

theorem OrthDiag.pos_of_posDef (hO : OrthDiag X U lam) (hX : X.PosDef) (c : Fin D) : 0 < lam c := by
  set v := U.mulVec (Pi.single c 1)
  have hv : v ≠ 0 := by
    intro h0
    have := hO.tu_mulVec (Pi.single c 1)
    rw [show U.mulVec (Pi.single c (1 : ℝ)) = 0 from h0, Matrix.mulVec_zero] at this
    have h1 := congrFun this c
    simp at h1
  have := hX.dotProduct_mulVec_pos hv
  rw [star_trivial, hO.quad, hO.tu_mulVec] at this
  have e : ∑ d, lam d * (Pi.single c (1 : ℝ) : Fin D → ℝ) d ^ 2 = lam c := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  rwa [e] at this

/-- The Lebesgue Gaussian integral after diagonalisation. -/
theorem OrthDiag.lebesgue (hO : OrthDiag X U lam) (hlam : ∀ c, 0 < lam c) (h : Fin D → ℝ) :
    Integrable (fun x => Real.exp (phiQ X (U.mulVec h) x)) ∧
    ∫ x, Real.exp (phiQ X (U.mulVec h) x) = ∏ c, √(2 * π / lam c) * Real.exp (h c ^ 2 / (2 * lam c)) := by
  have hdet2 : U.det * U.det = 1 := by
    have := congrArg Matrix.det hO.tu
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hdet : U.det ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdet2; exact zero_ne_one hdet2
  have habs : |U.det⁻¹| = 1 := by
    have : |U.det| * |U.det| = 1 := by rw [← abs_mul, hdet2, abs_one]
    have h1 : |U.det| = 1 := by
      nlinarith [abs_nonneg U.det, sq_nonneg (|U.det| - 1)]
    rw [abs_inv, h1, inv_one]
  have hmp : MeasurePreserving (fun y : Fin D → ℝ => U.mulVec y) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
    rw [habs, ENNReal.ofReal_one, one_smul] at this
    exact this
  have hF : Continuous fun x => Real.exp (phiQ X (U.mulVec h) x) := by
    simp only [phiQ, dotProduct, Matrix.mulVec]; fun_prop
  have key : ∀ y, Real.exp (phiQ X (U.mulVec h) (U.mulVec y))
      = ∏ c, Real.exp (-(lam c / 2) * y c ^ 2 + h c * y c + 0) := by
    intro y
    rw [← Real.exp_sum]
    congr 1
    rw [phiQ, hO.quad, hO.tu_mulVec, hO.dot_mulVec]
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hlam2 : ∀ c, 0 < lam c / 2 := fun c => by linarith [hlam c]
  have hprodI : Integrable (fun y : Fin D → ℝ => ∏ c, Real.exp (-(lam c / 2) * y c ^ 2 + h c * y c + 0)) :=
    Integrable.fintype_prod (f := fun c t => Real.exp (-(lam c / 2) * t ^ 2 + h c * t + 0))
      fun c => integrable_exp_quad (hlam2 c) _ _
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrable_comp hF.aestronglyMeasurable]
    exact hprodI.congr (Filter.Eventually.of_forall fun y => (key y).symm)
  · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable]
    simp_rw [key]
    rw [integral_fintype_prod_volume_eq_prod (f := fun c t => Real.exp (-(lam c / 2) * t ^ 2 + h c * t + 0))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [integral_exp_quad (hlam2 c)]
    have := hlam c
    rw [show π / (lam c / 2) = 2 * π / lam c by field_simp,
      show (0 : ℝ) + h c ^ 2 / (4 * (lam c / 2)) = h c ^ 2 / (2 * lam c) by field_simp; ring]

end Spectral


/-! ## Part E: the level recursion -/

section Levels

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

theorem measurable_nestStep {F : EuclideanSpace ℝ ι → ℝ} (hF : Measurable F) (m : ℝ)
    (Γ : Matrix ι ι ℝ) : Measurable (nestStep m Γ F) := by
  unfold nestStep
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte]
    have h1 : StronglyMeasurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => F (p.1 + p.2)) :=
      (hF.comp measurable_add).stronglyMeasurable
    exact (h1.integral_prod_right' (ν := multivariateGaussian 0 Γ)).measurable
  · simp only [hm, ↓reduceIte]
    have h1 : StronglyMeasurable
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => Real.exp (m * F (p.1 + p.2))) :=
      (Real.measurable_exp.comp (measurable_const.mul (hF.comp measurable_add))).stronglyMeasurable
    exact measurable_const.mul
      (Real.measurable_log.comp (h1.integral_prod_right' (ν := multivariateGaussian 0 Γ)).measurable)

theorem measurable_nestList {F : EuclideanSpace ℝ ι → ℝ} (hF : Measurable F) :
    ∀ L : List (ℝ × Matrix ι ι ℝ), Measurable (nestList L F)
  | [] => hF
  | p :: L => measurable_nestStep (measurable_nestList hF L) p.1 p.2

/-- A nested step at a point of the field, written on the lifted space. -/
theorem nestStep_Qmap (q : ι → Fin D → ℝ) {F : EuclideanSpace ℝ ι → ℝ} (hF : Measurable F) {γ : ℝ}
    (hγ : 0 ≤ γ) (m : ℝ) (h : Fin D → ℝ) :
    nestStep m (γ • gram q) F (Qmap q h)
      = if m = 0 then ∫ ζ, F (Qmap q (h + √γ • ζ)) ∂(piStd D)
        else m⁻¹ * Real.log (∫ ζ, Real.exp (m * F (Qmap q (h + √γ • ζ))) ∂(piStd D)) := by
  have hc : Continuous fun ζ : Fin D → ℝ => Qmap q (√γ • ζ) :=
    (continuous_Qmap q).comp (continuous_const_smul _)
  unfold nestStep
  rw [mvG_gram q hγ]
  simp only [Qmap_add]
  split_ifs
  · rw [integral_map (f := fun z => F (Qmap q h + z)) hc.aemeasurable
      (hF.comp (measurable_const_add _)).aestronglyMeasurable]
  · rw [integral_map (f := fun z => Real.exp (m * F (Qmap q h + z))) hc.aemeasurable
      (Real.measurable_exp.comp (measurable_const.mul (hF.comp (measurable_const_add _)))).aestronglyMeasurable]

/-- Two-sided control of a function of the field along the lifted space: an affine lower bound
and a diagonal quadratic upper bound. -/
structure Bnd (q : ι → Fin D → ℝ) (F : EuclideanSpace ℝ ι → ℝ) (a : ℝ) (α : Fin D → ℝ) (b0 : ℝ)
    (β : Fin D → ℝ) : Prop where
  meas : Measurable F
  lower : ∀ h, b0 + β ⬝ᵥ h ≤ F (Qmap q h)
  upper : ∀ h, F (Qmap q h) ≤ a + ∑ c, α c * h c ^ 2 / 2

/-- One level `m > 0` of the recursion on quadratic exponentials. -/
theorem bnd_step (q : ι → Fin D → ℝ) {F : EuclideanSpace ℝ ι → ℝ} {a a' s s' b0 m γ : ℝ}
    {lam β : Fin D → ℝ} (hm : 0 < m) (hγ : 0 ≤ γ) (hs' : s' = s + m * γ) (hpos : ∀ c, 0 < lam c - s')
    (ha' : a' = a + (2 * m)⁻¹ * ∑ c, (Real.log (lam c - s) - Real.log (lam c - s')))
    (hB : Bnd q F a (fun c => (lam c - s)⁻¹) b0 β) :
    Bnd q (nestStep m (γ • gram q) F) a' (fun c => (lam c - s')⁻¹) b0 β := by
  have hmγ : 0 ≤ m * γ := mul_nonneg hm.le hγ
  have hpos0 : ∀ c, 0 < lam c - s := fun c => by have := hpos c; rw [hs'] at this; linarith
  set α : Fin D → ℝ := fun c => (lam c - s)⁻¹ with hα_def
  have e1 : ∀ c, 1 - m * α c * √γ ^ 2 = (lam c - s') / (lam c - s) := by
    intro c
    rw [Real.sq_sqrt hγ, hs']
    have := (hpos0 c).ne'
    simp only [hα_def]
    field_simp
    ring
  have hα : ∀ c, 0 < 1 - m * α c * √γ ^ 2 := fun c => by
    rw [e1]; exact div_pos (hpos c) (hpos0 c)
  have hFm := hB.meas
  have hGm : ∀ h : Fin D → ℝ, Measurable fun ζ : Fin D → ℝ => Real.exp (m * F (Qmap q (h + √γ • ζ))) :=
    fun h => Real.measurable_exp.comp (measurable_const.mul (hFm.comp
      ((continuous_Qmap q).comp (continuous_const.add (continuous_const_smul _))).measurable))
  -- upper envelope
  have hup : ∀ h ζ, Real.exp (m * F (Qmap q (h + √γ • ζ)))
      ≤ Real.exp (m * a) * ∏ c, Real.exp (m * α c * (h c + √γ * ζ c) ^ 2 / 2) := by
    intro h ζ
    rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (hB.upper (h + √γ • ζ)) hm.le
    refine this.trans (le_of_eq ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
    ring
  have hlow : ∀ h ζ, Real.exp (m * (b0 + β ⬝ᵥ h)) * ∏ c, Real.exp ((m * √γ * β c) * ζ c)
      ≤ Real.exp (m * F (Qmap q (h + √γ • ζ))) := by
    intro h ζ
    rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (hB.lower (h + √γ • ζ)) hm.le
    refine (le_of_eq ?_).trans this
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]
    ring_nf
  have hint : ∀ h, Integrable (fun ζ => Real.exp (m * F (Qmap q (h + √γ • ζ)))) (piStd D) := by
    intro h
    refine Integrable.mono' (((integral_prod_exp_quad m (√γ) α h hα).1).const_mul (Real.exp (m * a)))
      (hGm h).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hup h ζ
  refine ⟨measurable_nestStep hFm _ _, fun h => ?_, fun h => ?_⟩
  · rw [nestStep_Qmap q hFm hγ]
    simp only [hm.ne', ↓reduceIte]
    have h1 : Real.exp (m * (b0 + β ⬝ᵥ h))
        ≤ ∫ ζ, Real.exp (m * F (Qmap q (h + √γ • ζ))) ∂(piStd D) := by
      have hl := integral_prod_exp_lin (D := D) (fun c => m * √γ * β c)
      calc Real.exp (m * (b0 + β ⬝ᵥ h)) ≤ Real.exp (m * (b0 + β ⬝ᵥ h)) *
            ∫ ζ, ∏ c, Real.exp ((m * √γ * β c) * ζ c) ∂(piStd D) :=
            le_mul_of_one_le_right (Real.exp_pos _).le hl.2
        _ = ∫ ζ, Real.exp (m * (b0 + β ⬝ᵥ h)) * ∏ c, Real.exp ((m * √γ * β c) * ζ c) ∂(piStd D) :=
            (integral_const_mul _ _).symm
        _ ≤ _ := integral_mono (hl.1.const_mul _) (hint h) fun ζ => hlow h ζ
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hm.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul] at h3
  · rw [nestStep_Qmap q hFm hγ]
    simp only [hm.ne', ↓reduceIte]
    have hq := integral_prod_exp_quad m (√γ) α h hα
    have h1 : ∫ ζ, Real.exp (m * F (Qmap q (h + √γ • ζ))) ∂(piStd D)
        ≤ Real.exp (m * a) * ∏ c, (√(1 - m * α c * √γ ^ 2))⁻¹ *
            Real.exp (m * α c * h c ^ 2 / (2 * (1 - m * α c * √γ ^ 2))) := by
      rw [← hq.2, ← integral_const_mul]
      exact integral_mono (hint h) (hq.1.const_mul _) fun ζ => hup h ζ
    have h0 : 0 < ∫ ζ, Real.exp (m * F (Qmap q (h + √γ • ζ))) ∂(piStd D) := integral_exp_pos (hint h)
    have h2 := Real.log_le_log h0 h1
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hm.le)
    refine h3.trans (le_of_eq ?_)
    have hfac : ∀ c, (√(1 - m * α c * √γ ^ 2))⁻¹ *
        Real.exp (m * α c * h c ^ 2 / (2 * (1 - m * α c * √γ ^ 2))) ≠ 0 := fun c =>
      mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (hα c)).ne') (Real.exp_pos _).ne'
    rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.2 fun c _ => hfac c),
      Real.log_exp, Real.log_prod fun c _ => hfac c, ha']
    have e2 : ∀ c, Real.log ((√(1 - m * α c * √γ ^ 2))⁻¹ *
        Real.exp (m * α c * h c ^ 2 / (2 * (1 - m * α c * √γ ^ 2))))
        = (Real.log (lam c - s) - Real.log (lam c - s')) / 2 + m * ((lam c - s')⁻¹ * h c ^ 2 / 2) := by
      intro c
      have hp := hpos c
      have hp0 := hpos0 c
      rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 (hα c)).ne') (Real.exp_pos _).ne', Real.log_exp,
        Real.log_inv, Real.log_sqrt (hα c).le, e1, Real.log_div hp.ne' hp0.ne']
      simp only [hα_def]
      field_simp
      ring
    simp_rw [e2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    field_simp
    ring

/-- The `m = 0` level, at the origin. -/
theorem bnd_zero (q : ι → Fin D → ℝ) {F : EuclideanSpace ℝ ι → ℝ} {a b0 γ : ℝ} {α β : Fin D → ℝ}
    (hγ : 0 ≤ γ) (hB : Bnd q F a α b0 β) :
    nestStep 0 (γ • gram q) F 0 ≤ a + ∑ c, α c * γ / 2 := by
  rw [← Qmap_zero q, nestStep_Qmap q hB.meas hγ]
  simp only [↓reduceIte, zero_add]
  have hsq := integral_sum_sq (D := D) (√γ) α
  have hm : Measurable fun ζ : Fin D → ℝ => F (Qmap q (√γ • ζ)) :=
    hB.meas.comp ((continuous_Qmap q).comp (continuous_const_smul _)).measurable
  have hup : ∀ ζ : Fin D → ℝ, F (Qmap q (√γ • ζ)) ≤ a + ∑ c, α c * (√γ * ζ c) ^ 2 / 2 := by
    intro ζ
    simpa [Pi.smul_apply, smul_eq_mul] using hB.upper (√γ • ζ)
  have hlo : ∀ ζ : Fin D → ℝ, b0 + ∑ c, (β c * √γ) * ζ c ≤ F (Qmap q (√γ • ζ)) := by
    intro ζ
    refine (le_of_eq ?_).trans (hB.lower (√γ • ζ))
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hiU : Integrable (fun ζ : Fin D → ℝ => a + ∑ c, α c * (√γ * ζ c) ^ 2 / 2) (piStd D) :=
    (integrable_const a).add hsq.1
  have hint : Integrable (fun ζ : Fin D → ℝ => F (Qmap q (√γ • ζ))) (piStd D) :=
    integrable_of_le_of_le hm.aestronglyMeasurable (Filter.Eventually.of_forall hlo)
      (Filter.Eventually.of_forall hup) (integrable_sum_lin _ b0) hiU
  refine (integral_mono hint hiU hup).trans (le_of_eq ?_)
  rw [integral_add (integrable_const a) hsq.1, hsq.2, integral_const, probReal_univ, one_smul,
    Real.sq_sqrt hγ]

end Levels

/-! ## Part F: the innermost function, the induction over levels, the headline -/

section Assembly

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- The innermost function `logSumExpW` with the cube weights: cube–Jensen plus the Lebesgue
Gaussian integral. -/
theorem bnd_base [Nonempty ι] (pt : ι → Fin D → ℝ) {X U : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hO : OrthDiag X U lam) (hlam : ∀ c, 0 < lam c) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ i j, i ≠ j → ∃ c, η ≤ |pt i c - pt j c|) (i0 : ι) :
    Bnd (fun i => U.transpose.mulVec (pt i))
      (logSumExpW fun i => η ^ D * Real.exp (-(pt i ⬝ᵥ X.mulVec (pt i)) / 2))
      (X.trace * η ^ 2 / 24 + ∑ c, (Real.log (2 * π) - Real.log (lam c)) / 2) (fun c => (lam c)⁻¹)
      (Real.log (η ^ D * Real.exp (-(pt i0 ⬝ᵥ X.mulVec (pt i0)) / 2))) (U.transpose.mulVec (pt i0)) := by
  set w : ι → ℝ := fun i => η ^ D * Real.exp (-(pt i ⬝ᵥ X.mulVec (pt i)) / 2) with hw_def
  have hw : ∀ i, 0 < w i := fun i => mul_pos (pow_pos hη D) (Real.exp_pos _)
  have hq : ∀ i h, U.transpose.mulVec (pt i) ⬝ᵥ h = pt i ⬝ᵥ U.mulVec h := by
    intro i h; rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hval : ∀ h, logSumExpW w (Qmap (fun i => U.transpose.mulVec (pt i)) h)
      = Real.log (∑ i, w i * Real.exp (U.transpose.mulVec (pt i) ⬝ᵥ h)) := fun h => rfl
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · unfold logSumExpW
    fun_prop
  · rw [hval]
    have hle : w i0 * Real.exp (U.transpose.mulVec (pt i0) ⬝ᵥ h)
        ≤ ∑ i, w i * Real.exp (U.transpose.mulVec (pt i) ⬝ᵥ h) :=
      Finset.single_le_sum (f := fun i => w i * Real.exp (U.transpose.mulVec (pt i) ⬝ᵥ h))
        (fun i _ => (mul_pos (hw i) (Real.exp_pos _)).le) (Finset.mem_univ i0)
    calc Real.log (w i0) + U.transpose.mulVec (pt i0) ⬝ᵥ h
        = Real.log (w i0 * Real.exp (U.transpose.mulVec (pt i0) ⬝ᵥ h)) := by
          rw [Real.log_mul (hw i0).ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ _ := Real.log_le_log (mul_pos (hw i0) (Real.exp_pos _)) hle
  · rw [hval]
    have hL := hO.lebesgue hlam h
    have hc := cube_sum pt hη hsep X (U.mulVec h) hL.1
    have e : ∑ i, w i * Real.exp (U.transpose.mulVec (pt i) ⬝ᵥ h)
        = ∑ i, η ^ D * Real.exp (phiQ X (U.mulVec h) (pt i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq, hw_def, mul_assoc, ← Real.exp_add]
      rfl
    rw [e, hL.2] at *
    have hpos : 0 < ∑ i, η ^ D * Real.exp (phiQ X (U.mulVec h) (pt i)) :=
      Finset.sum_pos (fun i _ => mul_pos (pow_pos hη D) (Real.exp_pos _)) Finset.univ_nonempty
    refine (Real.log_le_log hpos hc).trans (le_of_eq ?_)
    have hfac : ∀ c, √(2 * π / lam c) * Real.exp (h c ^ 2 / (2 * lam c)) ≠ 0 := fun c =>
      mul_ne_zero (Real.sqrt_pos.2 (div_pos (by positivity) (hlam c))).ne' (Real.exp_pos _).ne'
    rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.2 fun c _ => hfac c), Real.log_exp,
      Real.log_prod fun c _ => hfac c]
    have e2 : ∀ c, Real.log (√(2 * π / lam c) * Real.exp (h c ^ 2 / (2 * lam c)))
        = (Real.log (2 * π) - Real.log (lam c)) / 2 + (lam c)⁻¹ * h c ^ 2 / 2 := by
      intro c
      have := hlam c
      rw [Real.log_mul (Real.sqrt_pos.2 (div_pos (by positivity) (hlam c))).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_sqrt (div_pos (by positivity) (hlam c)).le,
        Real.log_div (by positivity) (hlam c).ne']
      field_simp
    simp_rw [e2]
    rw [Finset.sum_add_distrib]
    ring

theorem sum_Icc_succ_left' (f : ℕ → ℝ) {j k : ℕ} (h : j ≤ k) :
    ∑ l ∈ Finset.Icc j k, f l = f j + ∑ l ∈ Finset.Icc (j + 1) k, f l := by
  rw [Finset.Icc_eq_cons_Ioc h, Finset.sum_cons, Finset.Icc_add_one_left_eq_Ioc]

/-- The induction over the levels `j, …, k` (`m_j > 0`). -/
theorem bnd_range (q : ι → Fin D → ℝ) (f : EuclideanSpace ℝ ι → ℝ) (k : ℕ) (mm γ : ℕ → ℝ)
    (lam : Fin D → ℝ) (E b0 : ℝ) (β : Fin D → ℝ) (hγ : ∀ l, l ≤ k → 0 ≤ γ l)
    (hmpos : ∀ l, 1 ≤ l → 0 < mm l) (hpos : ∀ c, 0 < lam c - ∑ j ∈ Finset.Icc 1 k, mm j * γ j)
    (hbase : Bnd q f E (fun c => (lam c)⁻¹) b0 β) :
    ∀ n j, j + n = k + 1 → 1 ≤ j →
      Bnd q (nestList ((List.range' j n).map fun l => (mm l, γ l • gram q)) f)
        (E + ∑ l ∈ Finset.Icc j k, (2 * mm l)⁻¹ * ∑ c,
          (Real.log (lam c - ∑ i ∈ Finset.Icc (l + 1) k, mm i * γ i)
            - Real.log (lam c - ∑ i ∈ Finset.Icc l k, mm i * γ i)))
        (fun c => (lam c - ∑ i ∈ Finset.Icc j k, mm i * γ i)⁻¹) b0 β := by
  have hsle : ∀ j, 1 ≤ j → ∑ i ∈ Finset.Icc j k, mm i * γ i ≤ ∑ i ∈ Finset.Icc 1 k, mm i * γ i := by
    intro j hj
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hj) fun i hi _ => ?_
    rw [Finset.mem_Icc] at hi
    exact mul_nonneg (hmpos i hi.1).le (hγ i hi.2)
  intro n
  induction n with
  | zero =>
    intro j hj _
    have hj' : j = k + 1 := by omega
    subst hj'
    have he : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [List.range'_zero, List.map_nil, nestList, he, Finset.sum_empty, sub_zero, add_zero]
    exact hbase
  | succ n ih =>
    intro j hj hj1
    rw [List.range'_succ, List.map_cons]
    have IH := ih (j + 1) (by omega) (by omega)
    have hjk : j ≤ k := by omega
    refine bnd_step q (hmpos j hj1) (hγ j hjk) ?_ (fun c => ?_) ?_ IH
    · rw [sum_Icc_succ_left' (fun i => mm i * γ i) hjk]; ring
    · linarith [hpos c, hsle j hj1]
    · rw [sum_Icc_succ_left' _ hjk]; ring

end Assembly

end LFPPSmallDisorder.U5

namespace LFPPSmallDisorder

open LFPPSmallDisorder.U5

-- `hmm` (monotone masses) and `hm1` (`m_{k+1} = 1`) are part of the frozen statement but are not
-- needed for this upper bound.
set_option linter.unusedVariables false in
/-- **U5** (`RU:U6`; subsumes `RU:U3`): the Gaussian cavity recursion on a separated point set.
For an `η`-separated point set, the nested functional of the log-sum-exp with cube weights
`η^D e^{-⟨x, X x⟩/2}` and Gram-covariance levels is bounded by the explicit Parisi-type
quadratic-exponential value, up to the cube–Jensen error `tr X · η² / 24`. -/
theorem P_U5_cavity_cube {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : ℕ) (pt : ι → Fin D → ℝ)
    {η : ℝ} (hη : 0 < η) (hsep : ∀ i j, i ≠ j → ∃ c, η ≤ |pt i c - pt j c|)
    (X : Matrix (Fin D) (Fin D) ℝ) (k : ℕ) (mm γ : ℕ → ℝ) (hγ : ∀ l, l ≤ k → 0 ≤ γ l)
    (hm0 : mm 0 = 0) (hmpos : ∀ l, 1 ≤ l → 0 < mm l) (hmm : ∀ l, l ≤ k → mm l ≤ mm (l + 1))
    (hm1 : mm (k + 1) = 1)
    (hX0 : (X - (∑ j ∈ Finset.Icc 1 k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef) :
    nestList ((List.range (k + 1)).map fun l => (mm l, γ l • Matrix.of fun i j => pt i ⬝ᵥ pt j))
        (logSumExpW fun i => η ^ D * Real.exp (-(pt i ⬝ᵥ X.mulVec (pt i)) / 2)) 0
      ≤ (D * Real.log (2 * Real.pi) - Real.log X.det
          + ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
              (Real.log (X - (∑ j ∈ Finset.Icc (l + 1) k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).det
                - Real.log (X - (∑ j ∈ Finset.Icc l k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).det)
          + γ 0 * ((X - (∑ j ∈ Finset.Icc 1 k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹).trace) / 2
        + X.trace * η ^ 2 / 24 := by
  have hHerm : X.IsHermitian := by
    have h := hX0.1
    unfold Matrix.IsHermitian at h ⊢
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial] at h
    exact sub_left_injective h
  set U : Matrix (Fin D) (Fin D) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) with hU
  set lam : Fin D → ℝ := hHerm.eigenvalues with hlam_def
  have hstar : star U = U.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hO : OrthDiag X U lam := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hstar]; exact Unitary.coe_star_mul_self _
    · rw [← hstar]; exact Unitary.coe_mul_star_self _
    · have hst := hHerm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hst
      have hdiag : (RCLike.ofReal ∘ hHerm.eigenvalues : Fin D → ℝ) = lam := by
        funext c; simp [hlam_def]
      rw [hdiag] at hst
      rw [← hstar]
      exact hst
  have hpos1 : ∀ c, 0 < lam c - (∑ j ∈ Finset.Icc 1 k, mm j * γ j) := fun c => (hO.sub (∑ j ∈ Finset.Icc 1 k, mm j * γ j)).pos_of_posDef hX0 c
  have hsle : ∀ j, 1 ≤ j → ∑ i ∈ Finset.Icc j k, mm i * γ i ≤ (∑ j ∈ Finset.Icc 1 k, mm j * γ j) := by
    intro j hj
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hj) fun i hi _ => ?_
    rw [Finset.mem_Icc] at hi
    exact mul_nonneg (hmpos i hi.1).le (hγ i hi.2)
  have hposj : ∀ j, 1 ≤ j → ∀ c, 0 < lam c - ∑ i ∈ Finset.Icc j k, mm i * γ i := fun j hj c => by
    linarith [hpos1 c, hsle j hj]
  have hlam : ∀ c, 0 < lam c := fun c => by
    have := hposj (k + 1) (by omega) c
    rwa [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero] at this
  set q : ι → Fin D → ℝ := fun i => U.transpose.mulVec (pt i) with hq
  have hG : (Matrix.of fun i j => pt i ⬝ᵥ pt j) = gram q := by
    ext i j
    simp only [gram, q, Matrix.of_apply, hO.dot_tmulVec]
  rw [hG]
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hbase := bnd_base pt hO hlam hη hsep i0
  have hB1 := bnd_range q _ k mm γ lam _ _ _ hγ hmpos hpos1 hbase k 1 (by omega) le_rfl
  rw [List.range_eq_range', List.range'_succ, List.map_cons]
  simp only [nestList, hm0, zero_add]
  have hz := bnd_zero q (hγ 0 (Nat.zero_le _)) hB1
  refine hz.trans (le_of_eq ?_)
  -- the closed form
  have hdetX : Real.log X.det = ∑ c, Real.log (lam c) := by
    rw [hO.det, Real.log_prod fun c _ => (hlam c).ne']
  have hdet : ∀ j, 1 ≤ j → Real.log (X - (∑ i ∈ Finset.Icc j k, mm i * γ i) • (1 : Matrix (Fin D) (Fin D) ℝ)).det
      = ∑ c, Real.log (lam c - ∑ i ∈ Finset.Icc j k, mm i * γ i) := by
    intro j hj
    rw [(hO.sub _).det, Real.log_prod fun c _ => (hposj j hj c).ne']
  have htr : ((X - (∑ j ∈ Finset.Icc 1 k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹).trace = ∑ c, (lam c - (∑ j ∈ Finset.Icc 1 k, mm j * γ j))⁻¹ :=
    (hO.sub (∑ j ∈ Finset.Icc 1 k, mm j * γ j)).trace_inv fun c => (hpos1 c).ne'
  have hsum : ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
      (Real.log (X - (∑ j ∈ Finset.Icc (l + 1) k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).det
        - Real.log (X - (∑ j ∈ Finset.Icc l k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).det)
      = 2 * ∑ l ∈ Finset.Icc 1 k, (2 * mm l)⁻¹ * ∑ c,
          (Real.log (lam c - ∑ i ∈ Finset.Icc (l + 1) k, mm i * γ i)
            - Real.log (lam c - ∑ i ∈ Finset.Icc l k, mm i * γ i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Icc] at hl
    rw [hdet (l + 1) (by omega), hdet l hl.1, Finset.sum_sub_distrib]
    have := hmpos l hl.1
    field_simp
  rw [hdetX, htr, hsum]
  have e1 : ∑ c, (Real.log (2 * π) - Real.log (lam c)) / 2
      = (D * Real.log (2 * π) - ∑ c, Real.log (lam c)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have e2 : ∑ c, (lam c - (∑ j ∈ Finset.Icc 1 k, mm j * γ j))⁻¹ * γ 0 / 2 = γ 0 * (∑ c, (lam c - (∑ j ∈ Finset.Icc 1 k, mm j * γ j))⁻¹) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e1, e2]
  ring

end LFPPSmallDisorder
