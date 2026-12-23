import NonposCharge.Proofs.S08GaussCov
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Lemma 8.4 (`lem:gauss`), Step 3: the part with `P_u M`, and the energy identity

* `gD F G = 2 ∫_0^∞ e^{-2v} ∫ ⟪P_v F, P_v G⟫ dγ dv`.
* `mixed_part`: for smooth `φ`, the part of the covariance formula with `M` is `- gD M ∇φ`.
* `energy_eq`: `gD ∇φ ∇φ = ∫φ² - (∫φ)²`, the covariance formula for `Z = φ`.
* `neg_gD_le`: `- gD M ∇φ ≤ √(gD M M · p)` for `0 ≤ φ ≤ 1`, `∫φ = p`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open HigherDimLQGMetric.Gauss
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `P_v F` for vector fields. -/
abbrev gP (v : ℝ) (F : E → E) : E → E := gAvg (Real.exp (-v)) √(1 - Real.exp (-2 * v)) F

/-- `∫ ⟪P_v F, P_v G⟫ dγ`. -/
def gPair (F G : E → E) (v : ℝ) : ℝ := ∫ x, ⟪gP v F x, gP v G x⟫ ∂(stdGaussian E)

/-- `2 ∫_0^∞ e^{-2v} ∫ ⟪P_v F, P_v G⟫ dγ dv`. -/
def gD (F G : E → E) : ℝ := ∫ v in Ioi (0 : ℝ), 2 * Real.exp (-2 * v) * gPair F G v

theorem measurable_gP {F : E → E} (hF : Measurable F) : Measurable fun q : ℝ × E => gP q.1 F q.2 :=
  measurable_gAvg (a := fun v : ℝ => Real.exp (-v)) (b := fun v => √(1 - Real.exp (-2 * v))) (by fun_prop) (by fun_prop) hF

theorem measurable_gPair {F G : E → E} (hF : Measurable F) (hG : Measurable G) : Measurable (gPair F G) :=
  (((measurable_gP hF).inner (measurable_gP hG)).stronglyMeasurable.integral_prod_right).measurable

omit [BorelSpace E] in
theorem norm_inner_gP_le {F G : E → E} {C D : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C) (hGb : ∀ x, ‖G x‖ ≤ D) (v : ℝ) (x : E) :
    ‖⟪gP v F x, gP v G x⟫‖ ≤ C * D :=
  (norm_inner_le_norm _ _).trans (mul_le_mul (norm_gAvg_le hFb _ _ x) (norm_gAvg_le hGb _ _ x) (norm_nonneg _)
    ((norm_nonneg _).trans (hFb 0)))

theorem integrable_inner_gP {F G : E → E} (hF : Measurable F) (hG : Measurable G) {C D : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C)
    (hGb : ∀ x, ‖G x‖ ≤ D) (v : ℝ) : Integrable (fun x => ⟪gP v F x, gP v G x⟫) (stdGaussian E) :=
  Integrable.of_bound ((measurable_gAvg' _ _ hF).inner (measurable_gAvg' _ _ hG)).aestronglyMeasurable (C * D)
    (ae_of_all _ fun x => norm_inner_gP_le hFb hGb v x)

theorem integrableOn_gD {F G : E → E} (hF : Measurable F) (hG : Measurable G) {C D : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C)
    (hGb : ∀ x, ‖G x‖ ≤ D) : IntegrableOn (fun v => 2 * Real.exp (-2 * v) * gPair F G v) (Ioi 0) := by
  have h1 : IntegrableOn (fun v : ℝ => 2 * Real.exp (-2 * v)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 2)).const_mul 2
  refine h1.mul_bdd (c := C * D) (measurable_gPair hF hG).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  simpa [gPair] using norm_integral_le_of_norm_le_const (μ := stdGaussian E)
    (ae_of_all _ fun x => norm_inner_gP_le hFb hGb v x)

/-- Stein's lemma in the second variable. -/
theorem stein_part {φ : E → ℝ} {Dφ : E → E} {D : ℝ} (hφ : HasBddGrad φ Dφ D) (hφb : ∀ x, |φ x| ≤ 1) {M : E → E}
    (hM : Measurable M) {C : ℝ} (hMb : ∀ x, ‖M x‖ ≤ C) (c s : ℝ) :
    ∫ q, φ (c • q.1 + s • q.2) * ⟪M q.1, q.2⟫ ∂((stdGaussian E).prod (stdGaussian E)) =
      s * ∫ q, ⟪M q.1, Dφ (c • q.1 + s • q.2)⟫ ∂((stdGaussian E).prod (stdGaussian E)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hMb 0)
  have hφm := hφ.continuous.measurable
  have hDm := hφ.continuous_grad.measurable
  have i1 : Integrable (fun q : E × E => φ (c • q.1 + s • q.2) * ⟪M q.1, q.2⟫) ((stdGaussian E).prod (stdGaussian E)) := by
    refine (integrable_norm_add_norm_prod.const_mul C).mono'
      ((hφm.comp (by fun_prop)).mul ((hM.comp measurable_fst).inner measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφb _)).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul (hMb _) (by linarith [norm_nonneg q.1]) (norm_nonneg _) hC
  have i2 : Integrable (fun q : E × E => ⟪M q.1, Dφ (c • q.1 + s • q.2)⟫) ((stdGaussian E).prod (stdGaussian E)) :=
    Integrable.of_bound ((hM.comp measurable_fst).inner (hDm.comp (by fun_prop))).aestronglyMeasurable (C * D)
      (ae_of_all _ fun q => (norm_inner_le_norm _ _).trans (mul_le_mul (hMb _) (hφ.norm_grad_le _) (norm_nonneg _) hC))
  rw [integral_prod _ i1, integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h := integral_inner_mul_eq_integral_inner_grad (hφ.comp_add_smul s (c • x)) (C := 1) (fun z => hφb _) (M x)
  dsimp only
  calc ∫ y, φ (c • x + s • y) * ⟪M x, y⟫ ∂(stdGaussian E) = ∫ y, ⟪M x, y⟫ * φ (c • x + s • y) ∂(stdGaussian E) := by
        simp only [mul_comm]
    _ = _ := h
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [real_inner_smul_left, real_inner_comm]

theorem image_arccos : (fun v : ℝ => Real.arccos (Real.exp (-2 * v))) '' Ioi 0 = Ioo 0 (Real.pi / 2) := by
  ext θ
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : 0 < v := hv
    exact ⟨Real.arccos_pos.2 (Real.exp_lt_one_iff.2 (by linarith)), Real.arccos_lt_pi_div_two.2 (Real.exp_pos _)⟩
  · rintro ⟨h0, h1⟩
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have hc1 : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h0
      rwa [Real.cos_zero] at this
    refine ⟨-Real.log (Real.cos θ) / 2, ?_, ?_⟩
    · have := Real.log_neg hc hc1
      exact mem_Ioi.2 (by linarith)
    · dsimp only
      rw [show -2 * (-Real.log (Real.cos θ) / 2) = Real.log (Real.cos θ) by ring, Real.exp_log hc]
      exact Real.arccos_cos h0.le (by linarith [Real.pi_pos])

/-- The part of the covariance formula with `M`. -/
theorem mixed_part {φ : E → ℝ} {Dφ : E → E} {D : ℝ} (hφ : HasBddGrad φ Dφ D) (hφb : ∀ x, |φ x| ≤ 1) {M : E → E}
    (hM : Measurable M) {C : ℝ} (hMb : ∀ x, ‖M x‖ ≤ C) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪M q.1, q.2⟫
        ∂((stdGaussian E).prod (stdGaussian E)) = -gD M Dφ := by
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, ← image_arccos]
  have hlt : ∀ v ∈ Ioi (0 : ℝ), Real.exp (-2 * v) < 1 := fun v hv => by
    have hv' : 0 < v := hv
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hd : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ => Real.arccos (Real.exp (-2 * v)))
      (2 * Real.exp (-2 * v) / √(1 - Real.exp (-2 * v) ^ 2)) (Ioi 0) v := fun v hv => by
    have hE : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * v) * -2) v := by
      simpa using ((hasDerivAt_id v).const_mul (-2)).exp
    have h := (Real.hasDerivAt_arccos (by linarith [Real.exp_pos (-2 * v)]) (hlt v hv).ne).comp v hE
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => Real.arccos (Real.exp (-2 * v))) (Ioi 0) := fun v hv w hw h => by
    have h' := Real.arccos_injOn ⟨by linarith [Real.exp_pos (-2 * v)], (hlt v hv).le⟩
      ⟨by linarith [Real.exp_pos (-2 * w)], (hlt w hw).le⟩ h
    linarith [Real.exp_injective h']
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj, gD, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have he := Real.exp_pos (-2 * v)
  have h1 := hlt v hv
  have hr : 0 < 1 - Real.exp (-2 * v) ^ 2 := by nlinarith
  have hsq : 0 < √(1 - Real.exp (-2 * v) ^ 2) := Real.sqrt_pos.2 hr
  have hcos : Real.cos (Real.arccos (Real.exp (-2 * v))) = Real.exp (-2 * v) := Real.cos_arccos (by linarith) h1.le
  have ha : Real.exp (-v) ^ 2 = Real.exp (-2 * v) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have key := integral_inner_gAvg (a := Real.exp (-v)) (b := √(1 - Real.exp (-2 * v))) (c := Real.exp (-2 * v))
    (s := -√(1 - Real.exp (-2 * v) ^ 2)) (by rw [ha, Real.sq_sqrt (by linarith)]; ring) ha.symm
    (by rw [neg_sq, Real.sq_sqrt hr.le]; ring) hM hφ.continuous_grad.measurable hMb hφ.norm_grad_le
  rw [stein_part hφ hφb hM hMb, hcos, Real.sin_arccos, ← key, abs_of_pos (by positivity), smul_eq_mul]
  change _ * (_ * gPair M Dφ v) = _
  generalize √(1 - Real.exp (-2 * v) ^ 2) = r at hsq ⊢
  field_simp

/-- `gD ∇φ ∇φ = ∫φ² - (∫φ)²`. -/
theorem energy_eq {φ : E → ℝ} {Dφ : E → E} {D : ℝ} (hφ : HasBddGrad φ Dφ D) (hφb : ∀ x, |φ x| ≤ 1) :
    gD Dφ Dφ = ∫ x, φ x * φ x ∂(stdGaussian E) - (∫ x, φ x ∂(stdGaussian E)) * ∫ x, φ x ∂(stdGaussian E) := by
  have hL : LipschitzWith D.toNNReal φ := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun x => (hφ.hasFDerivAt x).differentiableAt) fun x => ?_
    rw [(hφ.hasFDerivAt x).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, innerSL_apply_norm, Real.coe_toNNReal _ hφ.nonneg]
    exact hφ.norm_grad_le x
  have h := cov_formula hL hφ.continuous_grad.measurable hφ.norm_grad_le
    (ae_of_all _ fun x => (hφ.hasFDerivAt x : HasGradientAt φ (Dφ x) x)) hφ.continuous.measurable hφb
  rw [mixed_part hφ hφb hφ.continuous_grad.measurable hφ.norm_grad_le] at h
  linarith

omit [BorelSpace E] in
theorem gD_self_nonneg (F : E → E) : 0 ≤ gD F F :=
  integral_nonneg fun v => mul_nonneg (by positivity) (integral_nonneg fun x => real_inner_self_nonneg)

/-- From `x ≤ (l/2) A + p/(2l)` for all `l > 0` to `x ≤ √(A p)`. -/
theorem le_sqrt_of_forall {x A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) (h : ∀ l : ℝ, 0 < l → x ≤ l / 2 * A + 1 / (2 * l) * p) :
    x ≤ √(A * p) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.sqrt_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    by_contra hc
    push Not at hc
    have h1 := h (p / x) (by positivity)
    have h2 : p / x / 2 * A + 1 / (2 * (p / x)) * p = (A * p / x + x) / 2 := by field_simp
    rw [h2] at h1
    have h3 : A * p / x < x := by rw [div_lt_iff₀ hx]; nlinarith
    linarith

theorem neg_gD_le {φ : E → ℝ} {Dφ : E → E} {D : ℝ} (hφ : HasBddGrad φ Dφ D) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    {p : ℝ} (hp : ∫ x, φ x ∂(stdGaussian E) = p) (hp0 : 0 < p) {M : E → E} (hM : Measurable M) {C : ℝ}
    (hMb : ∀ x, ‖M x‖ ≤ C) : -gD M Dφ ≤ √(gD M M * p) := by
  have hφb : ∀ x, |φ x| ≤ 1 := fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
  have hDm := hφ.continuous_grad.measurable
  have hE : gD Dφ Dφ ≤ p := by
    rw [energy_eq hφ hφb, hp]
    have hi : Integrable φ (stdGaussian E) := integrable_of_continuous_of_bound hφ.continuous hφb
    have : ∫ x, φ x * φ x ∂(stdGaussian E) ≤ p := by
      rw [← hp]
      exact integral_mono (hi.mul_bdd (c := 1) hφ.continuous.aestronglyMeasurable (ae_of_all _ hφb)) hi
        fun x => mul_le_of_le_one_left (h0 x) (h1 x)
    nlinarith
  refine le_sqrt_of_forall (gD_self_nonneg M) hp0 fun l hl => ?_
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1 / (2 * l))) _)
  have iMM := integrableOn_gD hM hM hMb hMb
  have iMD := integrableOn_gD hM hDm hMb hφ.norm_grad_le
  have iDD := integrableOn_gD hDm hDm hφ.norm_grad_le hφ.norm_grad_le
  rw [gD, gD, gD, ← integral_neg, ← integral_const_mul, ← integral_const_mul, ← integral_add (iMM.const_mul _) (iDD.const_mul _)]
  refine integral_mono iMD.neg ((iMM.const_mul _).add (iDD.const_mul _)) fun v => ?_
  have hpair : -gPair M Dφ v ≤ l / 2 * gPair M M v + 1 / (2 * l) * gPair Dφ Dφ v := by
    have jMM := integrable_inner_gP hM hM hMb hMb v
    have jMD := integrable_inner_gP hM hDm hMb hφ.norm_grad_le v
    have jDD := integrable_inner_gP hDm hDm hφ.norm_grad_le hφ.norm_grad_le v
    rw [gPair, gPair, gPair, ← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (jMM.const_mul _) (jDD.const_mul _)]
    refine integral_mono jMD.neg ((jMM.const_mul _).add (jDD.const_mul _)) fun x => ?_
    have h := real_inner_self_nonneg (x := l • gP v M x + gP v Dφ x)
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (gP v M x) (gP v Dφ x)] at h
    have h2 : l / 2 * ⟪gP v M x, gP v M x⟫ + 1 / (2 * l) * ⟪gP v Dφ x, gP v Dφ x⟫ + ⟪gP v M x, gP v Dφ x⟫ =
        1 / (2 * l) * (l * (l * ⟪gP v M x, gP v M x⟫) + l * ⟪gP v M x, gP v Dφ x⟫ +
          (l * ⟪gP v M x, gP v Dφ x⟫ + ⟪gP v Dφ x, gP v Dφ x⟫)) := by field_simp; ring
    have h3 := mul_nonneg (by positivity : 0 ≤ 1 / (2 * l)) h
    dsimp only
    linarith
  have := mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ 2 * Real.exp (-2 * v))
  dsimp only
  linarith

end NonposCharge.Proofs
