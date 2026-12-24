import ThickPoints.HcRadial

/-!
# Step H2: proofs

With `k_x = bandVec K a b x` and `κ_x(t) = gradVec K a b x t`, the derivative of `x ↦ k_x` in the direction `t`:
* the second claim is the mean value inequality, since the derivative of `x ↦ κ_x(t)` in the direction `w` has norm at most `M ‖t‖ ‖w‖`;
* the third claim: `⟪κ_x(t), k_x⟫ = 0` because `‖k_x‖²` does not depend on `x`, and the derivative of `r ↦ ⟪κ_x(t), k_{x+ry}⟫` is
  `⟪κ_x(t), κ_{x+ry}(y)⟫ = τ²⟪t,y⟫ + O(τ M ‖t‖ ‖y‖² r)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open HigherDimLFPP (Rd WN IsLFPPKernel bandVec)
open NonposCharge.Proofs
open ThickPoints.Hb (dK)
open scoped RealInnerProductSpace

namespace ThickPoints.Hc

variable {d : ℕ} {S₁ S₂ a b : ℝ} {K : Rd d → ℝ}

/-- `τ² = S₁ (a⁻² - b⁻²) / 2`. -/
def tauSq (S₁ a b : ℝ) : ℝ := S₁ * (a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2

/-- `M² = S₂ (a⁻⁴ - b⁻⁴) / 4`. -/
def hessSq (S₂ a b : ℝ) : ℝ := S₂ * (a⁻¹ ^ 4 - b⁻¹ ^ 4) / 4

theorem inv_pow_sub_nonneg (ha : 0 < a) (hab : a ≤ b) (n : ℕ) : 0 ≤ a⁻¹ ^ n - b⁻¹ ^ n :=
  sub_nonneg.2 (pow_le_pow_left₀ (inv_nonneg.2 (ha.le.trans hab)) (inv_anti₀ ha hab) n)

/-- `κ_x` is linear. -/
theorem gradVec_add_smul (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) (x t t' : Rd d) (c : ℝ) :
    gradVec K a b x (c • t + t') = c • gradVec K a b x t + gradVec K a b x t' := by
  simp only [gradVec_eq_fderiv hK ha, map_add, map_smul]

/-- **Claim 1.** -/
theorem inner_gradVec (hK : IsLFPPKernel K) (h : ∀ e : Rd d, ‖e‖ = 1 → ∫ x, (fderiv ℝ K x e) ^ 2 = S₁) (ha : 0 < a) (hab : a ≤ b)
    (x t t' : Rd d) : ⟪gradVec K a b x t, gradVec K a b x t'⟫ = tauSq S₁ a b * ⟪t, t'⟫ := by
  rw [gradVec_eq_bandLp hK ha, gradVec_eq_bandLp hK ha, inner_bandLp, integral_fderiv_mul (isBump hK) h,
    show -((d : ℝ) + 1) / 2 - 1 + (-((d : ℝ) + 1) / 2 - 1) + d = -((2 : ℕ) : ℝ) - 1 by push_cast; ring,
    integral_rpow_Ioo ha hab 2 two_pos, tauSq, inv_pow, inv_pow]
  push_cast; ring

/-- The derivative of `x ↦ κ_x(t)`. -/
theorem fderiv_gradVec (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) (x t w : Rd d) :
    fderiv ℝ (fun x => gradVec K a b x t) x w = bandLp ha b (-((d : ℝ) + 1) / 2 - 1 - 1) (((isBump hK).dir t).dir w) x := by
  rw [funext fun x => gradVec_eq_bandLp hK ha b x t]
  exact congrFun (fderiv_bandLp ha b _ ((isBump hK).dir t) w) x

theorem differentiable_gradVec (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) (t : Rd d) : Differentiable ℝ fun x => gradVec K a b x t := by
  rw [funext fun x => gradVec_eq_bandLp hK ha b x t]
  exact (contDiff_bandLp ha b _ ((isBump hK).dir t)).differentiable (by simp)

theorem norm_fderiv_gradVec_le (hK : IsLFPPKernel K)
    (h : ∀ v e : Rd d, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, (fderiv ℝ (fun y => fderiv ℝ K y e) x v) ^ 2 ≤ S₂) (ha : 0 < a) (hab : a ≤ b)
    (x t : Rd d) : ‖fderiv ℝ (fun x => gradVec K a b x t) x‖ ≤ √(hessSq S₂ a b) * ‖t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 : ‖fderiv ℝ (fun x => gradVec K a b x t) x w‖ ^ 2 ≤ hessSq S₂ a b * (‖t‖ * ‖w‖) ^ 2 := by
    rw [fderiv_gradVec hK ha, ← real_inner_self_eq_norm_sq, inner_bandLp,
      show -((d : ℝ) + 1) / 2 - 1 - 1 + (-((d : ℝ) + 1) / 2 - 1 - 1) + d = -((4 : ℕ) : ℝ) - 1 by push_cast; ring,
      integral_rpow_Ioo ha hab 4 (by norm_num)]
    have h2 := integral_fderiv_fderiv_le (isBump hK) h w t
    simp_rw [sq (fderiv ℝ _ _ w)] at h2
    have h3 := inv_pow_sub_nonneg ha hab 4
    rw [inv_pow, inv_pow] at h3
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [hessSq, inv_pow, inv_pow]; push_cast; ring
  rw [mul_assoc, ← Real.sqrt_sq (mul_nonneg (norm_nonneg t) (norm_nonneg w)), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le h1

/-- **Claim 2.** -/
theorem norm_gradVec_sub_le (hK : IsLFPPKernel K)
    (h : ∀ v e : Rd d, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, (fderiv ℝ (fun y => fderiv ℝ K y e) x v) ^ 2 ≤ S₂) (ha : 0 < a) (hab : a ≤ b)
    (x x' t : Rd d) : ‖gradVec K a b x t - gradVec K a b x' t‖ ≤ √(hessSq S₂ a b) * ‖t‖ * ‖x - x'‖ := by
  have hu : Convex ℝ (univ : Set (Rd d)) := convex_univ
  have h1 := hu.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => gradVec K a b x t) (C := √(hessSq S₂ a b) * ‖t‖)
    (fun z _ => differentiable_gradVec hK ha b t z) (fun z _ => norm_fderiv_gradVec_le hK h ha hab z t) (mem_univ x') (mem_univ x)
  exact h1

/-- `k` and `κ` at the same point are orthogonal, since `‖k_x‖` is constant. -/
theorem inner_gradVec_bandVec_self (hK : IsLFPPKernel K) (ha : 0 < a) (hab : a ≤ b) (x t : Rd d) :
    ⟪gradVec K a b x t, bandVec K a b x⟫ = 0 := by
  have h1 := ((contDiff_bandVec hK ha b).differentiable (by simp) x).hasFDerivAt
  have h2 := (h1.inner ℝ h1).fderiv
  have h3 : (fun x => ⟪bandVec K a b x, bandVec K a b x⟫) = fun _ => Real.log (b / a) := funext fun x => by
    rw [real_inner_self_eq_norm_sq, HigherDimLFPP.norm_bandVec_sq hK ha hab]
  have h4 := congrArg (fun L => L t) h2
  simp only [h3, fderiv_fun_const, Pi.zero_apply, zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ← gradVec_eq_fderiv hK ha] at h4
  rw [real_inner_comm] at h4 ⊢
  linarith [real_inner_comm (bandVec K a b x) (gradVec K a b x t)]

/-- **Claim 3.** -/
theorem abs_inner_gradVec_bandVec_sub_le (hK : IsLFPPKernel K) (h : ∀ e : Rd d, ‖e‖ = 1 → ∫ x, (fderiv ℝ K x e) ^ 2 = S₁)
    (h' : ∀ v e : Rd d, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, (fderiv ℝ (fun y => fderiv ℝ K y e) x v) ^ 2 ≤ S₂) (ha : 0 < a) (hab : a ≤ b)
    (x y t : Rd d) : |⟪gradVec K a b x t, bandVec K a b (x + y)⟫ - tauSq S₁ a b * ⟪t, y⟫| ≤
      √(tauSq S₁ a b) * √(hessSq S₂ a b) * ‖t‖ * ‖y‖ ^ 2 / 2 := by
  set C := √(tauSq S₁ a b) * √(hessSq S₂ a b) * ‖t‖ * ‖y‖ ^ 2 with hC
  have hn : ‖gradVec K a b x t‖ = √(tauSq S₁ a b) * ‖t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (gradVec K a b x t)), ← real_inner_self_eq_norm_sq, inner_gradVec hK h ha hab, real_inner_self_eq_norm_sq,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg t)]
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ⟪gradVec K a b x t, bandVec K a b (x + r • y)⟫ - r * (tauSq S₁ a b * ⟪t, y⟫))
      (⟪gradVec K a b x t, gradVec K a b (x + r • y) y⟫ - tauSq S₁ a b * ⟪t, y⟫) r := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => x + r • y) y r := by simpa using ((hasDerivAt_id r).smul_const y).const_add x
    have h2 := ((contDiff_bandVec hK ha b).differentiable (by simp) (x + r • y)).hasFDerivAt.comp_hasDerivAt r h1
    rw [← gradVec_eq_fderiv hK ha] at h2
    have h3 := (innerSL ℝ (gradVec K a b x t)).hasFDerivAt.comp_hasDerivAt r h2
    exact (h3.sub ((hasDerivAt_id r).mul_const (tauSq S₁ a b * ⟪t, y⟫))).congr_deriv (by simp)
  have hb : ∀ r ∈ Ico (0 : ℝ) 1, ‖⟪gradVec K a b x t, gradVec K a b (x + r • y) y⟫ - tauSq S₁ a b * ⟪t, y⟫‖ ≤ C * r := fun r hr => by
    rw [← inner_gradVec hK h ha hab x t y, ← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_gradVec_sub_le hK h' ha hab (x + r • y) x y) (norm_nonneg _)).trans_eq ?_
    rw [hn, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1, hC]; ring
  have hB : ∀ r : ℝ, HasDerivAt (fun r : ℝ => C * r ^ 2 / 2) (C * r) r := fun r => by
    have h1 := (((hasDerivAt_id r).pow 2).const_mul C).div_const 2
    refine h1.congr_deriv ?_
    simp; ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => (hd r).hasDerivWithinAt)
    (by simp [inner_gradVec_bandVec_self hK ha hab]) hB hb (right_mem_Icc.2 zero_le_one)
  simpa using h1

/-- **Claim 4**, for any two bands. -/
theorem inner_shift (hK : IsLFPPKernel K) {a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') (x x' y t t' : Rd d) :
    ⟪bandVec K a b (x + y), bandVec K a' b' (x' + y)⟫ = ⟪bandVec K a b x, bandVec K a' b' x'⟫ ∧
    ⟪gradVec K a b (x + y) t, bandVec K a' b' (x' + y)⟫ = ⟪gradVec K a b x t, bandVec K a' b' x'⟫ ∧
    ⟪gradVec K a b (x + y) t, gradVec K a' b' (x' + y) t'⟫ = ⟪gradVec K a b x t, gradVec K a' b' x' t'⟫ := by
  simp only [gradVec_eq_bandLp hK ha, gradVec_eq_bandLp hK ha', bandVec_eq_bandLp hK ha, bandVec_eq_bandLp hK ha', inner_bandLp_shift, and_self]

/-- **Claim 5**: disjoint bands. -/
theorem inner_disjoint (hK : IsLFPPKernel K) {a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') (h : Disjoint (Ioo a b) (Ioo a' b')) (x x' t t' : Rd d) :
    ⟪bandVec K a b x, bandVec K a' b' x'⟫ = 0 ∧ ⟪bandVec K a b x, gradVec K a' b' x' t'⟫ = 0 ∧
    ⟪gradVec K a b x t, bandVec K a' b' x'⟫ = 0 ∧ ⟪gradVec K a b x t, gradVec K a' b' x' t'⟫ = 0 := by
  simp only [gradVec_eq_bandLp hK ha, gradVec_eq_bandLp hK ha', bandVec_eq_bandLp hK ha, bandVec_eq_bandLp hK ha',
    inner_bandLp_disjoint _ _ _ _ h, and_self]

theorem disjoint_bands {a b a' b' : ℝ} (h : b' ≤ a) : Disjoint (Ioo a b) (Ioo a' b') :=
  disjoint_left.2 fun _ h1 h2 => absurd (h2.2.trans_le h) (not_lt.2 h1.1.le)

/-- `τ² ≥ 0`. -/
theorem tauSq_nonneg (hd : 1 ≤ d) (h : ∀ e : Rd d, ‖e‖ = 1 → ∫ x, (fderiv ℝ K x e) ^ 2 = S₁) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ tauSq S₁ a b := by
  have h1 : 0 ≤ S₁ := by
    rw [← h (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)]
    exact integral_nonneg fun x => sq_nonneg _
  exact div_nonneg (mul_nonneg h1 (inv_pow_sub_nonneg ha hab 2)) two_pos.le

/-- **H2.** -/
theorem main_H2 : StH2 := by
  intro d hd K hK S₁ S₂ h h' a b ha hab
  have e : √(S₁ * (a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) ^ 2 = tauSq S₁ a b := Real.sq_sqrt (tauSq_nonneg hd h ha hab.le)
  dsimp only
  rw [e]
  exact ⟨gradVec_add_smul hK ha b, inner_gradVec hK h ha hab.le, norm_gradVec_sub_le hK h' ha hab.le,
    abs_inner_gradVec_bandVec_sub_le hK h h' ha hab.le, fun x x' y t t' => inner_shift hK ha ha x x' y t t',
    fun a' b' ha' _ hb' => inner_disjoint hK ha ha' (disjoint_bands hb')⟩

/-- `‖k_x‖² = log(b/a)` (the last clause of claim 5 in the text of the step). -/
theorem norm_bandVec_sq (hK : IsLFPPKernel K) (ha : 0 < a) (hab : a ≤ b) (x : Rd d) : ‖bandVec K a b x‖ ^ 2 = Real.log (b / a) :=
  HigherDimLFPP.norm_bandVec_sq hK ha hab x

/-- The common value `S₁` exists for every admissible kernel, in the words of `StH2`. -/
theorem exists_S₁ (hK : IsLFPPKernel K) : ∃ S₁ : ℝ, ∀ e : Rd d, ‖e‖ = 1 → ∫ x, dK K e x ^ 2 = S₁ := exists_firstDeriv hK

end ThickPoints.Hc
