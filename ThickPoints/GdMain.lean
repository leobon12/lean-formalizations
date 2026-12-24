import ThickPoints.GdDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# One step of the moving surface: the proof (step G5)

The map `P` is a contraction with factor `1/8`, so `x = z + P x` has exactly one solution for every `z`;
the estimate for the new defining function is the chain rule. Only completeness of `E` is used.
-/

set_option autoImplicit false

open scoped NNReal

namespace ThickPoints.Gd

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `‖DP‖ ≤ 1/8` makes `P` a `1/8`-Lipschitz map. -/
theorem norm_image_sub_le {P : E → E} (hP : Differentiable ℝ P) (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8) (x y : E) :
    ‖P x - P y‖ ≤ 1 / 8 * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hP z) (fun z _ => h1 z)
    (Set.mem_univ y) (Set.mem_univ x)

/-- `Ψ = id − P` expands distances at least by the factor `7/8`. -/
theorem le_norm_step_sub {P : E → E} (hP : Differentiable ℝ P) (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8) (x y : E) :
    7 / 8 * ‖x - y‖ ≤ ‖(x - P x) - (y - P y)‖ := by
  have h := norm_image_sub_le hP h1 x y
  have h2 : ‖x - y‖ ≤ ‖(x - P x) - (y - P y)‖ + ‖P x - P y‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; abel
  linarith

/-- `Ψ = id − P` expands distances at most by the factor `9/8`. -/
theorem norm_step_sub_le {P : E → E} (hP : Differentiable ℝ P) (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8) (x y : E) :
    ‖(x - P x) - (y - P y)‖ ≤ 9 / 8 * ‖x - y‖ := by
  have h := norm_image_sub_le hP h1 x y
  have h2 : ‖(x - P x) - (y - P y)‖ ≤ ‖x - y‖ + ‖P x - P y‖ := by
    refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
    congr 1; abel
  linarith

/-- `Ψ = id − P` is bijective (Banach's fixed point theorem). -/
theorem step_bijective [CompleteSpace E] {P : E → E} (hP : Differentiable ℝ P)
    (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8) : Function.Bijective (fun x => x - P x) := by
  constructor
  · intro x y hxy
    have h := le_norm_step_sub hP h1 x y
    rw [show x - P x = y - P y from hxy, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · intro z
    have hc : ContractingWith (1 / 8 : ℝ≥0) (fun x => z + P x) := by
      refine ⟨by rw [div_lt_one] <;> norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
      simpa using norm_image_sub_le hP h1 x y
    exact ⟨hc.fixedPoint, sub_eq_iff_eq_add.2 hc.fixedPoint_isFixedPt.symm⟩

/-- `Ψ = id − P` as a homeomorphism. -/
noncomputable def stepHomeo [CompleteSpace E] {P : E → E} (hP : Differentiable ℝ P)
    (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8) : E ≃ₜ E where
  toEquiv := Equiv.ofBijective _ (step_bijective hP h1)
  continuous_toFun := (differentiable_id.sub hP).continuous
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun a b => ?_).continuous
    obtain ⟨x, rfl⟩ := (Equiv.ofBijective _ (step_bijective hP h1)).surjective a
    obtain ⟨y, rfl⟩ := (Equiv.ofBijective _ (step_bijective hP h1)).surjective b
    have h := le_norm_step_sub hP h1 x y
    have h0 := norm_nonneg (x - y)
    rw [Equiv.invFun_as_coe, Equiv.symm_apply_apply, Equiv.symm_apply_apply, dist_eq_norm, dist_eq_norm]
    change ‖x - y‖ ≤ 2 * ‖(x - P x) - (y - P y)‖
    linarith

@[simp] theorem stepHomeo_apply [CompleteSpace E] {P : E → E} (hP : Differentiable ℝ P)
    (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8) (x : E) : stepHomeo hP h1 x = x - P x := rfl

/-- The chain rule for `f ∘ (id − P)`. -/
theorem hasFDerivAt_step {f : E → ℝ} {P : E → E} (hf : Differentiable ℝ f) (hP : Differentiable ℝ P) (x : E) :
    HasFDerivAt (fun x => f (x - P x))
      ((fderiv ℝ f (x - P x)).comp (ContinuousLinearMap.id ℝ E - fderiv ℝ P x)) x :=
  (hf (x - P x)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hP x).hasFDerivAt)

/-- The new gradient is at least `7/8` of the old one. -/
theorem le_norm_fderiv_step {f : E → ℝ} {P : E → E} (hf : Differentiable ℝ f) (hP : Differentiable ℝ P)
    (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8) (x : E) :
    7 / 8 * ‖fderiv ℝ f (x - P x)‖ ≤ ‖fderiv ℝ (fun x => f (x - P x)) x‖ := by
  rw [(hasFDerivAt_step hf hP x).fderiv]
  set L := fderiv ℝ f (x - P x)
  have h2 : ‖L.comp (fderiv ℝ P x)‖ ≤ ‖L‖ * (1 / 8) :=
    (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _))
  have h3 : ‖L‖ ≤ ‖L.comp (ContinuousLinearMap.id ℝ E - fderiv ℝ P x)‖ + ‖L.comp (fderiv ℝ P x)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; ext v; simp
  linarith

/-- **The new defining function is controlled at the scale `ℓ`.** No completeness is needed. -/
theorem RelGrad.step {f : E → ℝ} {P : E → E} {l R : ℝ} (hl : 0 < l) (hR : 4 ≤ R) (hf : RelGrad f (R * l))
    (hP : Differentiable ℝ P) (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8)
    (h2 : ∀ x y, ‖fderiv ℝ P y - fderiv ℝ P x‖ ≤ ‖y - x‖ / (8 * l)) :
    RelGrad (fun x => f (x - P x)) l := by
  have hlow := le_norm_fderiv_step hf.diff hP h1
  refine ⟨fun x => (hasFDerivAt_step hf.diff hP x).differentiableAt, fun x h0 => ?_, fun x y hxy => ?_⟩
  · have h := hlow x
    rw [h0, norm_zero] at h
    exact hf.ne_zero (x - P x) (norm_le_zero_iff.1 (by linarith))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hlow x) (div_nonneg (norm_nonneg _) hl.le))
    rw [(hasFDerivAt_step hf.diff hP x).fderiv, (hasFDerivAt_step hf.diff hP y).fderiv]
    have hΨ := norm_step_sub_le hP h1 y x
    have hRl : 4 * l ≤ R * l := mul_le_mul_of_nonneg_right hR hl.le
    have ht := norm_nonneg (y - x)
    have hf2 := hf.lip (x - P x) (y - P y) (by linarith)
    set L := fderiv ℝ f (x - P x)
    set M := fderiv ℝ f (y - P y)
    set t := ‖y - x‖
    have hL := norm_nonneg L
    have hML : ‖M - L‖ ≤ ‖L‖ * (9 / 8 * t / (4 * l)) :=
      hf2.trans (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hΨ (by positivity) hRl) hL)
    have hid : ‖ContinuousLinearMap.id ℝ E - fderiv ℝ P y‖ ≤ 9 / 8 :=
      (norm_sub_le _ _).trans (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E), h1 y])
    have e : M.comp (ContinuousLinearMap.id ℝ E - fderiv ℝ P y) - L.comp (ContinuousLinearMap.id ℝ E - fderiv ℝ P x)
        = (M - L).comp (ContinuousLinearMap.id ℝ E - fderiv ℝ P y) - L.comp (fderiv ℝ P y - fderiv ℝ P x) := by
      ext v; simp; ring
    rw [e]
    calc _ ≤ ‖M - L‖ * ‖ContinuousLinearMap.id ℝ E - fderiv ℝ P y‖ + ‖L‖ * ‖fderiv ℝ P y - fderiv ℝ P x‖ :=
          (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ ‖L‖ * (9 / 8 * t / (4 * l)) * (9 / 8) + ‖L‖ * (t / (8 * l)) := by
          have := h2 x y
          gcongr
      _ = 113 / 256 * (‖L‖ * t / l) := by field_simp; ring
      _ ≤ 7 / 8 * (‖L‖ * t / l) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

/-- A smaller scale is a weaker condition. -/
theorem RelGrad.mono {f : E → ℝ} {ρ ρ' : ℝ} (hf : RelGrad f ρ) (h0 : 0 < ρ') (h : ρ' ≤ ρ) : RelGrad f ρ' :=
  ⟨hf.diff, hf.ne_zero, fun x y hxy => (hf.lip x y (hxy.trans h)).trans (by gcongr)⟩

/-- The start of the iteration: a nonzero linear functional (plus a constant) is controlled at every scale. -/
theorem relGrad_linear (L : E →L[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : RelGrad (fun x => L x + c) ρ := by
  have h : ∀ x, fderiv ℝ (fun x => L x + c) x = L := fun x => (L.hasFDerivAt.add_const c).fderiv
  refine ⟨L.differentiable.add_const c, fun x => by rwa [h], fun x y _ => ?_⟩
  rw [h, h, sub_self, norm_zero]
  positivity

/-- **G5 in a complete normed space.** -/
theorem step_complete [CompleteSpace E] {f : E → ℝ} {P : E → E} {l R : ℝ} (hl : 0 < l) (hR : 4 ≤ R)
    (hf : RelGrad f (R * l)) (hP : Differentiable ℝ P) (h1 : ∀ x, ‖fderiv ℝ P x‖ ≤ 1 / 8)
    (h2 : ∀ x y, ‖fderiv ℝ P y - fderiv ℝ P x‖ ≤ ‖y - x‖ / (8 * l)) :
    Function.Bijective (fun x => x - P x) ∧
      (∀ x y, ‖x - y‖ ≤ 2 * ‖(x - P x) - (y - P y)‖) ∧ RelGrad (fun x => f (x - P x)) l := by
  refine ⟨step_bijective hP h1, fun x y => ?_, hf.step hl hR hP h1 h2⟩
  linarith [le_norm_step_sub hP h1 x y, norm_nonneg (x - y)]

/-- **Step G5.** -/
theorem main_G5 : StG5 :=
  fun _ _ _ _ _ hl hR hf hP h1 h2 => step_complete hl hR hf hP h1 h2

end ThickPoints.Gd
