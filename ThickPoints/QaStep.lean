import ThickPoints.QaBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Step M1: one corrugation adds `½γ² v vᵀ` to `∇w ∇wᵀ + Dτ + (Dτ)ᵀ`, up to an arbitrarily small error; then finitely many of them. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace

namespace ThickPoints.Qa

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quadratic form of `∇w ∇wᵀ + Dτ + (Dτ)ᵀ`, polarized. -/
def qf (w : E → ℝ) (τ : E → E) (x a b : E) : ℝ :=
  fderiv ℝ w x a * fderiv ℝ w x b + ⟪fderiv ℝ τ x a, b⟫ + ⟪fderiv ℝ τ x b, a⟫

/-- The gradient, as `C^∞` map. -/
def grad (w : E → ℝ) (x : E) : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w x)

theorem inner_grad (w : E → ℝ) (x a : E) : ⟪grad w x, a⟫ = fderiv ℝ w x a := by
  simp [grad]

variable (E) in
/-- The Riesz map as a linear isometry. -/
def riesz : (E →L[ℝ] ℝ) →ₗᵢ[ℝ] E where
  toFun l := (InnerProductSpace.toDual ℝ E).symm l
  map_add' := by simp
  map_smul' := by simp
  norm_map' := by simp

theorem UB.grad {w : ι → E → ℝ} (hw : UB w) : UB (fun i x => grad (w i) x) :=
  hw.fderiv.clm (riesz E).toContinuousLinearMap

theorem contDiff_grad {w : E → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (Qa.grad w) :=
  (riesz E).contDiff.comp (hw.fderiv_right (by simp))

/-- The new height function. -/
def newW (h : ℝ) (v : E) (γ w : E → ℝ) (x : E) : ℝ := w x + h * (γ x * Real.sin (h⁻¹ * ⟪v, x⟫))

/-- The new tangential motion. -/
def newT (h : ℝ) (v : E) (γ w : E → ℝ) (τ : E → E) (x : E) : E :=
  τ x + ((-h) • ((γ x * Real.sin (h⁻¹ * ⟪v, x⟫)) • grad w x) + (-(h / 8)) • ((γ x * γ x * Real.sin (2 * h⁻¹ * ⟪v, x⟫)) • v))

omit [CompleteSpace E] in
theorem UB.sin_inner (q : ℝ) (v : E) : UB (fun (_ : ι) (x : E) => Real.sin (q * ⟪v, x⟫)) := by
  simpa using UB.sin (ι := ι) (q • innerSL ℝ v)

omit [CompleteSpace E] in
theorem UB.newW {γ w : ι → E → ℝ} (h : ℝ) (v : E) (hγ : UB γ) (hw : UB w) : UB (fun i => newW h v (γ i) (w i)) :=
  hw.add ((UB.const h).mul (hγ.mul (UB.sin_inner _ v)))

theorem UB.newT {γ w : ι → E → ℝ} {τ : ι → E → E} (h : ℝ) (v : E) (hγ : UB γ) (hw : UB w) (hτ : UB τ) : UB (fun i => newT h v (γ i) (w i) (τ i)) :=
  hτ.add (((UB.const (-h)).smul ((hγ.mul (UB.sin_inner _ v)).smul hw.grad)).add
    ((UB.const (-(h / 8))).smul (((hγ.mul hγ).mul (UB.sin_inner _ v)).smul (UB.const v))))

section deriv
variable {h : ℝ} (hh : h ≠ 0) (v : E) {γ w : E → ℝ} {τ : E → E} (hγ : ContDiff ℝ ∞ γ) (hw : ContDiff ℝ ∞ w) (hτ : ContDiff ℝ ∞ τ) (x a : E)

omit [CompleteSpace E] in
theorem hasFDerivAt_sin (q : ℝ) : HasFDerivAt (fun x : E => Real.sin (q * ⟪v, x⟫)) (Real.cos (q * ⟪v, x⟫) • (q • innerSL ℝ v)) x := by
  simpa using ((q • innerSL ℝ v : E →L[ℝ] ℝ).hasFDerivAt (x := x)).sin

omit [CompleteSpace E] in
include hh hγ hw in
theorem fderiv_newW : fderiv ℝ (newW h v γ w) x a = fderiv ℝ w x a + γ x * Real.cos (h⁻¹ * ⟪v, x⟫) * ⟪v, a⟫ + h * Real.sin (h⁻¹ * ⟪v, x⟫) * fderiv ℝ γ x a := by
  have dw := (hw.differentiable (by simp) x).hasFDerivAt
  have dγ := (hγ.differentiable (by simp) x).hasFDerivAt
  have := dw.add ((dγ.mul (hasFDerivAt_sin v x h⁻¹)).const_mul h)
  have e : fderiv ℝ (newW h v γ w) x = _ := this.fderiv
  rw [e]
  simp
  field_simp
  ring

include hh hγ hw hτ in
theorem inner_fderiv_newT (b : E) : ⟪fderiv ℝ (newT h v γ w τ) x a, b⟫ = ⟪fderiv ℝ τ x a, b⟫
    - h * (fderiv ℝ γ x a * Real.sin (h⁻¹ * ⟪v, x⟫) * fderiv ℝ w x b + γ x * Real.sin (h⁻¹ * ⟪v, x⟫) * ⟪fderiv ℝ (grad w) x a, b⟫)
    - γ x * Real.cos (h⁻¹ * ⟪v, x⟫) * ⟪v, a⟫ * fderiv ℝ w x b
    - (h / 4 * γ x * fderiv ℝ γ x a * Real.sin (2 * h⁻¹ * ⟪v, x⟫) + γ x ^ 2 / 4 * Real.cos (2 * h⁻¹ * ⟪v, x⟫) * ⟪v, a⟫) * ⟪v, b⟫ := by
  have hg : ContDiff ℝ ∞ (grad w) := contDiff_grad hw
  have dγ := (hγ.differentiable (by simp) x).hasFDerivAt
  have dτ := (hτ.differentiable (by simp) x).hasFDerivAt
  have dg := (hg.differentiable (by simp) x).hasFDerivAt
  have := dτ.add ((((dγ.mul (hasFDerivAt_sin v x h⁻¹)).smul dg).const_smul (-h)).add
    ((((dγ.mul dγ).mul (hasFDerivAt_sin v x (2 * h⁻¹))).smul_const v).const_smul (-(h / 8))))
  have e : fderiv ℝ (newT h v γ w τ) x = _ := this.fderiv
  rw [e]
  simp [inner_add_left, inner_smul_left, inner_grad]
  field_simp
  ring

/-- The exact error of one step. -/
theorem qf_step (hh : h ≠ 0) (hγ : ContDiff ℝ ∞ γ) (hw : ContDiff ℝ ∞ w) (hτ : ContDiff ℝ ∞ τ) (b : E) :
    qf (newW h v γ w) (newT h v γ w τ) x a b - qf w τ x a b - γ x ^ 2 / 2 * (⟪v, a⟫ * ⟪v, b⟫) =
    h * (Real.sin (h⁻¹ * ⟪v, x⟫) * Real.cos (h⁻¹ * ⟪v, x⟫) * γ x / 2 * (fderiv ℝ γ x a * ⟪v, b⟫ + fderiv ℝ γ x b * ⟪v, a⟫)
      + h * Real.sin (h⁻¹ * ⟪v, x⟫) ^ 2 * (fderiv ℝ γ x a * fderiv ℝ γ x b)
      - γ x * Real.sin (h⁻¹ * ⟪v, x⟫) * (⟪fderiv ℝ (grad w) x a, b⟫ + ⟪fderiv ℝ (grad w) x b, a⟫)) := by
  unfold qf
  rw [fderiv_newW hh v hγ hw, fderiv_newW hh v hγ hw, inner_fderiv_newT hh v hγ hw hτ, inner_fderiv_newT hh v hγ hw hτ, mul_assoc 2, Real.sin_two_mul, Real.cos_two_mul]
  ring

end deriv

theorem one_step {γ w : ι → E → ℝ} {τ : ι → E → E} (v : E) (hγ : UB γ) (hw : UB w) (hτ : UB τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w' : ι → E → ℝ) (τ' : ι → E → E), UB w' ∧ UB τ' ∧
      ∀ i x a b, |qf (w' i) (τ' i) x a b - qf (w i) (τ i) x a b - γ i x ^ 2 / 2 * (⟪v, a⟫ * ⟪v, b⟫)| ≤ ε * (‖a‖ * ‖b‖) := by
  obtain ⟨A, hA⟩ := hγ.norm_le
  obtain ⟨A', hA'⟩ := hγ.fderiv.norm_le
  obtain ⟨D, hD⟩ := hw.grad.fderiv.norm_le
  set M := |A| * |A'| * ‖v‖ + |A'| ^ 2 + 2 * |A| * |D|
  have hM : 0 ≤ M := by positivity
  set h := min 1 (ε / (M + 1))
  have hh : 0 < h := lt_min one_pos (by positivity)
  have hhM : h * M ≤ ε := by
    have h1 : h * (M + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨_, _, hγ.newW h v hw, UB.newT h v hγ hw hτ, fun i x a b => ?_⟩
  rw [qf_step v x a hh.ne' (hγ.smooth i) (hw.smooth i) (hτ.smooth i), abs_mul, abs_of_pos hh]
  have h1 : |γ i x| ≤ |A| := (hA i x).trans (le_abs_self _)
  have h2 : ∀ a, |fderiv ℝ (γ i) x a| ≤ |A'| * ‖a‖ := fun a =>
    ((fderiv ℝ (γ i) x).le_opNorm a).trans (mul_le_mul_of_nonneg_right ((hA' i x).trans (le_abs_self _)) (norm_nonneg _))
  have h3 : ∀ a b, |⟪fderiv ℝ (Qa.grad (w i)) x a, b⟫| ≤ |D| * (‖a‖ * ‖b‖) := fun a b => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ (Qa.grad (w i)) x).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right ((hD i x).trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _)
  have h4 : ∀ a, |⟪v, a⟫| ≤ ‖v‖ * ‖a‖ := fun a => abs_real_inner_le_norm _ _
  set s := Real.sin (h⁻¹ * ⟪v, x⟫)
  set c := Real.cos (h⁻¹ * ⟪v, x⟫)
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have e1 : |s * c * γ i x / 2 * (fderiv ℝ (γ i) x a * ⟪v, b⟫ + fderiv ℝ (γ i) x b * ⟪v, a⟫)| ≤ |A| * |A'| * ‖v‖ * (‖a‖ * ‖b‖) := by
    have k1 : |s * c * γ i x / 2| ≤ |A| / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_two]
      have : |s| * |c| ≤ 1 := (mul_le_mul hs hc (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have := mul_le_mul this h1 (abs_nonneg _) zero_le_one
      linarith
    have k2 : |fderiv ℝ (γ i) x a * ⟪v, b⟫ + fderiv ℝ (γ i) x b * ⟪v, a⟫| ≤ |A'| * ‖a‖ * (‖v‖ * ‖b‖) + |A'| * ‖b‖ * (‖v‖ * ‖a‖) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_mul (h2 a) (h4 b) (abs_nonneg _) (by positivity)
      · exact mul_le_mul (h2 b) (h4 a) (abs_nonneg _) (by positivity)
    rw [abs_mul]
    refine (mul_le_mul k1 k2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have e2 : |h * s ^ 2 * (fderiv ℝ (γ i) x a * fderiv ℝ (γ i) x b)| ≤ |A'| ^ 2 * (‖a‖ * ‖b‖) := by
    have k1 : |h * s ^ 2| ≤ 1 := by
      rw [abs_mul, abs_of_pos hh, abs_pow]
      exact (mul_le_mul (min_le_left _ _) (pow_le_one₀ (abs_nonneg _) hs) (by positivity) zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul, abs_mul (fderiv ℝ (γ i) x a)]
    refine (mul_le_mul k1 (mul_le_mul (h2 a) (h2 b) (abs_nonneg _) (by positivity)) (by positivity) zero_le_one).trans_eq (by ring)
  have e3 : |γ i x * s * (⟪fderiv ℝ (Qa.grad (w i)) x a, b⟫ + ⟪fderiv ℝ (Qa.grad (w i)) x b, a⟫)| ≤ 2 * |A| * |D| * (‖a‖ * ‖b‖) := by
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul h1 hs (abs_nonneg _) (abs_nonneg _)) ((abs_add_le _ _).trans (add_le_add (h3 a b) (h3 b a))) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)) hh.le).trans ?_
  calc _ = h * M * (‖a‖ * ‖b‖) := by simp only [M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hhM (by positivity)

/-- Finitely many corrugations: every sum of squares `Σ ½γ_k² v_k v_kᵀ` is reached up to `ε`. -/
theorem exists_sum {κ : Type*} (s : Finset κ) (v : κ → E) {γ : κ → ι → E → ℝ} (hγ : ∀ k, UB (γ k)) :
    ∀ {ε : ℝ}, 0 < ε → ∃ (w : ι → E → ℝ) (τ : ι → E → E), UB w ∧ UB τ ∧
      ∀ i x a b, |qf (w i) (τ i) x a b - ∑ k ∈ s, γ k i x ^ 2 / 2 * (⟪v k, a⟫ * ⟪v k, b⟫)| ≤ ε * (‖a‖ * ‖b‖) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨fun _ _ => 0, fun _ _ => 0, UB.const 0, UB.const 0, fun i x a b => ?_⟩
    simp [qf]
    positivity
  | insert k s hk ih =>
    intro ε hε
    obtain ⟨w, τ, hw, hτ, h⟩ := ih (half_pos hε)
    obtain ⟨w', τ', hw', hτ', h'⟩ := one_step (v k) (hγ k) hw hτ (half_pos hε)
    refine ⟨w', τ', hw', hτ', fun i x a b => ?_⟩
    rw [Finset.sum_insert hk]
    calc _ = |(qf (w' i) (τ' i) x a b - qf (w i) (τ i) x a b - γ k i x ^ 2 / 2 * (⟪v k, a⟫ * ⟪v k, b⟫))
          + (qf (w i) (τ i) x a b - ∑ k ∈ s, γ k i x ^ 2 / 2 * (⟪v k, a⟫ * ⟪v k, b⟫))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (h' i x a b) (h i x a b)).trans_eq (by ring))

end ThickPoints.Qa
