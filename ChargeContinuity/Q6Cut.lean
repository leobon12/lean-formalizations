import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Cutoffs between two sets at distance `a`

`exists_cutoff`: constants `C j`, which depend on the space and on `j` only, such that for every two sets `A₁, A₂` with `a ≤ dist x y` for `x ∈ A₁`, `y ∈ A₂`, there is a smooth `ψ : V → [0,1]`, `1` on `A₁`, `0` on `A₂`, `‖∂^j ψ‖ ≤ C j / a^j` for ALL `j`.
The sets need not be closed or bounded, and may be empty.
Proof: for `a = 1` convolve the indicator of the `1/2`-neighbourhood of `A₁` with a fixed bump of radius `1/2`; then scale.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Function
open scoped Convolution ContDiff

namespace ChargeContinuity.Q6

section Conv

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- all derivatives of `f ⋆ g` are bounded by the integral of the derivative of `g`, if `|f| ≤ 1` -/
theorem norm_iteratedFDeriv_conv_le {f : V → ℝ} (hf : LocallyIntegrable f volume) (hf1 : ∀ x, ‖f x‖ ≤ 1) (j : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ x, ‖iteratedFDeriv ℝ j (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ ∫ t, ‖iteratedFDeriv ℝ j g t‖ := by
  induction j with
  | zero =>
    intro F _ _ g hg hc x
    simp only [norm_iteratedFDeriv_zero]
    rw [convolution_def]
    have hi : Integrable (fun t => ‖g (x - t)‖) volume := ((hg.continuous.integrable_of_hasCompactSupport hc).norm).comp_sub_left x
    refine (norm_integral_le_of_norm_le hi (.of_forall fun t => ?_)).trans (integral_sub_left_eq_self (fun t => ‖g t‖) volume x).le
    simp only [ContinuousLinearMap.lsmul_apply, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf1 t)
  | succ j ih =>
    intro F _ _ g hg hc x
    have h1 : fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) = f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fderiv ℝ g) := by
      funext y
      rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf (hg.of_le (by simp)) y).fderiv, convolution_def, convolution_def]
      refine integral_congr_ae (.of_forall fun t => ?_)
      ext v
      simp [ContinuousLinearMap.precompR]
    rw [← norm_iteratedFDeriv_fderiv, h1]
    refine (ih (hg.fderiv_right (by simp)) (hc.fderiv (𝕜 := ℝ)) x).trans (le_of_eq ?_)
    simp only [norm_iteratedFDeriv_fderiv]

end Conv

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- distance one -/
theorem exists_cutoff_one : ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ A₁ A₂ : Set V, (∀ x ∈ A₁, ∀ y ∈ A₂, 1 ≤ dist x y) →
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ A₁, ψ x = 1) ∧ (∀ x ∈ A₂, ψ x = 0) ∧ ∀ j x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ C j := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  let b : ContDiffBump (0 : V) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : V → ℝ := b.normed volume
  refine ⟨fun j => max 1 (∫ t, ‖iteratedFDeriv ℝ j φ t‖), fun j => le_max_left _ _, fun A₁ A₂ h => ?_⟩
  let S : Set V := thickening (1 / 2) A₁
  let f : V → ℝ := S.indicator fun _ => 1
  have hS : MeasurableSet S := isOpen_thickening.measurableSet
  have hf : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hS
  have hf0 : ∀ x, 0 ≤ f x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have hf1 : ∀ x, f x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le_one) x
  have hfn : ∀ x, ‖f x‖ ≤ 1 := fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hφc : HasCompactSupport φ := b.hasCompactSupport_normed
  have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hval : ∀ x, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x = ∫ t, f (x - t) * φ t := fun x => by
    rw [convolution_eq_swap]; simp
  have hle : ∀ x t, ‖f (x - t) * φ t‖ ≤ φ t := fun x t => by
    rw [norm_mul, Real.norm_of_nonneg (b.nonneg_normed t)]
    exact mul_le_of_le_one_left (b.nonneg_normed t) (hfn _)
  have hsupp : ∀ t, φ t ≠ 0 → ‖t‖ < 1 / 2 := fun t ht => by
    have : t ∈ support (b.normed volume) := ht
    rw [b.support_normed_eq] at this; exact mem_ball_zero_iff.1 this
  refine ⟨f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ, hφc.contDiff_convolution_right _ hf hφ, fun x => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun j x => ?_⟩
  · rw [hval]; exact integral_nonneg fun t => mul_nonneg (hf0 _) (b.nonneg_normed t)
  · rw [hval]
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le hφi (.of_forall (hle x))).trans ?_)
    exact b.integral_normed.le
  · rw [hval, ← b.integral_normed (μ := volume)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : φ t = 0
    · change f (x - t) * φ t = φ t; rw [ht, mul_zero]
    · have : x - t ∈ S := mem_thickening_iff.2 ⟨x, hx, by simpa [dist_eq_norm] using hsupp t ht⟩
      change f (x - t) * φ t = φ t
      rw [show f (x - t) = 1 from indicator_of_mem this _, one_mul]
  · rw [hval]
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    by_cases ht : φ t = 0
    · change f (x - t) * φ t = 0; rw [ht, mul_zero]
    · have : x - t ∉ S := fun hm => by
        obtain ⟨z, hz, hzx⟩ := mem_thickening_iff.1 hm
        have h1 := h z hz x hx
        have h2 : dist (x - t) x < 1 / 2 := by simpa [dist_eq_norm] using hsupp t ht
        linarith [dist_triangle_left z x (x - t)]
      change f (x - t) * φ t = 0
      rw [show f (x - t) = 0 from indicator_of_notMem this _, zero_mul]
  · exact (norm_iteratedFDeriv_conv_le hf hfn j hφ hφc x).trans (le_max_right _ _)

omit [FiniteDimensional ℝ V] in
/-- the derivatives of `x ↦ f(c(x - o))` -/
theorem norm_iteratedFDeriv_scale_le {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (o : V) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ j (fun y => f (c • (y - o))) x‖ ≤ c ^ j * ‖iteratedFDeriv ℝ j f (c • (x - o))‖ := by
  have h1 := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z => f (c • z)) j o x
  have h2 := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) c (hf.of_le (by exact_mod_cast le_top) : ContDiff ℝ (j : ℕ) f)
  rw [h1, h2, norm_smul, norm_pow, Real.norm_of_nonneg hc]

/-- **`StQ6` (a).** -/
theorem exists_cutoff : ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ (A₁ A₂ : Set V) (a : ℝ), 0 < a → (∀ x ∈ A₁, ∀ y ∈ A₂, a ≤ dist x y) →
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ A₁, ψ x = 1) ∧ (∀ x ∈ A₂, ψ x = 0) ∧ ∀ j x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ C j / a ^ j := by
  obtain ⟨C, hC1, hC⟩ := exists_cutoff_one (V := V)
  refine ⟨C, hC1, fun A₁ A₂ a ha h => ?_⟩
  have key : ∀ x, a • (a⁻¹ • x : V) = x := fun x => smul_inv_smul₀ ha.ne' x
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hC {x | a • x ∈ A₁} {x | a • x ∈ A₂} fun x hx y hy => by
    have := h _ hx _ hy
    rw [dist_smul₀, Real.norm_of_nonneg ha.le] at this
    exact le_of_mul_le_mul_left (by linarith) ha
  refine ⟨fun x => ψ (a⁻¹ • (x - 0)), h1.comp ((contDiff_id.sub contDiff_const).const_smul _), fun x => h2 _, fun x hx => h3 _ ?_, fun x hx => h4 _ ?_, fun j x => ?_⟩
  · simpa [key] using hx
  · simpa [key] using hx
  · refine (norm_iteratedFDeriv_scale_le h1 0 (inv_nonneg.2 ha.le) j x).trans ?_
    rw [div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (h5 _ _) (by positivity)

end ChargeContinuity.Q6
