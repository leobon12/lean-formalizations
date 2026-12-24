import ThickPoints.SkelRT7
import Mathlib

/-!
# Step H8 (two starting points), part 2: the vectors

* `norm_phi_sub_le`: `φ(w) = w/(1+|w|)` has the Lipschitz constant `2`.
* `gauss_diff`: `g_i(x) - g_i(x')` is a centered Gaussian vector.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Mb

open ThickPoints.RT7

variable {d m : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `φ` is Lipschitz with the constant `2`. -/
theorem norm_phi_sub_le (w w' : Space m) : ‖phi w - phi w'‖ ≤ 2 * ‖w - w'‖ := by
  have hw := norm_nonneg w
  have hw' := norm_nonneg w'
  have h : phi w - phi w' = (1 + ‖w‖)⁻¹ • (w - w') + ((1 + ‖w‖)⁻¹ * (‖w'‖ - ‖w‖) * (1 + ‖w'‖)⁻¹) • w' := by
    have e : (1 + ‖w‖)⁻¹ * (‖w'‖ - ‖w‖) * (1 + ‖w'‖)⁻¹ = (1 + ‖w‖)⁻¹ - (1 + ‖w'‖)⁻¹ := by field_simp; ring
    rw [e]; unfold phi; module
  have h1 : (1 + ‖w‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : |‖w'‖ - ‖w‖| ≤ ‖w - w'‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le w w'
  have h3 : (1 + ‖w'‖)⁻¹ * ‖w'‖ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have h0 : (0 : ℝ) ≤ (1 + ‖w‖)⁻¹ := by positivity
  have h0' : (0 : ℝ) ≤ (1 + ‖w'‖)⁻¹ := by positivity
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h0']
  have h4 : (1 + ‖w‖)⁻¹ * ‖w - w'‖ ≤ 1 * ‖w - w'‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h5 : (1 + ‖w‖)⁻¹ * |‖w'‖ - ‖w‖| * (1 + ‖w'‖)⁻¹ * ‖w'‖ ≤ ‖w - w'‖ := by
    calc _ = ((1 + ‖w‖)⁻¹ * |‖w'‖ - ‖w‖|) * ((1 + ‖w'‖)⁻¹ * ‖w'‖) := by ring
      _ ≤ (1 * ‖w - w'‖) * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (by positivity) (by positivity)
      _ = _ := by ring
  linarith

/-- The difference of the gradients at two points is a centered Gaussian vector. -/
theorem gauss_diff {P : Measure Ω} {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M : ℝ} {Z : ℕ → Space d → Ω → ℝ} {g : ℕ → Space d → Ω → Space m}
    (hB : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (x x' : Space d) :
    HasGaussianLaw (fun ω => g i x ω - g i x' ω) P ∧ ∫ ω, (g i x ω - g i x' ω) ∂P = 0 := by
  have hlin : ∀ i x t, lin Z g (i, x, 0, t) = fun ω => ⟪t, g i x ω⟫ := fun i x t => by ext ω; simp [lin]
  let f : Fin m ⊕ Fin m → ℕ × Space d × ℝ × Space m := Sum.elim (fun a => (i, x, 0, EuclideanSpace.single a 1)) fun a => (i, x', 0, EuclideanSpace.single a 1)
  have hG := (hB.gauss.comp_right f).hasGaussianLaw Finset.univ
  let L : ({p : Fin m ⊕ Fin m // p ∈ Finset.univ} → ℝ) →ₗ[ℝ] Space m :=
    { toFun := fun u => WithLp.toLp 2 fun a => u ⟨.inl a, Finset.mem_univ _⟩ - u ⟨.inr a, Finset.mem_univ _⟩
      map_add' := fun u v => by ext a; simp; ring
      map_smul' := fun c u => by ext a; simp; ring }
  have hL := hG.map_fun (LinearMap.toContinuousLinearMap L)
  have e : (fun ω => LinearMap.toContinuousLinearMap L (Finset.univ.restrict fun p => (lin Z g ∘ f) p ω)) = fun ω => g i x ω - g i x' ω := by
    ext ω a
    simp [L, f, hlin, EuclideanSpace.inner_single_left]
  rw [e] at hL
  refine ⟨hL, ?_⟩
  refine ext_inner_left ℝ fun t => ?_
  have hint : ∀ y, Integrable (fun ω => ⟪t, g i y ω⟫) P := fun y => by
    have := (hB.gauss.hasGaussianLaw_eval (i, y, 0, t)).integrable
    rwa [hlin] at this
  rw [← integral_inner hL.integrable, inner_zero_right]
  simp only [inner_sub_right]
  rw [integral_sub (hint x) (hint x')]
  have h1 := hB.mean (i, x, 0, t)
  have h2 := hB.mean (i, x', 0, t)
  rw [hlin] at h1 h2
  rw [h1, h2, sub_zero]

end ThickPoints.Mb
