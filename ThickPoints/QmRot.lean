import Mathlib

/-!
# Step M15: estimates in a Hilbert space

A small rotation `O` with `O p ≈ p + w`, applied backwards to a vector `V ≈ p + a + t g`. Used in `QkStep.lean`.
-/

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace

namespace ThickPoints.Qm

/-! ### Rotations -/

section Rot
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inverse of a small rotation is as small. -/
theorem norm_symm_sub (O : E ≃ₗᵢ[ℝ] E) (h : E) : ‖O.symm h - h‖ = ‖O h - h‖ := by
  rw [← O.norm_map (O.symm h - h), map_sub, O.apply_symm_apply, norm_sub_rev]

/-- If `V ≈ p + w + y` and `O p ≈ p + w`, then `O⁻¹ V ≈ q + y`. -/
theorem norm_symm_apply_sub (O : E ≃ₗᵢ[ℝ] E) (V p q w y : E) :
    ‖O.symm V - q - y‖ ≤ ‖V - p - w - y‖ + ‖O p - p - w‖ + ‖O y - y‖ + ‖q - p‖ := by
  have h : O.symm V - q - y = O.symm (V - p - w - y) - O.symm (O p - p - w) + (O.symm y - y) - (q - p) := by
    simp only [map_sub, O.symm_apply_apply]; abel
  rw [h, ← norm_symm_sub O y, ← O.symm.norm_map (V - p - w - y), ← O.symm.norm_map (O p - p - w)]
  exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)

/-- The vector `w_u = a_u + t_u g_u` of a step where the displacement is removed as well satisfies the hypotheses of M14. -/
theorem displaced {X : Type*} [NormedAddCommGroup X] {a g k : X → E} {t : X → ℝ} {c₃ c₁ σ A η : ℝ} (hc₃ : 0 ≤ c₃) (hc₁ : 0 ≤ c₁) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (ha1 : ∀ u, ‖a u‖ ≤ c₃ * η) (ha2 : ∀ u v, ‖a u - a v‖ ≤ c₃ * η * ‖u - v‖) (hg1 : ∀ u, ‖g u‖ = σ) (hg2 : ∀ u v, ‖g u - g v‖ ≤ c₁ * ‖u - v‖)
    (ht : ∀ u, |t u| ≤ A * η) (ht2 : ∀ u v, |t u - t v| ≤ A * η * √‖u - v‖) (hak : ∀ u v, ⟪a u, k v⟫ = 0) (hgk : ∀ u v, ⟪g u, k v⟫ = 0)
    (haa : ∀ u v, 8 < ‖u - v‖ → ⟪a u, a v⟫ = 0 ∧ ⟪a u, g v⟫ = 0) (hgg : ∀ u v, 2 < ‖u - v‖ → ⟪g u, g v⟫ = 0) :
    (∀ u, ‖a u + t u • g u‖ ≤ (1 + c₃ + A * σ + A * c₁) * η) ∧
    (∀ u v, ‖u - v‖ ≤ 1 → ‖(a u + t u • g u) - (a v + t v • g v)‖ ≤ (1 + c₃ + A * σ + A * c₁) * η * √‖u - v‖) ∧
    (∀ u v, 8 < ‖u - v‖ → ⟪a u + t u • g u, a v + t v • g v⟫ = 0) ∧ ∀ u v, ⟪a u + t u • g u, k v⟫ = 0 := by
  refine ⟨fun u => ?_, fun u v h => ?_, fun u v h => ?_, fun u v => ?_⟩
  · have h1 : ‖t u • g u‖ ≤ A * η * σ := by
      rw [norm_smul, hg1, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (ht u) hσ
    have h2 := (norm_add_le (a u) (t u • g u)).trans (add_le_add (ha1 u) h1)
    have h3 : 0 ≤ A * c₁ * η := by positivity
    linarith
  · have h1 : (a u + t u • g u) - (a v + t v • g v) = (a u - a v) + (t u - t v) • g u + t v • (g u - g v) := by
      simp only [sub_smul, smul_sub]; abel
    have hs : ‖u - v‖ ≤ √‖u - v‖ := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (u - v)])
    have h2 : ‖a u - a v‖ ≤ c₃ * η * √‖u - v‖ := (ha2 u v).trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hc₃ hη))
    have h3 : ‖(t u - t v) • g u‖ ≤ A * η * √‖u - v‖ * σ := by
      rw [norm_smul, hg1, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (ht2 u v) hσ
    have h4 : ‖t v • (g u - g v)‖ ≤ A * η * (c₁ * √‖u - v‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (ht v) ((hg2 u v).trans (mul_le_mul_of_nonneg_left hs hc₁)) (norm_nonneg _) (mul_nonneg hA hη)
    have h5 : 0 ≤ η * √‖u - v‖ := mul_nonneg hη (Real.sqrt_nonneg _)
    rw [h1]
    refine norm_add₃_le.trans ((add_le_add (add_le_add h2 h3) h4).trans ?_)
    linarith
  · have h2 := (haa v u (by rwa [norm_sub_rev])).2
    rw [real_inner_comm] at h2
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, (haa u v h).1, (haa u v h).2, h2, hgg u v (by linarith)]
    ring
  · simp only [inner_add_left, real_inner_smul_left, hak, hgk]; ring

/-- The errors of second order of one step fit into `ε η`. -/
theorem errors_le {c₃ c₁ C₄ σ A ε η : ℝ} (hη : 0 ≤ η) (h : η * (1 + c₃ + C₄ * (A * σ) + c₁ * A) ≤ ε / 2) :
    c₃ * η ^ 2 + ε / 2 * η + C₄ * η * (A * η * σ) + c₁ * A * η ^ 2 ≤ ε * η := by
  have h1 := mul_le_mul_of_nonneg_right h hη
  have h2 := sq_nonneg η
  linarith

/-- Reveal, one point: the displacement `t g` stays, the odd part `a` is removed. -/
theorem reveal_one (O : E ≃ₗᵢ[ℝ] E) {V p q a g : E} {t c₃ c₁ C₄ σ A ε η : ℝ} (hC₄ : 0 ≤ C₄) (hσ : 0 ≤ σ) (hη : 0 ≤ η) (hO : ∀ h, ‖O h - h‖ ≤ C₄ * η * ‖h‖)
    (hOp : ‖O p - p - a‖ ≤ ε / 2 * η) (hg : ‖g‖ = σ) (ht : |t| ≤ A * η) (hV : ‖V - p - a - t • g‖ ≤ c₃ * η ^ 2) (hq : ‖q - p‖ ≤ c₁ * A * η ^ 2)
    (h : η * (1 + c₃ + C₄ * (A * σ) + c₁ * A) ≤ ε / 2) : ‖O.symm V - q - t • g‖ ≤ ε * η := by
  have h1 : ‖O (t • g) - t • g‖ ≤ C₄ * η * (A * η * σ) := (hO _).trans (by
    rw [norm_smul, hg, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hσ) (mul_nonneg hC₄ hη))
  exact (norm_symm_apply_sub O V p q a (t • g)).trans ((add_le_add (add_le_add (add_le_add hV hOp) h1) hq).trans (errors_le hη h))

/-- Reveal, increments. -/
theorem reveal_two (O : E ≃ₗᵢ[ℝ] E) {V V' g : E} {t r c₃ C₄ σ η : ℝ} (hC₄ : 0 ≤ C₄) (hσ : 0 ≤ σ) (hr : 0 ≤ r) (hO : ∀ h, ‖O h - h‖ ≤ C₄ * η * ‖h‖)
    (hg : ‖g‖ = σ) (hV : ‖V - V' - t • g‖ ≤ c₃ * (η * |t| + r)) : ‖O.symm V - O.symm V' - t • g‖ ≤ (c₃ + C₄ * σ) * (η * |t| + r) := by
  have h1 := norm_symm_apply_sub O (V - V') 0 0 0 (t • g)
  simp only [map_zero, sub_zero, norm_zero, add_zero, map_sub O.symm] at h1
  have h2 := hO (t • g)
  rw [norm_smul, hg, Real.norm_eq_abs] at h2
  have h3 : 0 ≤ C₄ * σ * r := by positivity
  linarith

/-- Other steps: the displacement is removed as well. -/
theorem other_one (O : E ≃ₗᵢ[ℝ] E) {V p q a g : E} {t c₃ c₁ C₄ σ A ε η : ℝ} (hC₄ : 0 ≤ C₄) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hOp : ‖O p - p - (a + t • g)‖ ≤ ε / 2 * η) (hV : ‖V - p - a - t • g‖ ≤ c₃ * η ^ 2) (hq : ‖q - p‖ ≤ c₁ * A * η ^ 2)
    (h : η * (1 + c₃ + C₄ * (A * σ) + c₁ * A) ≤ ε / 2) : ‖O.symm V - q‖ ≤ ε * η := by
  have h1 := norm_symm_apply_sub O V p q (a + t • g) 0
  simp only [map_zero, sub_zero, norm_zero, add_zero] at h1
  rw [sub_sub _ a] at hV
  have h2 : 0 ≤ C₄ * η * (A * η * σ) := by positivity
  linarith [errors_le hη h]

end Rot

end ThickPoints.Qm
