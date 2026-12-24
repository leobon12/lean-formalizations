import ThickPoints.GeMain
import ThickPoints.GdMain

/-!
# Step G9 (the moving surface), part 1: one step of the motion

`rev χ η = Σ_j η_j χ_j` is the sum `B` of the revealed cutoffs, `shift = e ℓ B V` the displacement `P` of one step (`e = ε₁/A`).
`shift_bounds`: for `32 C² ε₁ ≤ 1` the map `P` satisfies the hypotheses of G5.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric

namespace ThickPoints.Ol

open ThickPoints.Gd (RelGrad)
open ThickPoints.Ge

variable {d : ℕ} {J : Type} [Fintype J]

/-- The sum of the cutoffs with the revealed coefficients. -/
def rev (χ : J → Space d → ℝ) (η : J → ℝ) (x : Space d) : ℝ := ∑ j, η j * χ j x

/-- The displacement of one step. -/
def shift (χ : J → Space d → ℝ) (c : J → Space d) (l e : ℝ) (η : J → ℝ) (f : Space d → ℝ) (x : Space d) : Space d :=
  (e * l * rev χ η x) • dirField χ c f x

variable {χ : J → Space d → ℝ} {c : J → Space d} {f : Space d → ℝ} {l R C₀ C A e : ℝ} {N₁ : ℕ} {η : J → ℝ}

theorem rev_bounds (hC : 1 + N₁ * (10 * |C₀| + 10) ≤ C) (hl : 0 < l) (hA : 0 ≤ A) (h : IsCutoffs χ c l C₀ N₁) (hη : ∀ j, |η j| ≤ A) :
    Differentiable ℝ (rev χ η) ∧ (∀ x, |rev χ η x| ≤ C * A) ∧ (∀ x, ‖fderiv ℝ (rev χ η) x‖ ≤ C * A / l) ∧
      (∀ x y, ‖fderiv ℝ (rev χ η) y - fderiv ℝ (rev χ η) x‖ ≤ C * A * ‖y - x‖ / l ^ 2) ∧
      ∀ x y, |rev χ η x - rev χ η y| ≤ C * A / l * ‖x - y‖ := by
  have hM := abs_nonneg C₀
  have hN : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hNM : 0 ≤ N₁ * |C₀| := mul_nonneg hN hM
  have hC' : 1 + 10 * (N₁ * |C₀|) + 10 * N₁ ≤ C := by linarith
  have hi : 0 < l⁻¹ := inv_pos.2 hl
  have hd : ∀ x, HasFDerivAt (rev χ η) (∑ j, η j • fderiv ℝ (χ j) x) x := fun x =>
    HasFDerivAt.fun_sum fun j _ => (h.diff j x).hasFDerivAt.const_mul (η j)
  have hz : ∀ x j, ¬ ‖x - c j‖ ≤ l⁻¹⁻¹ → χ j x = 0 ∧ fderiv ℝ (χ j) x = 0 := fun x j hj => cutoff_zero (h.one hl j).supp hj
  have b1 : ∀ x, ‖fderiv ℝ (rev χ η) x‖ ≤ C * A / l := fun x => by
    rw [(hd x).fderiv]
    refine (norm_sum_le_ncard (h.ncard_le hl x) (B := A * (|C₀| * l⁻¹)) (by positivity) _ (fun j hj => ?_) fun j => ?_).trans ?_
    · rw [(hz x j hj).2, smul_zero]
    · rw [norm_smul]
      exact mul_le_mul (hη j) ((h.one hl j).deriv_le x) (norm_nonneg _) hA
    · calc N₁ * (A * (|C₀| * l⁻¹)) = N₁ * |C₀| * (A * l⁻¹) := by ring
        _ ≤ C * (A * l⁻¹) := by gcongr; linarith
        _ = _ := by rw [div_eq_mul_inv, mul_assoc]
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_, b1, fun x y => ?_, fun x y => ?_⟩
  · refine (norm_sum_le_ncard (h.ncard_le hl x) hA (fun j => η j * χ j x) (fun j hj => ?_) fun j => ?_).trans ?_
    · rw [(hz x j hj).1, mul_zero]
    · rw [norm_mul]
      exact (mul_le_mul (hη j) ((h.one hl j).abs_le x) (abs_nonneg _) hA).trans (mul_one A).le
    · gcongr; linarith
  · rw [(hd x).fderiv, (hd y).fderiv, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_ncard₂ (h.ncard_le hl x) (h.ncard_le hl y) (B := A * (|C₀| * l⁻¹ ^ 2 * ‖y - x‖)) (by positivity) _
      (fun j hj hj' => ?_) fun j => ?_).trans ?_
    · rw [(hz x j hj).2, (hz y j hj').2, sub_self]
    · rw [← smul_sub, norm_smul]
      exact mul_le_mul (hη j) ((h.one hl j).deriv_lip x y) (norm_nonneg _) hA
    · calc 2 * N₁ * (A * (|C₀| * l⁻¹ ^ 2 * ‖y - x‖)) = 2 * (N₁ * |C₀|) * (A * l⁻¹ ^ 2 * ‖y - x‖) := by ring
        _ ≤ C * (A * l⁻¹ ^ 2 * ‖y - x‖) := by gcongr; linarith
        _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => (hd z).differentiableAt) (fun z _ => b1 z)
      (mem_univ y) (mem_univ x)

/-- **The displacement is small** and satisfies the hypotheses of G5; `e = ε₁/A` with `32 C² ε₁ ≤ 1`. -/
theorem shift_bounds (hC : 1 + N₁ * (10 * |C₀| + 10) ≤ C) (hl : 0 < l) (hA : 0 ≤ A) (he : 0 ≤ e) (heA : 32 * C ^ 2 * (e * A) ≤ 1)
    (hR : 8 ≤ R) (h : IsCutoffs χ c l C₀ N₁) (hf : RelGrad f (R * l)) (hη : ∀ j, |η j| ≤ A) :
    Differentiable ℝ (shift χ c l e η f) ∧ (∀ x, ‖shift χ c l e η f x‖ ≤ l / 32) ∧ (∀ x, ‖fderiv ℝ (shift χ c l e η f) x‖ ≤ 1 / 8) ∧
      ∀ x y, ‖fderiv ℝ (shift χ c l e η f) y - fderiv ℝ (shift χ c l e η f) x‖ ≤ ‖y - x‖ / (8 * l) := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := rev_bounds hC hl hA h hη
  obtain ⟨⟨v0, v1, v2, v3⟩, -⟩ := step_bounds hC hl hR h hf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (v1 0)
  have v4 : ∀ x y, ‖dirField χ c f y - dirField χ c f x‖ ≤ C / l * ‖y - x‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => v0 z) (fun z _ => v2 z) (mem_univ x) (mem_univ y)
  have b5 : ∀ x y, |rev χ η y - rev χ η x| ≤ C * A / l * ‖y - x‖ := fun x y => b4 y x
  set B := rev χ η with hB
  set V := dirField χ c f with hV
  have hd : ∀ x, HasFDerivAt (shift χ c l e η f)
      ((e * l * B x) • fderiv ℝ V x + ((e * l) • fderiv ℝ B x).smulRight (V x)) x := fun x =>
    ((b0 x).hasFDerivAt.const_mul (e * l)).smul (v0 x).hasFDerivAt
  have hel : 0 ≤ e * l := by positivity
  have hs : ∀ x, |e * l * B x| ≤ e * l * (C * A) := fun x => by rw [abs_mul, abs_of_nonneg hel]; gcongr; exact b1 x
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · calc ‖shift χ c l e η f x‖ = |e * l * B x| * ‖V x‖ := by rw [shift, norm_smul, Real.norm_eq_abs]
      _ ≤ e * l * (C * A) * C := mul_le_mul (hs x) (v1 x) (norm_nonneg _) (by positivity)
      _ = (32 * C ^ 2 * (e * A)) * (l / 32) := by ring
      _ ≤ 1 * (l / 32) := by gcongr
      _ = l / 32 := one_mul _
  · rw [(hd x).fderiv]
    have e1 : ‖(e * l * B x) • fderiv ℝ V x‖ ≤ e * l * (C * A) * (C / l) := by
      rw [norm_smul]; exact mul_le_mul (hs x) (v2 x) (norm_nonneg _) (by positivity)
    have e2 : ‖((e * l) • fderiv ℝ B x).smulRight (V x)‖ ≤ e * l * (C * A / l) * C := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hel]
      gcongr
      · exact b2 x
      · exact v1 x
    refine (norm_add_le_of_le e1 e2).trans ?_
    have : e * l * (C * A) * (C / l) + e * l * (C * A / l) * C = 2 * C ^ 2 * (e * A) := by field_simp; ring
    rw [this]; linarith [mul_nonneg (sq_nonneg C) (mul_nonneg he hA)]
  · rw [(hd x).fderiv, (hd y).fderiv]
    set t := ‖y - x‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have e0 : ((e * l * B y) • fderiv ℝ V y + ((e * l) • fderiv ℝ B y).smulRight (V y)) -
        ((e * l * B x) • fderiv ℝ V x + ((e * l) • fderiv ℝ B x).smulRight (V x)) =
        (e * l * B y) • (fderiv ℝ V y - fderiv ℝ V x) + (e * l * (B y - B x)) • fderiv ℝ V x +
        ((e * l) • fderiv ℝ B y).smulRight (V y - V x) + ((e * l) • (fderiv ℝ B y - fderiv ℝ B x)).smulRight (V x) := by
      ext v i; simp; ring
    have e1 : ‖(e * l * B y) • (fderiv ℝ V y - fderiv ℝ V x)‖ ≤ e * l * (C * A) * (C * t / l ^ 2) := by
      rw [norm_smul]; exact mul_le_mul (hs y) (v3 x y) (norm_nonneg _) (by positivity)
    have e2 : ‖(e * l * (B y - B x)) • fderiv ℝ V x‖ ≤ e * l * (C * A / l * t) * (C / l) := by
      rw [norm_smul, norm_mul, Real.norm_of_nonneg hel]
      gcongr
      · exact b5 x y
      · exact v2 x
    have e3 : ‖((e * l) • fderiv ℝ B y).smulRight (V y - V x)‖ ≤ e * l * (C * A / l) * (C / l * t) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hel]
      gcongr
      · exact b2 y
      · exact v4 x y
    have e4 : ‖((e * l) • (fderiv ℝ B y - fderiv ℝ B x)).smulRight (V x)‖ ≤ e * l * (C * A * t / l ^ 2) * C := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hel]
      gcongr
      · exact b3 x y
      · exact v1 x
    rw [e0]
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le e1 e2) e3) e4).trans ?_
    calc _ = (32 * C ^ 2 * (e * A)) * (t / (8 * l)) := by field_simp; ring
      _ ≤ 1 * (t / (8 * l)) := by gcongr
      _ = _ := one_mul _

end ThickPoints.Ol
