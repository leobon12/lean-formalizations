import ThickPoints.GeBump
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Step G6: the direction `V` and the function `D` of one step -/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric

namespace ThickPoints.Ge

open ThickPoints.Gd (RelGrad)
open ThickPoints.Gf (GoodZero)

theorem norm_gradient {d : ℕ} (f : Space d → ℝ) (x : Space d) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem fderiv_gradient {d : ℕ} (f : Space d → ℝ) (x : Space d) : fderiv ℝ f x (gradient f x) = ‖fderiv ℝ f x‖ ^ 2 := by
  rw [← norm_gradient, ← real_inner_self_eq_norm_sq]
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm

section

variable {d : ℕ} {J : Type} [Fintype J] {χ : J → Space d → ℝ} {c : J → Space d} {f : Space d → ℝ} {l R C₀ : ℝ} {N₁ : ℕ}

theorem IsCutoffs.one (hl : 0 < l) (h : IsCutoffs χ c l C₀ N₁) (j : J) : One (χ j) (c j) l⁻¹ |C₀| where
  diff := h.diff j
  mem := h.mem j
  supp x hx := by rw [inv_inv]; exact h.supp j x hx
  deriv_le x := (h.deriv_le j x).trans (by rw [div_eq_mul_inv]; gcongr; exact le_abs_self _)
  deriv_lip x y := (h.deriv_lip j x y).trans (by
    rw [inv_pow, mul_assoc, inv_mul_eq_div, ← mul_div_assoc]; gcongr; exact le_abs_self _)

theorem IsCutoffs.ncard_le (hl : 0 < l) (h : IsCutoffs χ c l C₀ N₁) (x : Space d) : {j | ‖x - c j‖ ≤ l⁻¹⁻¹}.ncard ≤ N₁ := by
  refine (Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)).trans (h.overlap x)
  have : ‖x - c j‖ ≤ l := by simpa using hj
  change ‖x - c j‖ ≤ 2 * l; linarith

theorem driftFun_eq : driftFun χ c l f = fun x => ∑ j, χ j x * Real.sin (phase f (c j) l⁻¹ x) := by
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_gradient, phase, div_eq_mul_inv, mul_inv, mul_comm (f x)]

theorem norm_unit_le (v : Space d) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one

/-- The part (i): the direction field. -/
theorem dirField_bounds (hl : 0 < l) (h : IsCutoffs χ c l C₀ N₁) :
    Differentiable ℝ (dirField χ c f) ∧ (∀ x, ‖dirField χ c f x‖ ≤ N₁ * 1) ∧
      (∀ x, ‖fderiv ℝ (dirField χ c f) x‖ ≤ N₁ * (|C₀| * l⁻¹)) ∧
      ∀ x y, ‖fderiv ℝ (dirField χ c f) y - fderiv ℝ (dirField χ c f) x‖ ≤ 2 * N₁ * (|C₀| * l⁻¹ ^ 2 * ‖y - x‖) := by
  have hi : 0 < l⁻¹ := inv_pos.2 hl
  let u : J → Space d := fun j => ‖gradient f (c j)‖⁻¹ • gradient f (c j)
  have hu : ∀ j, ‖u j‖ ≤ 1 := fun j => norm_unit_le _
  have hd : ∀ x, HasFDerivAt (dirField χ c f) (∑ j, (fderiv ℝ (χ j) x).smulRight (u j)) x := fun x =>
    HasFDerivAt.fun_sum fun j _ => (h.diff j x).hasFDerivAt.smul_const (u j)
  have hz : ∀ x j, ¬ ‖x - c j‖ ≤ l⁻¹⁻¹ → χ j x = 0 ∧ fderiv ℝ (χ j) x = 0 := fun x j hj => cutoff_zero (h.one hl j).supp hj
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · refine norm_sum_le_ncard (h.ncard_le hl x) zero_le_one _ (fun j hj => ?_) fun j => ?_
    · rw [(hz x j hj).1, zero_smul]
    · rw [norm_smul]
      exact (mul_le_mul ((h.one hl j).abs_le x) (hu j) (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  · rw [(hd x).fderiv]
    refine norm_sum_le_ncard (h.ncard_le hl x) (by positivity) _ (fun j hj => ?_) fun j => ?_
    · rw [(hz x j hj).2]; ext; simp
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hu j)).trans ((h.one hl j).deriv_le x)
  · rw [(hd x).fderiv, (hd y).fderiv, ← Finset.sum_sub_distrib]
    refine norm_sum_le_ncard₂ (h.ncard_le hl x) (h.ncard_le hl y) (by positivity) _ (fun j hj hj' => ?_) fun j => ?_
    · rw [(hz x j hj).2, (hz y j hj').2, sub_self]
    · have e : (fderiv ℝ (χ j) y).smulRight (u j) - (fderiv ℝ (χ j) x).smulRight (u j) =
          (fderiv ℝ (χ j) y - fderiv ℝ (χ j) x).smulRight (u j) := by ext; simp [sub_smul]
      rw [e, ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hu j)).trans ((h.one hl j).deriv_lip x y)

variable (hl : 0 < l) (hR : 8 ≤ R) (h : IsCutoffs χ c l C₀ N₁) (hf : RelGrad f (R * l))
include hl hR h hf

/-- The part (ii) with the derivative of `D`. -/
theorem driftFun_bounds :
    Differentiable ℝ (driftFun χ c l f) ∧ (∀ x, ‖driftFun χ c l f x‖ ≤ N₁ * 1) ∧
      (∀ x, ‖fderiv ℝ (driftFun χ c l f) x‖ ≤ N₁ * ((|C₀| + 2) * l⁻¹)) ∧
      ∀ x y, ‖fderiv ℝ (driftFun χ c l f) y - fderiv ℝ (driftFun χ c l f) x‖ ≤ 2 * N₁ * ((5 * |C₀| + 5) * l⁻¹ ^ 2 * ‖y - x‖) := by
  have hi : 0 < l⁻¹ := inv_pos.2 hl
  have hf' : RelGrad f (R * l⁻¹⁻¹) := by rwa [inv_inv]
  have hw := fun j x => hasFDerivAt_wave hf' (h.one hl j) x
  have hd : ∀ x, HasFDerivAt (driftFun χ c l f) (∑ j, fderiv ℝ (fun x => χ j x * Real.sin (phase f (c j) l⁻¹ x)) x) x := fun x => by
    rw [driftFun_eq]
    exact HasFDerivAt.fun_sum fun j _ => (hw j x).differentiableAt.hasFDerivAt
  have hz : ∀ x j, ¬ ‖x - c j‖ ≤ l⁻¹⁻¹ → χ j x = 0 ∧ fderiv ℝ (χ j) x = 0 := fun x j hj => cutoff_zero (h.one hl j).supp hj
  have hz' : ∀ x j, ¬ ‖x - c j‖ ≤ l⁻¹⁻¹ → fderiv ℝ (fun x => χ j x * Real.sin (phase f (c j) l⁻¹ x)) x = 0 := fun x j hj => by
    rw [(hw j x).fderiv, (hz x j hj).1, (hz x j hj).2, zero_smul, smul_zero, add_zero]
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [driftFun_eq]
    refine norm_sum_le_ncard (h.ncard_le hl x) zero_le_one _ (fun j hj => ?_) fun j => ?_
    · rw [(hz x j hj).1, zero_mul]
    · rw [norm_mul]
      exact (mul_le_mul ((h.one hl j).abs_le x) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  · rw [(hd x).fderiv]
    exact norm_sum_le_ncard (h.ncard_le hl x) (by positivity) _ (hz' x) fun j =>
      wave_deriv_le hi hR hf' (abs_nonneg _) (h.one hl j) x
  · rw [(hd x).fderiv, (hd y).fderiv, ← Finset.sum_sub_distrib]
    refine norm_sum_le_ncard₂ (h.ncard_le hl x) (h.ncard_le hl y) (by positivity) _ (fun j hj hj' => ?_) fun j =>
      wave_deriv_lip hi hR hf' (abs_nonneg _) (h.one hl j) x y
    rw [hz' x j hj, hz' y j hj', sub_self]

/-- **The gain**: at a zero of `f` which is covered, `D` increases in the direction `V` with speed at least `1/(2ℓ)`. -/
theorem gain {x : Space d} (hx : f x = 0) (hc : ∃ j, χ j x = 1) :
    1 / 2 * l⁻¹ ≤ fderiv ℝ (driftFun χ c l f) x (dirField χ c f x) := by
  have hi : 0 < l⁻¹ := inv_pos.2 hl
  have hf' : RelGrad f (R * l⁻¹⁻¹) := by rwa [inv_inv]
  have hg : ∀ y, 0 < ‖fderiv ℝ f y‖ := fun y => norm_pos_iff.2 (hf.ne_zero y)
  set G := ‖fderiv ℝ f x‖ with hG
  have hG0 : 0 < G := hg x
  set v := dirField χ c f x with hv
  set s := ∑ j, χ j x with hs
  have hs1 : 1 ≤ s := by
    obtain ⟨j, hj⟩ := hc
    rw [← hj]; exact Finset.single_le_sum (f := fun j => χ j x) (fun i _ => (h.mem i x).1) (Finset.mem_univ j)
  have hD : fderiv ℝ (driftFun χ c l f) x v = ∑ j, χ j x * (l⁻¹ * ‖fderiv ℝ f (c j)‖⁻¹ * fderiv ℝ f x v) := by
    have hd : HasFDerivAt (driftFun χ c l f) (∑ j, (χ j x • Real.cos (phase f (c j) l⁻¹ x) •
        ((l⁻¹ * ‖fderiv ℝ f (c j)‖⁻¹) • fderiv ℝ f x) + Real.sin (phase f (c j) l⁻¹ x) • fderiv ℝ (χ j) x)) x := by
      rw [driftFun_eq]
      exact HasFDerivAt.fun_sum fun j _ => hasFDerivAt_wave hf' (h.one hl j) x
    rw [hd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [phase, hx]
  have near : ∀ j, χ j x ≠ 0 → ‖fderiv ℝ f x - fderiv ℝ f (c j)‖ ≤ ‖fderiv ℝ f (c j)‖ / 8 := fun j hj =>
    RelGrad.near hl hR hf (h.supp j x hj)
  have h1 : 7 / 9 * G * s ≤ fderiv ℝ f x v := by
    rw [hv, dirField, map_sum, hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    by_cases hj : χ j x = 0
    · simp [hj]
    refine mul_le_mul_of_nonneg_left ?_ (h.mem j x).1
    have n1 := near j hj
    have n2 : G ≤ ‖fderiv ℝ f x - fderiv ℝ f (c j)‖ + ‖fderiv ℝ f (c j)‖ := by
      simpa using norm_add_le (fderiv ℝ f x - fderiv ℝ f (c j)) (fderiv ℝ f (c j))
    set u : Space d := ‖gradient f (c j)‖⁻¹ • gradient f (c j) with hu
    have n3 : fderiv ℝ f (c j) u = ‖fderiv ℝ f (c j)‖ := by
      rw [hu, map_smul, fderiv_gradient, norm_gradient, smul_eq_mul]
      have := (hg (c j)).ne'
      field_simp
    have n4 : ‖(fderiv ℝ f x - fderiv ℝ f (c j)) u‖ ≤ ‖fderiv ℝ f x - fderiv ℝ f (c j)‖ :=
      ((fderiv ℝ f x - fderiv ℝ f (c j)).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le _))
    have n5 := (abs_le.1 n4).1
    rw [sub_apply, n3] at n5
    linarith
  have h2 : 7 / 8 * l⁻¹ * (7 / 9 * s) * s ≤ fderiv ℝ (driftFun χ c l f) x v := by
    rw [hD, hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm]
    by_cases hj : χ j x = 0
    · simp [hj]
    refine mul_le_mul_of_nonneg_left ?_ (h.mem j x).1
    have n1 := near j hj
    have n2 : ‖fderiv ℝ f (c j)‖ ≤ ‖fderiv ℝ f x - fderiv ℝ f (c j)‖ + G := by
      have := norm_sub_le (fderiv ℝ f x) (fderiv ℝ f x - fderiv ℝ f (c j))
      rw [sub_sub_cancel] at this; linarith
    have n3 : 7 / 8 * G⁻¹ ≤ ‖fderiv ℝ f (c j)‖⁻¹ := by
      rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (hg _), inv_div, le_div_iff₀ (by norm_num)]
      linarith
    calc 7 / 8 * l⁻¹ * (7 / 9 * s) = l⁻¹ * (7 / 8 * G⁻¹) * (7 / 9 * G * s) := by field_simp
      _ ≤ _ := by gcongr
  refine le_trans ?_ h2
  have : 1 ≤ s * s := by nlinarith
  nlinarith

end

/-- **G6 with an explicit constant** `C = 1 + N₁ (10 |C₀| + 10)`, the same in every dimension; and `D` differentiable. -/
theorem step_bounds {d : ℕ} {J : Type} [Fintype J] {χ : J → Space d → ℝ} {c : J → Space d} {f : Space d → ℝ} {l R C₀ : ℝ} {N₁ : ℕ}
    {C : ℝ} (hC : 1 + N₁ * (10 * |C₀| + 10) ≤ C) (hl : 0 < l) (hR : 8 ≤ R) (h : IsCutoffs χ c l C₀ N₁) (hf : RelGrad f (R * l)) :
    (Differentiable ℝ (dirField χ c f) ∧ (∀ x, ‖dirField χ c f x‖ ≤ C) ∧ (∀ x, ‖fderiv ℝ (dirField χ c f) x‖ ≤ C / l) ∧
      ∀ x y, ‖fderiv ℝ (dirField χ c f) y - fderiv ℝ (dirField χ c f) x‖ ≤ C * ‖y - x‖ / l ^ 2) ∧
    (Differentiable ℝ (driftFun χ c l f) ∧ (∀ x, |driftFun χ c l f x| ≤ C) ∧
      (∀ x y, |driftFun χ c l f y - driftFun χ c l f x| ≤ C * ‖y - x‖ / l) ∧
      ∀ j x y, |χ j y * driftFun χ c l f y - χ j x * driftFun χ c l f x| ≤ C * ‖y - x‖ / l) ∧
    ∀ x, f x = 0 → (∃ j, χ j x = 1) → GoodZero (driftFun χ c l f) x (dirField χ c f x) l C (1 / 2) := by
  have hi : 0 < l⁻¹ := inv_pos.2 hl
  have hM := abs_nonneg C₀
  have hN : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hNM : 0 ≤ N₁ * |C₀| := mul_nonneg hN hM
  have hC' : 1 + 10 * (N₁ * |C₀|) + 10 * N₁ ≤ C := by linarith
  obtain ⟨v0, v1, v2, v3⟩ := dirField_bounds (f := f) hl h
  obtain ⟨w0, w1, w2, w3⟩ := driftFun_bounds hl hR h hf
  have wl : ∀ x y, |driftFun χ c l f y - driftFun χ c l f x| ≤ N₁ * ((|C₀| + 2) * l⁻¹) * ‖y - x‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => w0 z) (fun z _ => w2 z) (mem_univ x) (mem_univ y)
  have k1 : ∀ {A t : ℝ}, 0 ≤ t → A ≤ C → A * l⁻¹ * t ≤ C * t / l := fun {A t} ht hA => by
    rw [div_eq_mul_inv, mul_right_comm C]; gcongr
  have k2 : ∀ {A t : ℝ}, 0 ≤ t → A ≤ C → A * l⁻¹ ^ 2 * t ≤ C * t / l ^ 2 := fun {A t} ht hA => by
    rw [div_eq_mul_inv, mul_right_comm C, inv_pow]; gcongr
  refine ⟨⟨v0, fun x => (v1 x).trans (by linarith), fun x => (v2 x).trans ?_, fun x y => (v3 x y).trans ?_⟩,
    ⟨w0, fun x => (w1 x).trans (by linarith), fun x y => (wl x y).trans ?_, fun j x y => ?_⟩, fun x hx hc => ⟨?_, fderiv ℝ (driftFun χ c l f) x, (w2 x).trans ?_, fun y => ?_, ?_⟩⟩
  · rw [← mul_assoc, div_eq_mul_inv]; gcongr; linarith
  · exact le_trans (le_of_eq (by ring)) (k2 (A := 2 * (N₁ * |C₀|)) (norm_nonneg _) (by linarith))
  · exact le_trans (le_of_eq (by ring)) (k1 (A := N₁ * |C₀| + 2 * N₁) (norm_nonneg _) (by linarith))
  · have e : χ j y * driftFun χ c l f y - χ j x * driftFun χ c l f x =
        χ j y * (driftFun χ c l f y - driftFun χ c l f x) + (χ j y - χ j x) * driftFun χ c l f x := by ring
    have e1 : |χ j y * (driftFun χ c l f y - driftFun χ c l f x)| ≤ 1 * (N₁ * ((|C₀| + 2) * l⁻¹) * ‖y - x‖) := by
      rw [abs_mul]; exact mul_le_mul ((h.one hl j).abs_le y) (wl x y) (abs_nonneg _) zero_le_one
    have e2 : |(χ j y - χ j x) * driftFun χ c l f x| ≤ (|C₀| * l⁻¹ * ‖y - x‖) * (N₁ * 1) := by
      rw [abs_mul]; exact mul_le_mul ((h.one hl j).lip x y) (w1 x) (abs_nonneg _) (by positivity)
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add e1 e2)).trans ?_
    exact le_trans (le_of_eq (by ring)) (k1 (A := 2 * (N₁ * |C₀|) + 2 * N₁) (norm_nonneg _) (by linarith))
  · rw [driftFun_eq]; simp [phase, hx]
  · rw [← mul_assoc, div_eq_mul_inv]; gcongr; linarith
  · have h0 : driftFun χ c l f x = 0 := by rw [driftFun_eq]; simp [phase, hx]
    have := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (φ := fderiv ℝ (driftFun χ c l f) x)
      (C := 2 * N₁ * ((5 * |C₀| + 5) * l⁻¹ ^ 2 * ‖y - x‖)) (fun z _ => w0 z)
      (fun z hz => (w3 x z).trans (by gcongr; exact mem_closedBall_iff_norm.1 hz))
      (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
    rw [h0, sub_zero] at this
    refine le_trans this ?_
    exact le_trans (le_of_eq (by ring)) (k2 (A := 10 * (N₁ * |C₀|) + 10 * N₁) (t := ‖y - x‖ ^ 2) (by positivity) (by linarith))
  · rw [div_eq_mul_inv]; exact gain hl hR h hf hx hc

/-- **Step G6.** -/
theorem main_G6 : StG6 := fun d C₀ N₁ => by
  refine ⟨1 + N₁ * (10 * |C₀| + 10), le_add_of_nonneg_right (by positivity), ?_⟩
  intro J _ χ c f l R hl hR h hf
  obtain ⟨a, b, e⟩ := step_bounds le_rfl hl hR h hf
  exact ⟨a, b.2, e⟩

end ThickPoints.Ge
