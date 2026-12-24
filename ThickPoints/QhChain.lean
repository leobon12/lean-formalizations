import ThickPoints.QhBounds

/-! # M7, part 2: the chain rule up to the third order, scaling -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Set

namespace ThickPoints.Qh

universe u
variable {E F D : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {Ψ : E → F} {Φ : D → E}

theorem fderiv_comp_eq (hΨ : Differentiable ℝ Ψ) (hΦ : Differentiable ℝ Φ) :
    fderiv ℝ (fun x => Ψ (Φ x)) = fun x => ContinuousLinearMap.compL ℝ D E F (fderiv ℝ Ψ (Φ x)) (fderiv ℝ Φ x) := by
  funext x
  exact fderiv_comp x (hΨ _) (hΦ x)

theorem norm_fderiv_comp_le' {f : E → F} {g : D → E} {x : D} (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f (g y)) x‖ ≤ ‖fderiv ℝ f (g x)‖ * ‖fderiv ℝ g x‖ := by
  have h : fderiv ℝ (fun y => f (g y)) x = (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := fderiv_comp x hf hg
  rw [h]; exact ContinuousLinearMap.opNorm_comp_le _ _

theorem norm_iteratedFDeriv_two (f : E → F) (x : E) : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

theorem norm_d2_comp_le (hΨ : ContDiff ℝ 2 Ψ) (hΦ : ContDiff ℝ sm Φ) (x : D) :
    ‖iteratedFDeriv ℝ 2 (fun x => Ψ (Φ x)) x‖ ≤ ‖iteratedFDeriv ℝ 2 Ψ (Φ x)‖ * ‖fderiv ℝ Φ x‖ ^ 2 + ‖fderiv ℝ Ψ (Φ x)‖ * ‖iteratedFDeriv ℝ 2 Φ x‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ sm (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) (Φ x) := (h1.differentiable (by norm_num)) _
  have hd' : DifferentiableAt ℝ Φ x := (hΦ.differentiable (by simp)) x
  have hc : DifferentiableAt ℝ (fun x => fderiv ℝ Ψ (Φ x)) x := hd.comp x hd'
  rw [norm_iteratedFDeriv_two, norm_iteratedFDeriv_two, norm_iteratedFDeriv_two, fderiv_comp_eq (hΨ.differentiable (by norm_num)) (hΦ.differentiable (by simp))]
  refine (norm_fderiv_bil_le _ (ContinuousLinearMap.norm_compL_le ℝ D E F) hc ((h2.differentiable (by simp)) x)).trans ?_
  have := mul_le_mul_of_nonneg_right (norm_fderiv_comp_le' hd hd') (norm_nonneg (fderiv ℝ Φ x))
  refine add_le_add (this.trans (le_of_eq (by ring))) le_rfl

theorem norm_d3_comp_le (hΨ : ContDiff ℝ 3 Ψ) (hΦ : ContDiff ℝ sm Φ) (x : D) :
    ‖iteratedFDeriv ℝ 3 (fun x => Ψ (Φ x)) x‖ ≤ ‖iteratedFDeriv ℝ 3 Ψ (Φ x)‖ * ‖fderiv ℝ Φ x‖ ^ 3 +
      3 * ‖iteratedFDeriv ℝ 2 Ψ (Φ x)‖ * ‖fderiv ℝ Φ x‖ * ‖iteratedFDeriv ℝ 2 Φ x‖ + ‖fderiv ℝ Ψ (Φ x)‖ * ‖iteratedFDeriv ℝ 3 Φ x‖ := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ Ψ) := hΨ.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ sm (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  have hd : Differentiable ℝ (fderiv ℝ Ψ) := h1.differentiable (by norm_num)
  have hd' : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hA : ContDiff ℝ 2 fun x => fderiv ℝ Ψ (Φ x) := h1.comp (hΦ.of_le (le_sm 2))
  have a2 := norm_d2_comp_le (D := D) (Φ := Φ) h1 hΦ x
  have a1 : ‖fderiv ℝ (fun x => fderiv ℝ Ψ (Φ x)) x‖ ≤ ‖iteratedFDeriv ℝ 2 Ψ (Φ x)‖ * ‖fderiv ℝ Φ x‖ := by
    rw [norm_iteratedFDeriv_two]; exact norm_fderiv_comp_le' (hd _) (hd' x)
  rw [norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_two] at a2
  rw [← norm_iteratedFDeriv_fderiv, fderiv_comp_eq (hΨ.differentiable (by norm_num)) hd']
  refine ((ContinuousLinearMap.compL ℝ D E F).norm_iteratedFDeriv_le_of_bilinear_of_le_one hA (h2.of_le (le_sm 2)) x (n := 2) (by norm_num)
    (ContinuousLinearMap.norm_compL_le ℝ D E F)).trans ?_
  have e2 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ Φ) x‖ = ‖iteratedFDeriv ℝ 3 Φ x‖ := norm_iteratedFDeriv_fderiv
  have e1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ Φ) x‖ = ‖iteratedFDeriv ℝ 2 Φ x‖ := norm_iteratedFDeriv_fderiv
  have e0 : ‖iteratedFDeriv ℝ 1 (fun x => fderiv ℝ Ψ (Φ x)) x‖ = ‖fderiv ℝ (fun x => fderiv ℝ Ψ (Φ x)) x‖ := norm_iteratedFDeriv_one _
  have e3 : ‖iteratedFDeriv ℝ (2 - 2) (fderiv ℝ Φ) x‖ = ‖fderiv ℝ Φ x‖ := norm_iteratedFDeriv_zero
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, e3]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, norm_iteratedFDeriv_zero, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
    e0, e1, e2, Nat.cast_one, one_mul, Nat.cast_ofNat]
  have b2 := mul_le_mul_of_nonneg_right a2 (norm_nonneg (fderiv ℝ Φ x))
  have b1 := mul_le_mul_of_nonneg_right a1 (norm_nonneg (iteratedFDeriv ℝ 2 Φ x))
  generalize ‖iteratedFDeriv ℝ 2 (fun x => fderiv ℝ Ψ (Φ x)) x‖ = z1 at *
  generalize ‖fderiv ℝ (fun x => fderiv ℝ Ψ (Φ x)) x‖ = z2 at *
  linear_combination b2 + 2 * b1

/-- The second derivative of a composition in one direction. -/
theorem d2_comp_apply (hΨ : ContDiff ℝ 3 Ψ) (hΦ : ContDiff ℝ sm Φ) (x v : D) :
    fderiv ℝ (fderiv ℝ fun x => Ψ (Φ x)) x v v =
      fderiv ℝ (fderiv ℝ Ψ) (Φ x) (fderiv ℝ Φ x v) (fderiv ℝ Φ x v) + fderiv ℝ Ψ (Φ x) (fderiv ℝ (fderiv ℝ Φ) x v v) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ Ψ) := hΨ.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ sm (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) (Φ x) := (h1.differentiable (by norm_num)) _
  have hd' : DifferentiableAt ℝ Φ x := (hΦ.differentiable (by simp)) x
  have hc : HasFDerivAt (fun x => fderiv ℝ Ψ (Φ x)) ((fderiv ℝ (fderiv ℝ Ψ) (Φ x)).comp (fderiv ℝ Φ x)) x := hd.hasFDerivAt.comp x hd'.hasFDerivAt
  rw [fderiv_comp_eq (hΨ.differentiable (by norm_num)) (hΦ.differentiable (by simp)),
    ((ContinuousLinearMap.compL ℝ D E F).hasFDerivAt_of_bilinear hc ((h2.differentiable (by simp)) x).hasFDerivAt).fderiv]
  simp [add_comm]

/-! ### Scaling -/

theorem fderiv_scale (f : D → F) (S c : ℝ) : fderiv ℝ (fun y => S • f (c • y)) = fun y => (S * c) • fderiv ℝ f (c • y) := by
  funext y
  have h : fderiv ℝ (fun y => S • f (c • y)) y = S • fderiv ℝ (fun y => f (c • y)) y := by
    have := fderiv_const_smul_field (𝕜 := ℝ) (f := fun y => f (c • y)) S
    exact congrFun this y
  rw [h, fderiv_comp_smul, smul_smul]

theorem norm_iteratedFDeriv_scale (f : D → F) (S c : ℝ) (j : ℕ) (y : D) :
    ‖iteratedFDeriv ℝ j (fun y => S • f (c • y)) y‖ = |S| * |c| ^ j * ‖iteratedFDeriv ℝ j f (c • y)‖ := by
  induction j generalizing F S y with
  | zero => simp [norm_smul]
  | succ j ih => rw [← norm_iteratedFDeriv_fderiv, fderiv_scale, ih, norm_iteratedFDeriv_fderiv, abs_mul]; ring

end ThickPoints.Qh
