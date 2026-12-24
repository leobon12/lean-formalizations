import AllChargeCovariance.MoebiusLiouville

/-!
# The conformal factor `λ = |det Dφ|^(1/d)` and Liouville's theorem for `C⁴` maps

The conformal factor, and the theorem for `C⁴` maps which have a conformal derivative.
-/

open scoped RealInnerProductSpace ContDiff Topology
open EuclideanGeometry

namespace AllChargeCovariance.Moebius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conformal factor `λ_φ(x) = |det Dφ(x)|^(1/d)` of the paper, `d = dim E`. -/
noncomputable def lam (φ : E → E) (x : E) : ℝ :=
  |(fderiv ℝ φ x).det| ^ (1 / (Module.finrank ℝ E : ℝ))

theorem lam_nonneg (φ : E → E) (x : E) : 0 ≤ lam φ x := Real.rpow_nonneg (abs_nonneg _) _

/-- In coordinates this is literally `|det Dφ(x)|^(1/d)`. -/
theorem lam_euclidean {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : lam φ x = |(fderiv ℝ φ x).det| ^ (1 / (d : ℝ)) := by
  rw [lam, finrank_euclideanSpace_fin]

/-- A linear map is conformal if and only if it multiplies all norms by one positive number. -/
theorem isConformalMap_iff_norm (A : E →L[ℝ] E) :
    IsConformalMap A ↔ ∃ c : ℝ, 0 < c ∧ ∀ v, ‖A v‖ = c * ‖v‖ := by
  constructor
  · rintro ⟨c, hc, O, rfl⟩
    exact ⟨|c|, abs_pos.2 hc, fun v => by simp [norm_smul]⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc.ne', ⟨(c⁻¹ • A : E →L[ℝ] E), fun v => ?_⟩, ?_⟩
    · change ‖c⁻¹ • A v‖ = ‖v‖
      rw [norm_smul, h, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_cancel_left₀ hc.ne']
    · ext v
      exact (smul_inv_smul₀ hc.ne' (A v)).symm

theorem isConformalMap_of_pos_smul {A : E →L[ℝ] E}
    (h : ∃ c : ℝ, 0 < c ∧ ∃ O : E →ₗᵢ[ℝ] E, A = c • O.toContinuousLinearMap) : IsConformalMap A := by
  obtain ⟨c, hc, O, rfl⟩ := h
  exact ⟨c, hc.ne', O, rfl⟩

variable [FiniteDimensional ℝ E]

/-- If `|Dφ(x) v| = c |v|` for all `v`, then `λ_φ(x) = c`. -/
theorem lam_eq_of_norm (hd : 0 < Module.finrank ℝ E) {φ : E → E} {x : E} {c : ℝ} (hc : 0 < c)
    (h : ∀ v, ‖fderiv ℝ φ x v‖ = c * ‖v‖) : lam φ x = c := by
  obtain ⟨O, hO⟩ : ∃ O : E →ₗᵢ[ℝ] E, (fderiv ℝ φ x : E →ₗ[ℝ] E) = c • O.toLinearMap := by
    refine ⟨⟨(c⁻¹ • fderiv ℝ φ x : E →L[ℝ] E), fun v => ?_⟩, ?_⟩
    · change ‖c⁻¹ • fderiv ℝ φ x v‖ = ‖v‖
      rw [norm_smul, h, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_cancel_left₀ hc.ne']
    · ext v
      exact (smul_inv_smul₀ hc.ne' (fderiv ℝ φ x v)).symm
  have h1 : |(fderiv ℝ φ x).det| = c ^ Module.finrank ℝ E := by
    change |LinearMap.det (fderiv ℝ φ x : E →ₗ[ℝ] E)| = _
    rw [← LinearMap.normDet_eq_abs_det, hO, LinearMap.normDet_smul, O.normDet_eq_one, mul_one,
      Real.norm_eq_abs, abs_of_pos hc]
  rw [lam, h1, one_div, Real.pow_rpow_inv_natCast hc.le hd.ne']

theorem norm_fderiv_eq_lam (hd : 0 < Module.finrank ℝ E) {φ : E → E} {x : E}
    (h : IsConformalMap (fderiv ℝ φ x)) : 0 < lam φ x ∧ ∀ v, ‖fderiv ℝ φ x v‖ = lam φ x * ‖v‖ := by
  obtain ⟨c, hc, hv⟩ := (isConformalMap_iff_norm _).1 h
  rw [lam_eq_of_norm hd hc hv]
  exact ⟨hc, hv⟩

theorem inner_fderiv_eq_lam (hd : 0 < Module.finrank ℝ E) {φ : E → E} {x : E}
    (h : IsConformalMap (fderiv ℝ φ x)) (u v : E) :
    ⟪fderiv ℝ φ x u, fderiv ℝ φ x v⟫ = lam φ x ^ 2 * ⟪u, v⟫ := by
  have hn := (norm_fderiv_eq_lam hd h).2
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add, hn, hn, hn,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

/-- `λ` is as smooth as `Dφ`. -/
theorem contDiffOn_lam (hd : 0 < Module.finrank ℝ E) {U : Set E} (hU : IsOpen U) {φ : E → E} {n m : ℕ∞ω}
    (hφ : ContDiffOn ℝ n φ U) (hm : m + 1 ≤ n) (h : ∀ x ∈ U, IsConformalMap (fderiv ℝ φ x)) :
    ContDiffOn ℝ m (lam φ) U := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
  have h1 : ContDiffOn ℝ m (fun x => ‖fderiv ℝ φ x e‖) U := by
    refine ((hφ.fderiv_of_isOpen hU hm).clm_apply contDiffOn_const).norm ℝ fun x hx h0 => ?_
    obtain ⟨h2, h3⟩ := norm_fderiv_eq_lam hd (h x hx)
    have h4 := h3 e
    rw [h0, norm_zero, he, mul_one] at h4
    exact h2.ne h4
  refine h1.congr fun x hx => ?_
  rw [(norm_fderiv_eq_lam hd (h x hx)).2 e, he, mul_one]

/-- `log λ` is as smooth as `Dφ`. -/
theorem contDiffOn_log_lam (hd : 0 < Module.finrank ℝ E) {U : Set E} (hU : IsOpen U) {φ : E → E} {n m : ℕ∞ω}
    (hφ : ContDiffOn ℝ n φ U) (hm : m + 1 ≤ n) (h : ∀ x ∈ U, IsConformalMap (fderiv ℝ φ x)) :
    ContDiffOn ℝ m (fun x => Real.log (lam φ x)) U :=
  (contDiffOn_lam hd hU hφ hm h).log fun x hx => (norm_fderiv_eq_lam hd (h x hx)).1.ne'

omit [FiniteDimensional ℝ E] in
/-- The chain rule for `λ` (no conformality needed). -/
theorem lam_comp {φ g : E → E} {x : E} (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    lam (g ∘ φ) x = lam g (φ x) * lam φ x := by
  have h1 : (fderiv ℝ (g ∘ φ) x).det = (fderiv ℝ g (φ x)).det * (fderiv ℝ φ x).det := by
    rw [fderiv_comp x hg hφ]
    exact LinearMap.det_comp _ _
  rw [lam, lam, lam, h1, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- **Liouville's theorem.** In dimension at least three, a `C⁴` map on a connected open set with conformal derivative at every point is
a similarity, or a similarity after an inversion with pole outside the set. -/
theorem liouville (hd : 3 ≤ Module.finrank ℝ E) {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    {φ : E → E} (hφ : ContDiffOn ℝ 4 φ U) (h : ∀ x ∈ U, IsConformalMap (fderiv ℝ φ x)) : IsMoebiusOn U φ := by
  have hd0 : 0 < Module.finrank ℝ E := by omega
  have hl : ContDiffOn ℝ 3 (lam φ) U := contDiffOn_lam hd0 hU hφ (by norm_num) h
  refine liouville_of_factor (ρ := fun x => (lam φ x)⁻¹) ⟨fun x hx => ?_, fun x hx u v => ?_⟩ hd hU hc
    (hl.inv fun x hx => (norm_fderiv_eq_lam hd0 (h x hx)).1.ne') (hφ.of_le (by norm_num))
  · exact inv_pos.2 (norm_fderiv_eq_lam hd0 (h x hx)).1
  · have h1 := (norm_fderiv_eq_lam hd0 (h x hx)).1.ne'
    rw [inner_fderiv_eq_lam hd0 (h x hx)]
    field_simp

end AllChargeCovariance.Moebius
