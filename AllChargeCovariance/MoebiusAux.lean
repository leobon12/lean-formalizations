import Mathlib

/-!
# Functions whose second derivative vanishes on orthogonal pairs

On a connected open set of a Euclidean space of dimension at least two, a `C³` function `f` with
`D²f(x)(u, v) = 0` for all orthogonal `u, v` is `x ↦ (|x|²/2) m + L x + c`.
-/

open scoped RealInnerProductSpace ContDiff Topology

namespace AllChargeCovariance.Moebius

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second derivative `D²f(x)(u, v)`. -/
noncomputable def D2 (f : E → F) (x u v : E) : F := fderiv ℝ (fderiv ℝ f) x u v

theorem contDiffAt_fderiv {f : E → F} {x : E} {n m : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (fderiv ℝ f) x := hf.fderiv_right h

theorem D2_symm {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) : D2 f x u v = D2 f x v u :=
  (hf.isSymmSndFDerivAt (by simp)) u v

theorem hasFDerivAt_fderiv_apply {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiffAt_fderiv (m := 1) hf (by norm_num)).differentiableAt (by simp)
  have := h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  convert this using 1
  ext w
  simp

theorem hasFDerivAt_D2 {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v : E) :
    HasFDerivAt (fun y => D2 f y u v)
      (((ContinuousLinearMap.apply ℝ F v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) u)).comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)) x := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := contDiffAt_fderiv hf (by norm_num)
  have h : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (contDiffAt_fderiv (m := 1) h1 (by norm_num)).differentiableAt (by simp)
  have h2 := (h.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  refine HasFDerivAt.congr_fderiv (f := fun y => D2 f y u v) h2 ?_
  ext w
  simp

/-- The third derivative is symmetric in its first two arguments. -/
theorem D3_swap {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => D2 f y u v) x w = fderiv ℝ (fun y => D2 f y w v) x u := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := contDiffAt_fderiv hf (by norm_num)
  rw [(hasFDerivAt_D2 hf u v).fderiv, (hasFDerivAt_D2 hf w v).fderiv]
  have := (h1.isSymmSndFDerivAt (by simp)) w u
  simp [this]

/-- A symmetric bilinear map which vanishes on orthogonal pairs is a multiple of the inner product. -/
theorem bilin_eq_inner_smul (B : E →L[ℝ] E →L[ℝ] F) (hs : ∀ u v, B u v = B v u)
    (h0 : ∀ u v, ⟪u, v⟫ = 0 → B u v = 0) {e : E} (he : ‖e‖ = 1) (u v : E) :
    B u v = ⟪u, v⟫ • B e e := by
  have hd : ∀ u, B u u = (‖u‖ ^ 2) • B e e := by
    intro u
    have h1 := h0 (u + ‖u‖ • e) (u - ‖u‖ • e) (by
      simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he, real_inner_comm u e]
      simp; ring)
    simp only [map_add, map_sub, map_smul, add_apply, smul_apply] at h1
    rw [hs e u] at h1
    rw [← sub_eq_zero, ← h1]
    module
  by_cases hu : u = 0
  · simp [hu]
  have hn : ‖u‖ ^ 2 ≠ 0 := by positivity
  have h2 := h0 u (v - (⟪u, v⟫ / ‖u‖ ^ 2) • u) (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; ring)
  rw [map_sub, map_smul, hd u, sub_eq_zero, smul_smul, div_mul_cancel₀ _ hn] at h2
  exact h2

theorem exists_unit_orthogonal [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) (w : E) :
    ∃ e : E, ‖e‖ = 1 ∧ ⟪w, e⟫ = 0 := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (ℝ ∙ w)ᗮ, z ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    have h2 : Module.finrank ℝ (ℝ ∙ w) ≤ 1 := by
      have := finrank_span_finset_le_card (R := ℝ) ({w} : Finset E)
      rwa [Finset.coe_singleton, Finset.card_singleton] at this
    rw [h, finrank_bot] at h1
    omega
  refine ⟨‖z‖⁻¹ • z, norm_smul_inv_norm hz0, ?_⟩
  rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hz, mul_zero]

theorem exists_ne_zero_orthogonal₂ [FiniteDimensional ℝ E] (hd : 3 ≤ Module.finrank ℝ E) (u v : E) :
    ∃ w : E, w ≠ 0 ∧ ⟪u, w⟫ = 0 ∧ ⟪v, w⟫ = 0 := by
  classical
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (Submodule.span ℝ (({u, v} : Finset E) : Set E))ᗮ, z ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (({u, v} : Finset E) : Set E))
    have h2 : Module.finrank ℝ (Submodule.span ℝ (({u, v} : Finset E) : Set E)) ≤ _ :=
      finrank_span_finset_le_card (R := ℝ) ({u, v} : Finset E)
    have h3 := Finset.card_le_two (a := u) (b := v)
    rw [h, finrank_bot] at h1
    omega
  rw [Submodule.mem_orthogonal] at hz
  exact ⟨z, hz0, hz u (Submodule.subset_span (by simp)), hz v (Submodule.subset_span (by simp))⟩

/-- If `D²f` vanishes on orthogonal pairs, then `f` is `(|x|²/2) m` plus an affine map. -/
theorem quadratic_of_D2_orthogonal [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) {U : Set E}
    (hU : IsOpen U) (hc : IsPreconnected U) {f : E → F} (hf : ContDiffOn ℝ 3 f U)
    (h0 : ∀ x ∈ U, ∀ u v, ⟪u, v⟫ = 0 → D2 f x u v = 0) :
    ∃ (m : F) (L : E →L[ℝ] F) (c : F),
      (∀ x ∈ U, f x = (‖x‖ ^ 2 / 2) • m + L x + c) ∧
      (∀ x ∈ U, ∀ v, fderiv ℝ f x v = ⟪x, v⟫ • m + L v) ∧
      ∀ x ∈ U, ∀ u v, D2 f x u v = ⟪u, v⟫ • m := by
  have hfa : ∀ x ∈ U, ContDiffAt ℝ 3 f x := fun x hx => hf.contDiffAt (hU.mem_nhds hx)
  have hfa2 : ∀ x ∈ U, ContDiffAt ℝ 2 f x := fun x hx => (hfa x hx).of_le (by norm_num)
  obtain ⟨e, he, -⟩ := exists_unit_orthogonal hd (0 : E)
  have key : ∀ x ∈ U, ∀ e, ‖e‖ = 1 → ∀ u v, D2 f x u v = ⟪u, v⟫ • D2 f x e e := fun x hx e he u v =>
    bilin_eq_inner_smul (fderiv ℝ (fderiv ℝ f) x) (D2_symm (hfa2 x hx)) (h0 x hx) he u v
  obtain ⟨m, hm⟩ : ∃ m, ∀ x ∈ U, D2 f x e e = m := by
    refine hU.exists_is_const_of_fderiv_eq_zero hc
      (fun x hx => (hasFDerivAt_D2 (hfa x hx) e e).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    ext w
    obtain ⟨a, ha, haw⟩ := exists_unit_orthogonal hd w
    have h1 : (fun y => D2 f y e e) =ᶠ[𝓝 x] fun y => D2 f y a a := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [key y hy a ha e e, real_inner_self_eq_norm_sq, he]; simp
    have h2 : (fun y => D2 f y w a) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy using h0 y hy w a haw
    rw [h1.fderiv_eq, D3_swap (hfa x hx), h2.fderiv_eq]
    simp
  have hD2 : ∀ x ∈ U, ∀ u v, D2 f x u v = ⟪u, v⟫ • m := fun x hx u v => by
    rw [key x hx e he u v, hm x hx]
  -- the first derivative
  let G : E →L[ℝ] (E →L[ℝ] F) := (ContinuousLinearMap.smulRightL ℝ E F).flip m ∘L innerSL ℝ
  have hG : ∀ x v, G x v = ⟪x, v⟫ • m := fun x v => rfl
  obtain ⟨L, hL⟩ : ∃ L, U.EqOn (fderiv ℝ f) (G · + L) := by
    refine hU.exists_eq_add_of_fderiv_eq hc (fun x hx => ?_) G.differentiable.differentiableOn ?_
    · exact ((contDiffAt_fderiv (m := 1) (hfa2 x hx) (by norm_num)).differentiableAt
        (by simp)).differentiableWithinAt
    · intro x hx
      ext u v
      rw [G.fderiv, hG]
      exact hD2 x hx u v
  have hD1 : ∀ x ∈ U, ∀ v, fderiv ℝ f x v = ⟪x, v⟫ • m + L v := fun x hx v => by
    rw [hL hx]; rfl
  have hq : ∀ x, HasFDerivAt (fun x : E => (‖x‖ ^ 2 / 2) • m + L x) (G x + L) x := by
    intro x
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)).smul_const m
    have h2 := h1.add L.hasFDerivAt
    convert h2 using 1
    · ext y; simp [div_eq_mul_inv]
    · ext v; simp [hG]
  obtain ⟨c, hc'⟩ := hU.exists_eq_add_of_fderiv_eq hc (hf.differentiableOn (by simp))
    (fun x _ => (hq x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hq x).fderiv, hL hx])
  exact ⟨m, L, c, fun x hx => hc' hx, hD1, hD2⟩

end AllChargeCovariance.Moebius
