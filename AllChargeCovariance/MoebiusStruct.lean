import AllChargeCovariance.MoebiusAux

/-!
# The second derivatives of `ρ` and `ρ φ` for a conformal map `φ` with factor `1/ρ`

If `ρ² ⟪Dφ u, Dφ v⟫ = ⟪u, v⟫`, then `D²(ρφ)(u,v) = D²ρ(u,v) φ` for orthogonal `u, v`; one more derivative in a third
orthogonal direction (here `d ≥ 3` enters) gives `D²ρ(u,v) = 0`, so that the lemma of `MoebiusAux` applies to `ρ` and to `ρ φ`.
-/

open scoped RealInnerProductSpace ContDiff Topology

namespace AllChargeCovariance.Moebius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem D2_smul {ρ : E → ℝ} {φ : E → E} {x : E} (hρ : ContDiffAt ℝ 2 ρ x) (hφ : ContDiffAt ℝ 2 φ x) (u v : E) :
    D2 (fun y => ρ y • φ y) x u v = D2 ρ x u v • φ x +
      (fderiv ℝ ρ x u • fderiv ℝ φ x v + fderiv ℝ ρ x v • fderiv ℝ φ x u + ρ x • D2 φ x u v) := by
  have h1 : (fun y => fderiv ℝ (fun y => ρ y • φ y) y v) =ᶠ[𝓝 x]
      fun y => ρ y • fderiv ℝ φ y v + fderiv ℝ ρ y v • φ y := by
    filter_upwards [hρ.eventually (by simp), hφ.eventually (by simp)] with y h1 h2
    rw [fderiv_fun_smul (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))]
    simp
  have h2 := (hasFDerivAt_fderiv_apply (hρ.smul hφ) v).fderiv
  have h3 := ((hρ.differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_fderiv_apply hφ v)).add
    ((hasFDerivAt_fderiv_apply hρ v).smul (hφ.differentiableAt (by simp)).hasFDerivAt)
  have h4 := congrArg (fun T => T u) (h2.symm.trans (h1.fderiv_eq.trans h3.fderiv))
  simp only [ContinuousLinearMap.flip_apply] at h4
  refine Eq.trans h4 ?_
  simp [D2]
  abel

/-- The hypothesis `ρ² ⟪Dφ u, Dφ v⟫ = ⟪u, v⟫`, `ρ > 0` on `U`: `φ` is conformal with factor `1/ρ`. -/
structure IsConfFactor (U : Set E) (φ : E → E) (ρ : E → ℝ) : Prop where
  pos : ∀ x ∈ U, 0 < ρ x
  inner_eq : ∀ x ∈ U, ∀ u v, ρ x ^ 2 * ⟪fderiv ℝ φ x u, fderiv ℝ φ x v⟫ = ⟪u, v⟫

variable {U : Set E} {φ : E → E} {ρ : E → ℝ}

theorem IsConfFactor.injective (h : IsConfFactor U φ ρ) {x : E} (hx : x ∈ U) :
    Function.Injective (fderiv ℝ φ x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have := h.inner_eq x hx v v
  rw [hv] at this
  simpa using this.symm

theorem IsConfFactor.surjective [FiniteDimensional ℝ E] (h : IsConfFactor U φ ρ) {x : E} (hx : x ∈ U) :
    Function.Surjective (fderiv ℝ φ x) :=
  (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ x : E →ₗ[ℝ] E))).1 (h.injective hx)

theorem IsConfFactor.eq_of_inner [FiniteDimensional ℝ E] (h : IsConfFactor U φ ρ) {x : E} (hx : x ∈ U) {a b : E}
    (hab : ∀ w, ⟪a, fderiv ℝ φ x w⟫ = ⟪b, fderiv ℝ φ x w⟫) : a = b := by
  refine ext_inner_right ℝ fun z => ?_
  obtain ⟨w, rfl⟩ := h.surjective hx z
  exact hab w

theorem IsConfFactor.first (h : IsConfFactor U φ ρ) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hρ : ContDiffAt ℝ 2 ρ x) (hφ : ContDiffAt ℝ 2 φ x) (u v w : E) :
    2 * fderiv ℝ ρ x u * ⟪fderiv ℝ φ x v, fderiv ℝ φ x w⟫ +
      ρ x * (⟪D2 φ x u v, fderiv ℝ φ x w⟫ + ⟪D2 φ x u w, fderiv ℝ φ x v⟫) = 0 := by
  have h1 : (fun y => ρ y ^ 2 * ⟪fderiv ℝ φ y v, fderiv ℝ φ y w⟫) =ᶠ[𝓝 x] fun _ => ⟪v, w⟫ := by
    filter_upwards [hU.mem_nhds hx] with y hy using h.inner_eq y hy v w
  have h2 := ((hρ.differentiableAt (by simp)).hasFDerivAt.pow 2).mul
    ((hasFDerivAt_fderiv_apply hφ v).inner ℝ (hasFDerivAt_fderiv_apply hφ w))
  have h3 := congrArg (fun T => T u) (h2.fderiv.symm.trans h1.fderiv_eq)
  simp [fderivInnerCLM_apply] at h3
  have h4 := (h.pos x hx).ne'
  change _ * (⟪_, D2 φ x u w⟫ + ⟪D2 φ x u v, _⟫) + _ = _ at h3
  rw [real_inner_comm (D2 φ x u w)] at h3
  apply mul_left_cancel₀ h4
  linear_combination h3

/-- The full identity for the part `S(u,v)` of `D²(ρφ)`. -/
theorem IsConfFactor.second (h : IsConfFactor U φ ρ) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hρ : ContDiffAt ℝ 2 ρ x) (hφ : ContDiffAt ℝ 2 φ x) (u v w : E) :
    ρ x ^ 2 * ⟪fderiv ℝ ρ x u • fderiv ℝ φ x v + fderiv ℝ ρ x v • fderiv ℝ φ x u + ρ x • D2 φ x u v,
      fderiv ℝ φ x w⟫ = fderiv ℝ ρ x w * ⟪u, v⟫ := by
  have e1 := h.first hU hx hρ hφ u v w
  have e2 := h.first hU hx hρ hφ v u w
  have e3 := h.first hU hx hρ hφ w u v
  rw [D2_symm hφ v u] at e2
  rw [D2_symm hφ w u, D2_symm hφ w v] at e3
  rw [← h.inner_eq x hx u v]
  simp only [inner_add_left, real_inner_smul_left]
  linear_combination (ρ x ^ 2 / 2) * (e1 + e2 - e3)

variable [FiniteDimensional ℝ E]

theorem IsConfFactor.D2_smul_orthogonal (h : IsConfFactor U φ ρ) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hρ : ContDiffAt ℝ 2 ρ x) (hφ : ContDiffAt ℝ 2 φ x) {u v : E} (huv : ⟪u, v⟫ = 0) :
    D2 (fun y => ρ y • φ y) x u v = D2 ρ x u v • φ x := by
  have hS : fderiv ℝ ρ x u • fderiv ℝ φ x v + fderiv ℝ ρ x v • fderiv ℝ φ x u + ρ x • D2 φ x u v = 0 := by
    refine h.eq_of_inner hx fun w => ?_
    have h1 := h.second hU hx hρ hφ u v w
    rw [huv, mul_zero] at h1
    rw [inner_zero_left]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (h.pos x hx).ne')
  rw [D2_smul hρ hφ, hS, add_zero]

/-- Here the dimension is at least three. -/
theorem IsConfFactor.D2_orthogonal (h : IsConfFactor U φ ρ) (hd : 3 ≤ Module.finrank ℝ E) (hU : IsOpen U)
    (hρ : ContDiffOn ℝ 3 ρ U) (hφ : ContDiffOn ℝ 3 φ U) {x : E} (hx : x ∈ U) {u v : E} (huv : ⟪u, v⟫ = 0) :
    D2 ρ x u v = 0 := by
  have hρ' : ∀ y ∈ U, ContDiffAt ℝ 3 ρ y := fun y hy => hρ.contDiffAt (hU.mem_nhds hy)
  have hφ' : ∀ y ∈ U, ContDiffAt ℝ 3 φ y := fun y hy => hφ.contDiffAt (hU.mem_nhds hy)
  obtain ⟨w, hw0, huw, hvw⟩ := exists_ne_zero_orthogonal₂ hd u v
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact hvw
  have key : ∀ a b, ⟪a, b⟫ = 0 → ∀ c, fderiv ℝ (fun y => D2 (fun y => ρ y • φ y) y a b) x c =
      D2 ρ x a b • fderiv ℝ φ x c + fderiv ℝ (fun y => D2 ρ y a b) x c • φ x := by
    intro a b hab c
    have h1 : (fun y => D2 (fun y => ρ y • φ y) y a b) =ᶠ[𝓝 x] fun y => D2 ρ y a b • φ y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact h.D2_smul_orthogonal hU hy ((hρ' y hy).of_le (by norm_num)) ((hφ' y hy).of_le (by norm_num)) hab
    rw [h1.fderiv_eq, fderiv_fun_smul (hasFDerivAt_D2 (hρ' x hx) a b).differentiableAt
      ((hφ' x hx).differentiableAt (by simp))]
    simp
  have h1 := D3_swap ((hρ' x hx).smul (hφ' x hx)) u v w
  have h2 := D3_swap (hρ' x hx) u v w
  have h3 := (key u v huv w).symm.trans (h1.trans (key w v hwv u))
  rw [h2, add_left_inj] at h3
  have h4 := congrArg (fun z => ρ x ^ 2 * ⟪z, fderiv ℝ φ x w⟫) h3
  simp only [real_inner_smul_left] at h4
  rw [mul_left_comm, h.inner_eq x hx, mul_left_comm, h.inner_eq x hx, huw, mul_zero] at h4
  exact (mul_eq_zero.1 h4).resolve_right (inner_self_ne_zero.2 hw0)

end AllChargeCovariance.Moebius
