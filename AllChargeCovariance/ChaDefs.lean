import AllChargeCovariance.StatementCheckForms

/-!
# The normalized charts `ψ_p`: definition, inverse, `ψ_p` as a conformal diffeomorphism

`ψ_p(x) = |p|² R_p(I(x - p)) - p`, with `R_p` the reflection in the hyperplane orthogonal to `p` and `I(y) = y/|y|²`. As `R_p p = -p` this is the formula
`|p|² R_p(I(x - p) + p/|p|²)`. It is the Möbius map with pole `p`, `ψ_p(0) = 0` and `Dψ_p(0) = id`.

* `psi p`: the map, total in `p` and `x`; `away p`: the open set `ℝ^d \ {p}`.
* `chart hp : ConformalDiffeo (away p) (away (-p))` for `p ≠ 0`, with inverse `psi (-p)`.
* `lamP p x = |p|²/|x - p|²`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set

namespace AllChargeCovariance.Cha

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `R_p`, the reflection in the hyperplane orthogonal to `p` (the identity for `p = 0`). -/
def refl (p : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ p)ᗮ.reflection

/-- **The chart `ψ_p`**. -/
def psi (p x : E) : E := ‖p‖ ^ 2 • refl p (inv0 (x - p)) - p

/-- `λ_p(x) = |p|²/|x - p|²`. -/
def lamP (p x : E) : ℝ := ‖p‖ ^ 2 / ‖x - p‖ ^ 2

/-- `ℝ^d \ {p}`. -/
def away (p : E) : Opens E := ⟨{p}ᶜ, isOpen_compl_singleton⟩

omit [InnerProductSpace ℝ E] in
theorem mem_away {p x : E} : x ∈ away p ↔ x ≠ p := Iff.rfl

theorem refl_self (p : E) : refl p p = -p := Submodule.reflection_orthogonalComplement_singleton_eq_neg p

theorem refl_refl (p x : E) : refl p (refl p x) = x := Submodule.reflection_reflection _ x

theorem refl_neg (p : E) : refl (-p) = refl p := by
  unfold refl
  have h : (ℝ ∙ -p) = ℝ ∙ p := by simpa using Submodule.span_singleton_smul_eq (R := ℝ) (r := -1) (IsUnit.neg isUnit_one) p
  simp only [h]

theorem inv0_isom (O : E ≃ₗᵢ[ℝ] E) (x : E) : inv0 (O x) = O (inv0 x) := by
  simp [inv0]

theorem inv0_smul {c : ℝ} (hc : c ≠ 0) (x : E) : inv0 (c • x) = c⁻¹ • inv0 x := by
  simp only [inv0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 1
  field_simp

theorem inv0_eq_zero {x : E} : inv0 x = 0 ↔ x = 0 := ⟨fun h => by_contra fun h' => inv0_ne_zero h' h, fun h => by rw [h, inv0_zero]⟩

theorem psi_add (p x : E) : psi p x + p = ‖p‖ ^ 2 • refl p (inv0 (x - p)) := sub_add_cancel _ _

theorem psi_zero {p : E} (hp : p ≠ 0) : psi p 0 = 0 := by
  have h : ‖p‖ ^ 2 ≠ 0 := by simpa using hp
  rw [psi, zero_sub, inv0, map_smul, map_neg, refl_self, neg_neg, norm_neg, smul_smul, mul_inv_cancel₀ h, one_smul, sub_self]

theorem psi_ne {p x : E} (hp : p ≠ 0) (hx : x ≠ p) : psi p x ≠ -p := fun h => by
  have h1 := psi_add p x
  rw [h, neg_add_cancel, eq_comm, smul_eq_zero, LinearIsometryEquiv.map_eq_zero_iff, inv0_eq_zero, sub_eq_zero] at h1
  exact h1.elim (by simpa using hp) hx

/-- `ψ_{-p} ∘ ψ_p = id`. -/
theorem psi_neg_psi {p x : E} (hp : p ≠ 0) (_ : x ≠ p) : psi (-p) (psi p x) = x := by
  have h : ‖p‖ ^ 2 ≠ 0 := by simpa using hp
  rw [psi, norm_neg, refl_neg, sub_neg_eq_add, sub_neg_eq_add, psi_add, inv0_smul h, inv0_isom, inv0_inv0, map_smul, refl_refl, smul_smul,
    mul_inv_cancel₀ h, one_smul, sub_add_cancel]

theorem contDiffAt_psi {n : WithTop ℕ∞} {p x : E} (hx : x ≠ p) : ContDiffAt ℝ n (psi p) x := by
  have h1 : ContDiffAt ℝ n (fun x : E => inv0 (x - p)) x :=
    (contDiffAt_inv0 (n := n) (sub_ne_zero.2 hx)).comp x (contDiffAt_id.sub contDiffAt_const)
  exact (((refl p).toContinuousLinearEquiv.contDiff.contDiffAt.comp x h1).const_smul (‖p‖ ^ 2)).sub contDiffAt_const

/-- The derivative of `ψ_p` is `λ_p(x) R_p R_{x-p}`. -/
theorem hasFDerivAt_psi {p x : E} (hx : x ≠ p) :
    HasFDerivAt (psi p) (lamP p x • ((refl (x - p)).trans (refl p)).toContinuousLinearEquiv.toContinuousLinearMap) x := by
  have h0 := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := 1) (sub_ne_zero.2 hx)
  rw [← show (inv0 : E → E) = EuclideanGeometry.inversion 0 1 from funext inv0_eq] at h0
  have h1 := h0.comp x ((hasFDerivAt_id x).sub_const p)
  have h2 := (((refl p).toContinuousLinearEquiv.hasFDerivAt.comp x h1).const_smul (‖p‖ ^ 2)).sub_const p
  refine h2.congr_fderiv ?_
  ext v
  simp only [lamP, refl, sub_zero, dist_zero_right, smul_apply, ContinuousLinearMap.comp_apply]
  simp [smul_smul, div_eq_mul_inv]

omit [InnerProductSpace ℝ E] in
theorem lamP_pos {p x : E} (hp : p ≠ 0) (hx : x ≠ p) : 0 < lamP p x := by
  have h1 := norm_pos_iff.2 hp; have h2 := norm_pos_iff.2 (sub_ne_zero.2 hx)
  unfold lamP; positivity

/-- **`ψ_p` as a conformal diffeomorphism `ℝ^d \ {p} → ℝ^d \ {-p}`**, with inverse `ψ_{-p}`. -/
def chart {p : E} (hp : p ≠ 0) : ConformalDiffeo (away p) (away (-p)) where
  toFun := psi p
  invFun := psi (-p)
  mapsTo _ hx := psi_ne hp hx
  mapsTo_inv y hy := by have h := psi_ne (neg_ne_zero.2 hp) (x := y) hy; rwa [neg_neg] at h
  left_inv _ hx := psi_neg_psi hp hx
  right_inv y hy := by have h := psi_neg_psi (neg_ne_zero.2 hp) (x := y) hy; rwa [neg_neg] at h
  smooth _ hx := (contDiffAt_psi hx).contDiffWithinAt
  smooth_inv _ hy := (contDiffAt_psi hy).contDiffWithinAt
  conformal x hx := ⟨_, hasFDerivAt_psi hx, lamP p x, (lamP_pos hp hx).ne', ((refl (x - p)).trans (refl p)).toLinearIsometry, rfl⟩

@[simp] theorem chart_toFun {p : E} (hp : p ≠ 0) : (chart hp).toFun = psi p := rfl
@[simp] theorem chart_invFun {p : E} (hp : p ≠ 0) : (chart hp).invFun = psi (-p) := rfl

end AllChargeCovariance.Cha
