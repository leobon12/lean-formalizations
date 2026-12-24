import AllChargeCovariance.StatementDiffeo
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The inversion `I(x) = x/|x|²` as a conformal diffeomorphism (the paper, (6))

For an open `V` with `0 ∉ V` the map `I` is a conformal diffeomorphism `I⁻¹(V) → V`, with inverse `I`, and `λ_I(x) = |x|⁻²`, so that `q log λ_I = -2 q log |x|`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set
open scoped Distributions

namespace AllChargeCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`I(x) = x/|x|²`**. At `x = 0` Lean's value is `0`; the point `0` is excluded in all uses. -/
def inv0 (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

theorem inv0_eq (x : E) : inv0 x = EuclideanGeometry.inversion (0 : E) 1 x := by
  simp [inv0, EuclideanGeometry.inversion]

theorem inv0_zero : inv0 (0 : E) = 0 := by simp [inv0]

theorem inv0_inv0 (x : E) : inv0 (inv0 x) = x := by
  rw [inv0_eq, inv0_eq]; exact EuclideanGeometry.inversion_inversion _ one_ne_zero _

theorem inv0_ne_zero {x : E} (hx : x ≠ 0) : inv0 x ≠ 0 := fun h => hx (by rw [← inv0_inv0 x, h, inv0_zero])

theorem contDiffAt_inv0 {n : WithTop ℕ∞} {x : E} (hx : x ≠ 0) : ContDiffAt ℝ n (inv0 : E → E) x :=
  ((contDiff_norm_sq ℝ).contDiffAt.inv (by simpa using hx)).smul contDiffAt_id

theorem ne_zero_of_inv0_mem {V : Opens E} (h0 : (0 : E) ∉ V) {x : E} (hx : inv0 x ∈ V) : x ≠ 0 := by
  rintro rfl; rw [inv0_zero] at hx; exact h0 hx

/-- **The domain `I⁻¹(V)`**, open because `0 ∉ V`; it does not contain `0`. -/
def invOpens (V : Opens E) (h0 : (0 : E) ∉ V) : Opens E :=
  ⟨inv0 ⁻¹' V, isOpen_iff_mem_nhds.2 fun _ hx =>
    (contDiffAt_inv0 (n := 0) (ne_zero_of_inv0_mem h0 hx)).continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds hx)⟩

/-- **The inversion `I : I⁻¹(V) → V`** as a conformal diffeomorphism. -/
def inversion (V : Opens E) (h0 : (0 : E) ∉ V) : ConformalDiffeo (invOpens V h0) V where
  toFun := inv0
  invFun := inv0
  mapsTo _ hx := hx
  mapsTo_inv y hy := by change inv0 (inv0 y) ∈ V; rwa [inv0_inv0]
  left_inv x _ := inv0_inv0 x
  right_inv y _ := inv0_inv0 y
  smooth _ hx := (contDiffAt_inv0 (ne_zero_of_inv0_mem h0 hx)).contDiffWithinAt
  smooth_inv _ hy := (contDiffAt_inv0 (fun h => h0 (h ▸ hy))).contDiffWithinAt
  conformal x hx := by
    have h := EuclideanGeometry.hasFDerivAt_inversion (R := 1) (ne_zero_of_inv0_mem h0 hx)
    have he : (inv0 : E → E) = EuclideanGeometry.inversion 0 1 := funext inv0_eq
    rw [he]
    refine ⟨_, h, (1 / dist x 0) ^ 2, ?_, (((ℝ ∙ (x - 0))ᗮ).reflection).toLinearIsometry, rfl⟩
    have := dist_pos.2 (ne_zero_of_inv0_mem h0 hx)
    positivity

end AllChargeCovariance
