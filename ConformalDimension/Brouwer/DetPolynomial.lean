import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.Matrix

/-!
# B1: the integral of `det (1 + t • M x)` is a polynomial in `t`

Packet PA-6, blueprint A §A9.2 (B1). For a matrix-valued map `M` continuous on a compact set `K` and a measure
finite on compacts, `t ↦ ∫_K det (1 + t • M x) dμ(x)` is the evaluation of one real polynomial: the coefficient of
`t^k` in `det (1 + t • M)` is the sum of the `k × k` principal minors of `M`
(`Matrix.coeff_det_one_add_X_smul_eq_sum_minors`), a continuous function of `M`, and the degree is at most the size
of the matrix (`Polynomial.natDegree_det_X_add_C_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Polynomial

namespace ConformalDimension.Brouwer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The coefficient of `t ^ k` in `det (1 + t • M)`. -/
def detCoeff (M : Matrix n n ℝ) (k : ℕ) : ℝ :=
  (Matrix.det (1 + (X : ℝ[X]) • M.map C)).coeff k

/-- `det (1 + t • M)` is the evaluation at `t` of the polynomial `det (1 + X • M)`. -/
theorem det_one_add_smul_eq_eval (M : Matrix n n ℝ) (t : ℝ) :
    (1 + t • M).det = (Matrix.det (1 + (X : ℝ[X]) • M.map C)).eval t := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, coe_evalRingHom,
      eval_add, eval_one, eval_mul, eval_X, eval_C]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.one_apply_ne h, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom,
      eval_add, eval_zero, eval_mul, eval_X, eval_C]

theorem natDegree_det_one_add_X_smul_le (M : Matrix n n ℝ) :
    (Matrix.det (1 + (X : ℝ[X]) • M.map C)).natDegree ≤ Fintype.card n := by
  have h := natDegree_det_X_add_C_le M 1
  rwa [Matrix.map_one C (map_zero C) (map_one C), add_comm] at h

/-- `det (1 + t • M)` as a finite sum of `detCoeff M k * t ^ k`. -/
theorem det_one_add_smul_eq_sum (M : Matrix n n ℝ) (t : ℝ) :
    (1 + t • M).det = ∑ k ∈ Finset.range (Fintype.card n + 1), detCoeff M k * t ^ k := by
  rw [det_one_add_smul_eq_eval,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_det_one_add_X_smul_le M))]
  rfl

/-- Each coefficient is a continuous function of the matrix (a sum of principal minors). -/
theorem continuous_detCoeff (k : ℕ) : Continuous fun M : Matrix n n ℝ => detCoeff M k := by
  have h : (fun M : Matrix n n ℝ => detCoeff M k) = fun M =>
      ∑ s ∈ Finset.univ.powersetCard k,
        (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
    funext M
    exact Matrix.coeff_det_one_add_X_smul_eq_sum_minors M k
  rw [h]
  exact continuous_finsetSum _ fun s _ => (continuous_id.matrix_submatrix _ _).matrix_det

/-- **B1.** For `M` continuous on a compact set `K` and `μ` finite on compacts, `t ↦ ∫_K det (1 + t • M x) dμ` is a
polynomial function of `t`. -/
theorem exists_polynomial_setIntegral_det {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] (μ : Measure α) [IsFiniteMeasureOnCompacts μ] {K : Set α}
    (hK : IsCompact K) {M : α → Matrix n n ℝ} (hM : ContinuousOn M K) :
    ∃ P : ℝ[X], ∀ t : ℝ, ∫ x in K, (1 + t • M x).det ∂μ = P.eval t := by
  refine ⟨∑ k ∈ Finset.range (Fintype.card n + 1), C (∫ x in K, detCoeff (M x) k ∂μ) * X ^ k,
    fun t => ?_⟩
  simp_rw [det_one_add_smul_eq_sum]
  rw [integral_finsetSum]
  · simp [eval_finsetSum, integral_mul_const]
  · intro k _
    exact (((continuous_detCoeff k).comp_continuousOn hM).integrableOn_compact hK).mul_const _

end ConformalDimension.Brouwer
