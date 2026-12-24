import ThickPoints.QaBound
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Step M1: a symmetric operator `4m - T`, `‖T‖ ≤ 1`, is a sum of `(1 ∓ T_{jk}/4) v vᵀ`, `v = e_j ± e_k`, over all ordered pairs `(j,k)`; the coefficients are at least `3/4`. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace

namespace ThickPoints.Qa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- `±1`. -/
def sg (s : Bool) : ℝ := if s then 1 else -1

/-- The directions `e_j ± e_k`. -/
def dir (e : OrthonormalBasis (Fin m) ℝ E) (k : (Fin m × Fin m) × Bool) : E := e k.1.1 + sg k.2 • e k.1.2

/-- The coefficients `1 ∓ T_{jk}/4`. -/
def coef (e : OrthonormalBasis (Fin m) ℝ E) (k : (Fin m × Fin m) × Bool) (T : E →L[ℝ] E) : ℝ := 1 - sg k.2 * ⟪e k.1.1, T (e k.1.2)⟫ / 4

theorem coef_mem (e : OrthonormalBasis (Fin m) ℝ E) (k : (Fin m × Fin m) × Bool) {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) : coef e k T ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  have h : |⟪e k.1.1, T (e k.1.2)⟫| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := T.le_opNorm (e k.1.2)
    simp only [e.norm_eq_one, mul_one, one_mul] at this ⊢
    exact this.trans hT
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold coef sg
  constructor <;> split_ifs <;> linarith

theorem sum_inner_apply (e : OrthonormalBasis (Fin m) ℝ E) (T : E →L[ℝ] E) (a b : E) : ∑ j, ∑ k, ⟪e j, T (e k)⟫ * (⟪e j, a⟫ * ⟪e k, b⟫) = ⟪a, T b⟫ := by
  have h : ∀ j, ∑ k, ⟪e j, T (e k)⟫ * (⟪e j, a⟫ * ⟪e k, b⟫) = ⟪a, e j⟫ * ⟪e j, T b⟫ := fun j => by
    conv_rhs => rw [← e.sum_repr' b]
    rw [map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_right, real_inner_comm (e j) a]
    ring
  simp_rw [h]
  exact e.sum_inner_mul_inner a (T b)

theorem sum_coef (e : OrthonormalBasis (Fin m) ℝ E) (T : E →L[ℝ] E) (hT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (a b : E) :
    ∑ k, coef e k T * (⟪dir e k, a⟫ * ⟪dir e k, b⟫) = 4 * m * ⟪a, b⟫ - ⟪T a, b⟫ := by
  have h1 : ∀ j k, ∑ s, coef e ((j, k), s) T * (⟪dir e ((j, k), s), a⟫ * ⟪dir e ((j, k), s), b⟫) =
      2 * (⟪a, e j⟫ * ⟪e j, b⟫) + 2 * (⟪a, e k⟫ * ⟪e k, b⟫)
        - (⟪e j, T (e k)⟫ * (⟪e j, a⟫ * ⟪e k, b⟫) + ⟪e j, T (e k)⟫ * (⟪e j, b⟫ * ⟪e k, a⟫)) / 2 := fun j k => by
    simp only [Fintype.sum_bool, coef, dir, sg, ite_true, inner_add_left, real_inner_smul_left, real_inner_comm _ a, Bool.false_eq_true, ite_false]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, sum_inner_apply, ← Finset.mul_sum, e.sum_inner_mul_inner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j, ⟪a, e j⟫ * ((m : ℝ) * ⟪e j, b⟫) = m * ⟪a, b⟫ := by simp_rw [mul_left_comm _ (m : ℝ), ← Finset.mul_sum, e.sum_inner_mul_inner]
  rw [h2, real_inner_comm (T a) b, hT a b]
  ring

end ThickPoints.Qa
