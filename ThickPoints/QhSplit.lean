import ThickPoints.QhDefs

/-! # M7, part 3: the splitting `ℝ^(m+1) = ℝ^m ⊕ ℝ`, the bilinear map `(X, Y) ↦ Xᵀ Y`, and its algebra -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
open Set PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qh

/-- `E = U ⊕ ℝ n`, orthogonal, with the projections `q`, `t`. -/
structure Split {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : U →L[ℝ] E) (q : E →L[ℝ] U) (t : E →L[ℝ] ℝ) (n : E) : Prop where
  q_i : ∀ u, q (i u) = u
  t_i : ∀ u, t (i u) = 0
  q_n : q n = 0
  t_n : t n = 1
  dec : ∀ x, i (q x) + t x • n = x
  norm_i : ‖i‖ ≤ 1
  norm_q : ‖q‖ ≤ 1
  norm_t : ‖t‖ ≤ 1
  norm_n : ‖n‖ ≤ 1
  inner_i : ∀ u x, ⟪i u, x⟫ = ⟪u, q x⟫
  inner_n : ∀ x, ⟪n, x⟫ = t x

theorem split_std (m : ℕ) : Split (incl m) (hor m) (ver m) (eT m) := by
  have hq : ∀ u, hor m (incl m u) = u := fun u => by ext i; simp [hor, incl]
  have ht : ∀ u, ver m (incl m u) = 0 := fun u => by simp [ver, incl]
  have hin : ∀ (u : Space m) (x : Space (m + 1)), ⟪incl m u, x⟫ = ⟪u, hor m x⟫ := fun u x => by
    simp [hor, incl, PiLp.inner_apply, Fin.sum_univ_castSucc]
  have hsq : ∀ x : Space (m + 1), ‖x‖ ^ 2 = ‖hor m x‖ ^ 2 + ver m x ^ 2 := fun x => by
    simp [hor, ver, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  refine ⟨hq, ht, ?_, ?_, fun x => ?_, ?_, ?_, ?_, ?_, hin, fun x => ?_⟩
  · ext i; simp [hor, eT, (Fin.castSucc_lt_last i).ne]
  · simp [ver, eT]
  · ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hor, incl, ver, eT]
    · simp [hor, incl, ver, eT, (Fin.castSucc_lt_last j).ne]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    have := hsq (incl m u); rw [hq, ht] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by simp [this])
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by rw [one_mul, hsq x]; nlinarith [sq_nonneg (ver m x)])
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by
      rw [one_mul, hsq x, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖hor m x‖])
  · simp [eT]
  · simp [ver, eT, EuclideanSpace.inner_single_left]

/-! ### `(X, Y) ↦ Xᵀ Y` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "adj" => ContinuousLinearMap.adjoint

variable (E) in
/-- `(X, Y) ↦ Xᵀ Y`. -/
def tr : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun X Y : E →L[ℝ] E => (adj X).comp Y)
      (fun X X' Y => by simp [ContinuousLinearMap.add_comp])
      (fun c X Y => by simp [ContinuousLinearMap.smul_comp])
      (fun X Y Y' => by simp [ContinuousLinearMap.comp_add])
      (fun c X Y => by simp [ContinuousLinearMap.comp_smul]))
    1 fun X Y => by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])

@[simp] theorem tr_apply (X Y : E →L[ℝ] E) : tr E X Y = (adj X).comp Y := rfl

theorem norm_tr_le : ‖tr E‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

theorem norm_adj_comp_le (X Y : E →L[ℝ] E) : ‖(adj X).comp Y‖ ≤ ‖X‖ * ‖Y‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])

/-- The algebra of (b): `L = 1 + A + B` with `A` antisymmetric. -/
theorem metric_algebra (A B P G : E →L[ℝ] E) (hA : A + adj A = 0) {a b y c p : ℝ} (hAa : ‖A‖ ≤ a) (hBb : ‖B‖ ≤ b) (hY : ‖A + B‖ ≤ y) (hy : y ≤ 1)
    (hP : ‖P - G‖ ≤ p) (hG : ‖G - 1‖ ≤ c) :
    ‖(adj (1 + (A + B))).comp (P.comp (1 + (A + B))) - G - (B + adj B + (adj A).comp A)‖ ≤ 2 * a * b + b ^ 2 + 3 * y * (c + p) + p := by
  have ha := (norm_nonneg _).trans hAa
  have hb := (norm_nonneg _).trans hBb
  have hy0 := (norm_nonneg _).trans hY
  have hadj1 : adj (1 : E →L[ℝ] E) = 1 := ContinuousLinearMap.adjoint_id
  set Y := A + B with hYd
  set Q := P - 1 with hQ
  have hQn : ‖Q‖ ≤ c + p := by
    have : Q = (G - 1) + (P - G) := by rw [hQ]; abel
    rw [this]; exact (norm_add_le _ _).trans (add_le_add hG hP)
  have hA' : adj A = -A := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hA
  have key : (adj (1 + Y)).comp (P.comp (1 + Y)) - G - (B + adj B + (adj A).comp A) =
      ((adj A).comp B + (adj B).comp A + (adj B).comp B) + ((adj Y).comp Q + (adj (adj Q)).comp Y + (adj Y).comp (Q.comp Y)) + (P - G) := by
    have hPQ : P = 1 + Q := by rw [hQ]; abel
    rw [ContinuousLinearMap.adjoint_adjoint, map_add, hadj1, hPQ, hYd, map_add, hA']
    ext v
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_add,
      one_apply_eq_self, map_neg]
    abel
  rw [key]
  have n1 : ‖(adj A).comp B‖ ≤ a * b := (norm_adj_comp_le _ _).trans (by gcongr)
  have n2 : ‖(adj B).comp A‖ ≤ b * a := (norm_adj_comp_le _ _).trans (by gcongr)
  have n3 : ‖(adj B).comp B‖ ≤ b * b := (norm_adj_comp_le _ _).trans (by gcongr)
  have hq0 := (norm_nonneg _).trans hQn
  have n4 : ‖(adj Y).comp Q‖ ≤ y * (c + p) := (norm_adj_comp_le _ _).trans (by gcongr)
  have n5 : ‖(adj (adj Q)).comp Y‖ ≤ y * (c + p) := (norm_adj_comp_le _ _).trans (by rw [LinearIsometryEquiv.norm_map, mul_comm]; gcongr)
  have n6 : ‖(adj Y).comp (Q.comp Y)‖ ≤ y * (c + p) := by
    refine (norm_adj_comp_le _ _).trans (mul_le_mul hY ?_ (norm_nonneg _) hy0)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖Q‖ * ‖Y‖ ≤ (c + p) * 1 := mul_le_mul hQn (hY.trans hy) (norm_nonneg _) hq0
      _ = c + p := mul_one _
  refine (norm_add₃_le).trans ?_
  have h1 : ‖(adj A).comp B + (adj B).comp A + (adj B).comp B‖ ≤ a * b + b * a + b * b := (norm_add₃_le).trans (by gcongr)
  have h2 : ‖(adj Y).comp Q + (adj (adj Q)).comp Y + (adj Y).comp (Q.comp Y)‖ ≤ y * (c + p) + y * (c + p) + y * (c + p) := (norm_add₃_le).trans (by gcongr)
  linarith

/-- The algebra for the derivative of the metric. -/
theorem metric_expand (A B P : E →L[ℝ] E) (hA : A + adj A = 0) :
    (adj (1 + (A + B))).comp (P.comp (1 + (A + B))) =
      1 + (B + adj B) + (adj (A + B)).comp (A + B) + (P - 1) + (adj (A + B)).comp (P - 1) + (P - 1).comp (A + B) + (adj (A + B)).comp ((P - 1).comp (A + B)) := by
  have hadj1 : adj (1 : E →L[ℝ] E) = 1 := ContinuousLinearMap.adjoint_id
  have hA' : adj A = -A := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hA
  rw [map_add, hadj1, map_add, hA']
  ext v
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_add,
    one_apply_eq_self, map_neg, map_sub]
  abel

end ThickPoints.Qh
