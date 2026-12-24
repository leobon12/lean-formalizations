import ThickPoints.QaDefs
import ThickPoints.QaStep
import ThickPoints.QaDecomp

/-! Step M1: the corrugation theorem, on every finite-dimensional Euclidean space and with bounds for the derivatives of all orders; then the statement of `QaDefs.lean`. -/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric
open scoped ContDiff RealInnerProductSpace Gradient

namespace ThickPoints.Qa

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

theorem inner_form (w : E → ℝ) (τ : E → E) (u a b : E) :
    ⟪(InnerProductSpace.rankOne ℝ (∇ w u) (∇ w u) + fderiv ℝ τ u + ContinuousLinearMap.adjoint (fderiv ℝ τ u)) a, b⟫ = qf w τ u a b := by
  have h : ∀ a, ⟪∇ w u, a⟫ = fderiv ℝ w u a := inner_grad w u
  simp only [_root_.add_apply, inner_add_left, InnerProductSpace.rankOne_apply, real_inner_smul_left, h, ContinuousLinearMap.adjoint_inner_left, qf,
    real_inner_comm a (fderiv ℝ τ u b)]

/-- **M1, stronger form**: on every Euclidean space with an orthonormal basis of `m` vectors (`m = 0` allowed), with one bound `W j` for each order `j`; the bounds are chosen before `N`. -/
theorem corrugation (e : OrthonormalBasis (Fin m) ℝ E) (B : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ W : ℕ → ℝ, ∀ N : E → E →L[ℝ] E,
    ContDiff ℝ ∞ N → (∀ u x y, ⟪N u x, y⟫ = ⟪x, N u y⟫) → (∀ u, ‖N u‖ ≤ 1) → (∀ j, 1 ≤ j → ∀ u, ‖iteratedFDeriv ℝ j N u‖ ≤ B j) →
    ∃ (w : E → ℝ) (τ : E → E), ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ τ ∧
      (∀ j u, ‖iteratedFDeriv ℝ j w u‖ ≤ W j ∧ ‖iteratedFDeriv ℝ j τ u‖ ≤ W j) ∧
      ∀ u, ‖InnerProductSpace.rankOne ℝ (∇ w u) (∇ w u) + fderiv ℝ τ u + ContinuousLinearMap.adjoint (fderiv ℝ τ u) + N u
        - (4 * m : ℝ) • ContinuousLinearMap.id ℝ E‖ ≤ ε := by
  let I := {N : E → E →L[ℝ] E // ContDiff ℝ ∞ N ∧ (∀ u x y, ⟪N u x, y⟫ = ⟪x, N u y⟫) ∧ (∀ u, ‖N u‖ ≤ 1) ∧ ∀ j, 1 ≤ j → ∀ u, ‖iteratedFDeriv ℝ j N u‖ ≤ B j}
  have hN : UB (fun i : I => i.1) := by
    refine ⟨fun i => i.2.1, fun j => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1, fun i x => by simpa using i.2.2.2.1 x⟩
    · exact ⟨B j, fun i x => i.2.2.2.2 j hj x⟩
  have hc : ∀ k, UB (fun (i : I) x => 2 * coef e k (i.1 x)) := fun k => by
    let L : (E →L[ℝ] E) →L[ℝ] ℝ := (-(sg k.2 / 2)) • (innerSL ℝ (e k.1.1) ∘L ContinuousLinearMap.apply ℝ E (e k.1.2))
    have := (UB.const (2 : ℝ)).add (hN.clm L)
    convert this using 3 with i x
    simp [L, coef]
    ring
  have hr : ∀ k (i : I) x, 2 * coef e k (i.1 x) ∈ Icc (3 / 2 : ℝ) (5 / 2) := fun k i x => by
    obtain ⟨h1, h2⟩ := coef_mem e k (i.2.2.2.1 x)
    constructor <;> linarith
  obtain ⟨w, τ, hw, hτ, h⟩ := exists_sum Finset.univ (dir e) (fun k => (hc k).sqrt (by norm_num) (hr k)) hε
  choose W₁ hW₁ using hw.bdd
  choose W₂ hW₂ using hτ.bdd
  refine ⟨fun j => max (W₁ j) (W₂ j), fun N h1 h2 h3 h4 => ?_⟩
  let i : I := ⟨N, h1, h2, h3, h4⟩
  refine ⟨w i, τ i, hw.smooth i, hτ.smooth i, fun j u => ⟨(hW₁ j i u).trans (le_max_left _ _), (hW₂ j i u).trans (le_max_right _ _)⟩, fun u => ?_⟩
  set T := InnerProductSpace.rankOne ℝ (∇ (w i) u) (∇ (w i) u) + fderiv ℝ (τ i) u + ContinuousLinearMap.adjoint (fderiv ℝ (τ i) u) + N u
        - (4 * m : ℝ) • ContinuousLinearMap.id ℝ E
  have key : ∀ a b, |⟪T a, b⟫| ≤ ε * (‖a‖ * ‖b‖) := fun a b => by
    have h5 := h i u a b
    have h6 : ∀ k, √(2 * coef e k (i.1 u)) ^ 2 / 2 = coef e k (N u) := fun k => by
      rw [Real.sq_sqrt (by linarith [(hr k i u).1])]
      ring
    simp_rw [h6, sum_coef e (N u) (h2 u) a b] at h5
    have h7 : ⟪T a, b⟫ = qf (w i) (τ i) u a b - (4 * m * ⟪a, b⟫ - ⟪N u a, b⟫) := by
      rw [← inner_form]
      simp only [T, _root_.sub_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
      ring
    rwa [h7]
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun a => ?_
  rcases (norm_nonneg (T a)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h8 := key a (T a)
    rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (by positivity), ← mul_assoc] at h8
    exact le_of_mul_le_mul_right h8 h0

/-- The same with one bound `W` for the orders `≤ 5` and the summands in the order `Dτ + (Dτ)ᵀ + ∇w ∇wᵀ`; this is `Corr E (4 * m)` in the words of step M8 (`ThickPoints.Qe.Corr`). -/
theorem corrugation_five (e : OrthonormalBasis (Fin m) ℝ E) (B : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) : ∃ W : ℝ, ∀ N : E → E →L[ℝ] E,
    ContDiff ℝ ∞ N → (∀ u x y, ⟪N u x, y⟫ = ⟪x, N u y⟫) → (∀ u, ‖N u‖ ≤ 1) → (∀ j, 1 ≤ j → ∀ u, ‖iteratedFDeriv ℝ j N u‖ ≤ B j) →
    ∃ (w : E → ℝ) (τ : E → E), ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ τ ∧
      (∀ j ≤ 5, ∀ u, ‖iteratedFDeriv ℝ j w u‖ ≤ W ∧ ‖iteratedFDeriv ℝ j τ u‖ ≤ W) ∧
      ∀ u, ‖fderiv ℝ τ u + ContinuousLinearMap.adjoint (fderiv ℝ τ u) + InnerProductSpace.rankOne ℝ (∇ w u) (∇ w u) + N u
        - (4 * m : ℝ) • ContinuousLinearMap.id ℝ E‖ ≤ ε := by
  obtain ⟨W, hW⟩ := corrugation e B hε
  refine ⟨∑ j ∈ Finset.range 6, |W j|, fun N h1 h2 h3 h4 => ?_⟩
  obtain ⟨w, τ, hw, hτ, hb, h⟩ := hW N h1 h2 h3 h4
  have hs : ∀ j ≤ 5, W j ≤ ∑ j ∈ Finset.range 6, |W j| := fun j hj =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |W j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  exact ⟨w, τ, hw, hτ, fun j hj u => ⟨(hb j u).1.trans (hs j hj), (hb j u).2.trans (hs j hj)⟩, fun u => by
    rw [add_comm (_ + _) (InnerProductSpace.rankOne ℝ _ _), ← add_assoc]
    exact h u⟩

end general

/-- **M1**, the statement of `QaDefs.lean`. -/
theorem main_M1 : StM1 := by
  intro m _ B ε hε
  obtain ⟨W, hW⟩ := corrugation_five (EuclideanSpace.basisFun (Fin m) ℝ) B ε hε
  refine ⟨W, fun N h1 h2 h3 h4 => ?_⟩
  obtain ⟨w, τ, hw, hτ, hb, h⟩ := hW N h1 (fun u x y => by rw [← ContinuousLinearMap.adjoint_inner_right, h2 u]) h3 h4
  refine ⟨w, τ, ⟨hw, fun j hj u => (hb j hj u).1⟩, ⟨hτ, fun j hj u => (hb j hj u).2⟩, fun u => ?_⟩
  have := h u
  rwa [add_comm (_ + _) (InnerProductSpace.rankOne ℝ _ _), ← add_assoc] at this

end ThickPoints.Qa
