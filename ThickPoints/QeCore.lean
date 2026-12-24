import ThickPoints.QeMoll
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# M8, part 2: the motion which restores the metric, free of coordinates

`X = E ⊕ ℝ e` (`i : E → X` a linear isometry, `e` a unit vector orthogonal to its range).
`Corr E c` is the statement of the corrugation M1 on `E` with the target `c`;
`exists_motion` is M8 for `X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace ThickPoints.Qe

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- `Dτ + (Dτ)ᵀ + ∇w ∇wᵀ`, the change of the metric of the hypersurface to second order. -/
def tangential {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (w : E → ℝ) (τ : E → E) (u : E) : E →L[ℝ] E :=
  fderiv ℝ τ u + ContinuousLinearMap.adjoint (fderiv ℝ τ u)
    + InnerProductSpace.rankOne ℝ (gradient w u) (gradient w u)

/-- The corrugation theorem on `E` with the constant `c` (M1 is `Corr (Space m) (4 * m)`). -/
def Corr (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) : Prop :=
  ∀ (B : ℕ → ℝ) (ε : ℝ), 0 < ε → ∃ W : ℝ, ∀ N : E → (E →L[ℝ] E), ContDiff ℝ ∞ N →
    (∀ u x y, ⟪N u x, y⟫ = ⟪x, N u y⟫) → (∀ u, ‖N u‖ ≤ 1) →
    (∀ j, 1 ≤ j → ∀ u, ‖iteratedFDeriv ℝ j N u‖ ≤ B j) →
    ∃ (w : E → ℝ) (τ : E → E), ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ τ ∧
      (∀ j ≤ 5, ∀ u, ‖iteratedFDeriv ℝ j w u‖ ≤ W ∧ ‖iteratedFDeriv ℝ j τ u‖ ≤ W) ∧
      ∀ u, ‖tangential w τ u + N u - c • ContinuousLinearMap.id ℝ E‖ ≤ ε

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- `Δ(w,τ,γ,κ)`: the blocks `uu: Dτ + (Dτ)ᵀ + ∇w ∇wᵀ`, `ut: -γ`, `tt: 2κ + |∇w|²`. -/
def blockDelta (i : E →ₗᵢ[ℝ] X) (e : X) (w : E → ℝ) (τ γ : E → E) (κ : E → ℝ) (u : E) : X →L[ℝ] X :=
  i.toContinuousLinearMap ∘L tangential w τ u ∘L
      ContinuousLinearMap.adjoint i.toContinuousLinearMap
    - InnerProductSpace.rankOne ℝ (i (γ u)) e - InnerProductSpace.rankOne ℝ e (i (γ u))
    + (2 * κ u + ‖gradient w u‖ ^ 2) • InnerProductSpace.rankOne ℝ e e

omit [FiniteDimensional ℝ E] in
theorem norm_iteratedFDeriv_clm_le {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : V →L[ℝ] G) (hL : ‖L‖ ≤ 1) {f : E → V}
    (hf : ContDiff ℝ ∞ f) {j : ℕ} {u : E} {b : ℝ} (hb : ‖iteratedFDeriv ℝ j f u‖ ≤ b) :
    ‖iteratedFDeriv ℝ j (fun x => L (f x)) u‖ ≤ b := by
  refine (L.norm_iteratedFDeriv_comp_left (f := f) hf.contDiffAt (by exact_mod_cast le_top)).trans ?_
  calc ‖L‖ * _ ≤ 1 * ‖iteratedFDeriv ℝ j f u‖ := by gcongr
    _ ≤ b := by rwa [one_mul]

theorem inner_gradient (w : E → ℝ) (u v : E) : ⟪gradient w u, v⟫ = fderiv ℝ w u v := by
  simp [gradient]

theorem gradient_const_mul {w : E → ℝ} (hw : ContDiff ℝ ∞ w) (a : ℝ) (u : E) :
    gradient (fun x => a * w x) u = a • gradient w u := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, inner_smul_left, inner_gradient,
    fderiv_const_mul ((hw.differentiable (by simp)) u)]
  simp

theorem sq_norm_gradient (w : E → ℝ) (u : E) :
    ‖gradient w u‖ ^ 2 = ∑ k, fderiv ℝ w u (stdOrthonormalBasis ℝ E k) ^ 2 := by
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (gradient w u)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_gradient, Real.norm_eq_abs, sq_abs]

/-- `|∇w|²` is smooth, with bounded derivatives. -/
theorem sq_gradient_bound {w : E → ℝ} (hw : ContDiff ℝ ∞ w) {W : ℝ}
    (hW : ∀ j ≤ 5, ∀ u, ‖iteratedFDeriv ℝ j w u‖ ≤ W) :
    ContDiff ℝ ∞ (fun u => ‖gradient w u‖ ^ 2) ∧ ∀ j ≤ 4, ∀ u,
      ‖iteratedFDeriv ℝ j (fun u => ‖gradient w u‖ ^ 2) u‖
        ≤ Module.finrank ℝ E * (16 * W ^ 2) := by
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 (by norm_num) 0)
  have hd : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hk : ∀ k, ContDiff ℝ ∞ fun u => fderiv ℝ w u (stdOrthonormalBasis ℝ E k) :=
    fun k => hd.clm_apply contDiff_const
  have hkb : ∀ k, ∀ j ≤ 4, ∀ u,
      ‖iteratedFDeriv ℝ j (fun u => fderiv ℝ w u (stdOrthonormalBasis ℝ E k)) u‖ ≤ W := by
    intro k j hj u
    refine norm_iteratedFDeriv_clm_le
      (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E k)) ?_ hd ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      rw [ContinuousLinearMap.apply_apply, one_mul]
      simpa using T.le_opNorm (stdOrthonormalBasis ℝ E k)
    · rw [norm_iteratedFDeriv_fderiv]; exact hW (j + 1) (by omega) u
  have hfun : (fun u => ‖gradient w u‖ ^ 2)
      = fun u => ∑ k, fderiv ℝ w u (stdOrthonormalBasis ℝ E k) *
          fderiv ℝ w u (stdOrthonormalBasis ℝ E k) :=
    funext fun u => by rw [sq_norm_gradient]; simp only [sq]
  rw [hfun]
  refine ⟨ContDiff.sum fun k _ => (hk k).mul (hk k), fun j hj u => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun k _ =>
    (((hk k).mul (hk k)).of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _k : Fin (Module.finrank ℝ E), 16 * W ^ 2 := Finset.sum_le_sum fun k _ => ?_
    _ = _ := by simp
  refine (norm_iteratedFDeriv_mul_le (hk k) (hk k) u (n := j) (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * W * W :=
        Finset.sum_le_sum fun l hl => by
          have := Finset.mem_range.1 hl
          gcongr
          · exact hkb k l (by omega) u
          · exact hkb k (j - l) (by omega) u
    _ = 2 ^ j * W ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have := Nat.sum_range_choose j
        rw [← Nat.cast_sum, this]; push_cast; ring
    _ ≤ 16 * W ^ 2 := by
        gcongr
        calc (2 : ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
          _ = 16 := by norm_num

/-- The splitting of a vector. -/
def Splits (i : E →ₗᵢ[ℝ] X) (e : X) : Prop :=
  ‖e‖ = 1 ∧ (∀ u, ⟪e, i u⟫ = 0) ∧
    ∀ x, x = i (ContinuousLinearMap.adjoint i.toContinuousLinearMap x) + ⟪e, x⟫ • e

/-- **The algebra of the blocks.** -/
theorem block_identity {i : E →ₗᵢ[ℝ] X} {e : X} (hs : Splits i e) (c η : ℝ)
    (G M : X →L[ℝ] X) (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (w ŵ : E → ℝ) (τ τ' γ : E → E) (κ : E → ℝ)
    (u : E) (ht : tangential w τ u = η ^ 2 • tangential ŵ τ' u)
    (hγ : γ u = η ^ 2 • ContinuousLinearMap.adjoint i.toContinuousLinearMap (M e))
    (hκ : 2 * κ u + ‖gradient w u‖ ^ 2 = η ^ 2 * (c - ⟪e, M e⟫)) :
    G - ContinuousLinearMap.id ℝ X + blockDelta i e w τ γ κ u =
      (G - ContinuousLinearMap.id ℝ X + (c * η ^ 2) • ContinuousLinearMap.id ℝ X - η ^ 2 • M)
      + η ^ 2 • (i.toContinuousLinearMap ∘L
          (tangential ŵ τ' u + ContinuousLinearMap.adjoint i.toContinuousLinearMap ∘L M ∘L
            i.toContinuousLinearMap - c • ContinuousLinearMap.id ℝ E) ∘L
          ContinuousLinearMap.adjoint i.toContinuousLinearMap) := by
  obtain ⟨he, hie, hx⟩ := hs
  set P := ContinuousLinearMap.adjoint i.toContinuousLinearMap with hP
  ext x
  have h1 := hx x
  have h2 := hx (M e)
  have h3 := hx (M (i (P x)))
  have h4 : ⟪e, M (i (P x))⟫ = ⟪P (M e), P x⟫ := by
    rw [← hM, hP, ContinuousLinearMap.adjoint_inner_left]; rfl
  have h6 : ⟪i (P (M e)), x⟫ = ⟪P (M e), P x⟫ := by
    rw [hP, ContinuousLinearMap.adjoint_inner_right]; rfl
  have h5 : M x = i (P (M (i (P x)))) + ⟪P (M e), P x⟫ • e
      + ⟪e, x⟫ • (i (P (M e)) + ⟪e, M e⟫ • e) := by
    have h9 := congrArg M h1
    rw [map_add, map_smul, h3, h4] at h9
    exact h9.trans (congrArg (fun y => i (P (M (i (P x)))) + ⟪P (M e), P x⟫ • e + ⟪e, x⟫ • y) h2)
  have h7 : c • x = i (c • P x) + (c * ⟪e, x⟫) • e := by
    conv_lhs => rw [h1]
    rw [smul_add, smul_smul, map_smul]
  simp only [blockDelta, ht, hκ, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, h6, LinearIsometry.coe_toContinuousLinearMap, map_add,
    map_sub, map_smul, hγ, h5]
  have h8 : (c * η ^ 2) • x = η ^ 2 • (c • i (P x) + (c * ⟪e, x⟫) • e) := by
    rw [mul_comm c, mul_smul, h7, map_smul]
  rw [h8]
  module

end ThickPoints.Qe
