import ThickPoints.QeDefs
import ThickPoints.QeMotion
import ThickPoints.QaMain

/-!
# M8: the motion which restores the metric

`main_M8 : StM8`, with M1 from `ThickPoints.QaMain`. The coordinates `(u,t)` of `ℝ^(m+1)` are put into `exists_motion`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped ContDiff

namespace ThickPoints.Qe

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {m : ℕ}

theorem incl_castSucc (u : Space m) (k : Fin m) : incl m u k.castSucc = u k := by
  simp [incl]

theorem incl_last (u : Space m) : incl m u (Fin.last m) = 0 := by
  simp [incl]

theorem inner_incl (u : Space m) (y : Space (m + 1)) : ⟪incl m u, y⟫ = ⟪u, hor m y⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, incl_castSucc, incl_last]
  simp [hor]

theorem hor_incl (u : Space m) : hor m (incl m u) = u := by
  ext k; simp [hor, incl]

/-- `u ↦ (u,0)` as an isometry. -/
def inclI (m : ℕ) : Space m →ₗᵢ[ℝ] Space (m + 1) where
  toLinearMap := (incl m).toLinearMap
  norm_map' u := by
    have h : ⟪incl m u, incl m u⟫ = ⟪u, u⟫ := by rw [inner_incl, hor_incl]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem inclI_toCLM : (inclI m).toContinuousLinearMap = incl m := rfl

theorem inclI_apply (u : Space m) : inclI m u = incl m u := rfl

theorem adjoint_incl : ContinuousLinearMap.adjoint (incl m) = hor m := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [real_inner_comm, ← inner_incl, real_inner_comm]

theorem inner_eT (y : Space (m + 1)) : ⟪eT m, y⟫ = ver m y := by
  simp [eT, ver, EuclideanSpace.inner_single_left]

theorem splits_incl : Splits (inclI m) (eT m) := by
  refine ⟨by simp [eT], fun u => ?_, fun x => ?_⟩
  · rw [inner_eT, inclI_apply]; exact incl_last u
  · rw [inclI_toCLM, adjoint_incl, inner_eT, inclI_apply]
    ext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [incl_last, eT, ver]
    · simp [incl_castSucc, eT, hor, Fin.castSucc_ne_last]

/-- The two forms of `Δ` agree. -/
theorem delta_eq (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (u : Space m) :
    delta w τ γ κ u = blockDelta (inclI m) (eT m) w τ γ κ u := by
  have hee : ⟪eT m, eT m⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq]; simp [eT]
  have hei : ∀ v, ⟪eT m, incl m v⟫ = (0 : ℝ) := fun v => splits_incl.2.1 v
  have hve : ver m (eT m) = 1 := by rw [← inner_eT, hee]
  have hvi : ∀ v, ver m (incl m v) = 0 := fun v => by rw [← inner_eT, hei]
  have hre : ∀ y : Space (m + 1), ⟪y, eT m⟫ = ver m y := fun y => by
    rw [real_inner_comm, inner_eT]
  have hri : ∀ (y : Space (m + 1)) (v : Space m), ⟪y, incl m v⟫ = ⟪hor m y, v⟫ := fun y v => by
    rw [real_inner_comm, inner_incl, real_inner_comm]
  have hhe : hor m (eT m) = 0 := ext_inner_left ℝ fun v => by
    rw [← inner_incl, hre, hvi, inner_zero_right]
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  simp only [delta, blockDelta, tangential, inclI_toCLM, adjoint_incl, inclI_apply,
    _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.rankOne_apply, innerSL_apply_apply,
    inner_add_left, inner_sub_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_right, inner_incl, inner_eT, hor_incl, hve, hvi,
    map_add, map_sub, map_smul, conj_trivial, real_inner_self_eq_norm_sq, hre, hri, hhe, inner_zero_left]
  rw [real_inner_comm (hor m x) (γ u)]
  ring

/-- The corrugation M1 in the form used here. -/
theorem corr_of_StM1 (h : StM1) (hm : 1 ≤ m) : Corr (Space m) (4 * m) := by
  intro B ε hε
  obtain ⟨W, hW⟩ := h m hm B ε hε
  refine ⟨W, fun N hN hs hN1 hNB => ?_⟩
  obtain ⟨w, τ, hw, hτ, he⟩ := hW N hN
    (fun u => ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (hs u)).symm) hN1 hNB
  refine ⟨w, τ, hw.1, hτ.1, fun j hj u => ⟨hw.2 j hj u, hτ.2 j hj u⟩, fun u => ?_⟩
  refine le_of_eq_of_le (congrArg _ ?_) (he u)
  rw [tangential, InnerProductSpace.rankOne_def, ← ContinuousLinearMap.one_def]
  abel

/-- **M8, stronger form**: `G` differentiable is enough, `w` and `τ` are bounded up to order five,
and the error is `η²/16`. -/
theorem exists_motion_space (h : StM1) (m : ℕ) (hm : 1 ≤ m) : ∃ W : ℝ, ∀ (η : ℝ)
    (G : Space m → Space (m + 1) →L[ℝ] Space (m + 1)), 0 < η → η ≤ 1 → Differentiable ℝ G →
    (∀ u, ContinuousLinearMap.adjoint (G u) = G u) →
    (∀ u, ‖G u - (1 - 4 * m * η ^ 2 : ℝ) • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ η ^ 2) →
    (∀ u, ‖fderiv ℝ G u‖ ≤ η ^ 2) →
    ∃ (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ),
      CkBound 5 w (W * η) ∧ CkBound 5 τ (W * η ^ 2) ∧ CkBound 4 γ (W * η ^ 2) ∧
      CkBound 4 κ (W * η ^ 2) ∧ ∀ u, ‖G u - 1 + delta w τ γ κ u‖ ≤ η ^ 2 / 16 := by
  obtain ⟨W, hW⟩ := exists_motion (splits_incl (m := m)) (by positivity) (corr_of_StM1 h hm)
  refine ⟨W, fun η G hη hη1 hGd hGs hG hG' => ?_⟩
  obtain ⟨w, τ, γ, κ, h1, h2, h3, h4, h5⟩ := hW η G hη hη1 hGd
    (fun u => (ContinuousLinearMap.eq_adjoint_iff _ _).1 (hGs u).symm) hG hG'
  exact ⟨w, τ, γ, κ, h1, h2, h3, h4, fun u => by rw [delta_eq]; exact h5 u⟩

/-- **M8.** The motion which restores the metric, from the corrugation M1. -/
theorem main_M8_of (h : StM1) : StM8 := by
  intro m hm
  obtain ⟨W, hW⟩ := exists_motion_space h m hm
  refine ⟨W, fun η G hη hη1 hGd hGs hG hG' => ?_⟩
  obtain ⟨w, τ, γ, κ, h1, h2, h3, h4, h5⟩ :=
    hW η G hη hη1 (hGd.differentiable (by simp)) hGs hG hG'
  exact ⟨w, τ, γ, κ, ⟨⟨h1.1, fun j hj => h1.2 j (by omega)⟩, ⟨h2.1, fun j hj => h2.2 j (by omega)⟩,
    h3, h4⟩, fun u => (h5 u).trans (by nlinarith [sq_nonneg η])⟩

/-- M1 (`ThickPoints.Qa.main_M1`), in the words of this step. -/
theorem stM1 : StM1 := Qa.main_M1

/-- **M8.** The motion which restores the metric. -/
theorem main_M8 : StM8 := main_M8_of stM1

end ThickPoints.Qe
