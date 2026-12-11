import PositiveQMetric.Prelim.E22RouteCover
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Uniform reference-copy cover of a buffered polygonal route. -/

set_option autoImplicit false
noncomputable section
open Set
open HigherDimLFPP
open scoped BigOperators

namespace PositiveQMetric

theorem e22_polygonal_cover
    {d N L : ℕ} (hd : 2 ≤ d) (hN : 0 < N) (hL : 0 < L)
    (v : ℕ → Rd d) {U : Set (Rd d)} {r δ : ℝ}
    (hr : 0 < r) (hclear : (1 + 2 * Real.sqrt (d : ℝ)) * r < δ)
    (hstep : ∀ i < N, ‖v (i + 1) - v i‖ ≤ 2 * r * L)
    (hbuffer : ∀ i < N, ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.ball (AffineMap.lineMap (v i) (v (i + 1)) t) δ ⊆ U) :
    ∃ (c : Fin N × (Fin L × Fin 2) → Rd d)
      (O : Fin N × (Fin L × Fin 2) → Rd d ≃ₗᵢ[ℝ] Rd d),
      PcwJoined U (v 0) (v N) ∧
      ∀ (ξ : ℝ) (φ : Rd d → ℝ), Continuous φ →
        lfppDistOn ξ φ U (v 0) (v N) ≤
          r * ∑ j : Fin N × (Fin L × Fin 2),
            lfppDistance d ξ (fun w => φ (c j + r • O j w)) := by
  classical
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  let w : Fin N → ℕ → Rd d := fun i j => AffineMap.lineMap (v i) (v (i + 1)) ((j : ℝ) / L)
  have hw0 (i : Fin N) : w i 0 = v i := by simp [w]
  have hwL (i : Fin N) : w i L = v (i + 1) := by simp [w, hL.ne']
  have hshort (i : Fin N) (j : ℕ) (_hj : j < L) : ‖w i (j + 1) - w i j‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    change dist (AffineMap.lineMap _ _ _) (AffineMap.lineMap _ _ _) ≤ _
    rw [dist_lineMap_lineMap, Real.dist_eq]
    have heq : ((j + 1 : ℕ) : ℝ) / L - (j : ℝ) / L = 1 / L := by push_cast; ring
    rw [heq, abs_of_pos (one_div_pos.mpr hLr), dist_eq_norm']
    have hbound := hstep i i.isLt
    calc
      _ ≤ (1 / (L : ℝ)) * (2 * r * L) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 2 * r := by field_simp
  have hballs (i : Fin N) (j : ℕ) (hj : j < L) : Metric.ball (w i j) δ ⊆ U := by
    apply hbuffer i i.isLt ((j : ℝ) / L)
    constructor
    · positivity
    · rw [div_le_one hLr]
      exact_mod_cast hj.le
  have hex (i : Fin N) := e22_short_chain_cover hd hL (w i) hr hclear (hshort i) (hballs i)
  choose c O hJ hcost using hex
  have hJall (i : ℕ) (hi : i < N) : PcwJoined U (v i) (v (i + 1)) := by
    simpa only [hw0, hwL] using hJ ⟨i, hi⟩
  have hstart : v 0 ∈ U := (hJall 0 hN).mem_left
  have hJoined : ∀ n ≤ N, PcwJoined U (v 0) (v n) := by
    intro n hn
    induction n with
    | zero => exact PcwJoined.refl hstart
    | succ n ih => exact (ih (by omega)).trans (hJall n (by omega))
  refine ⟨fun j => c j.1 j.2, fun j => O j.1 j.2, hJoined N le_rfl, ?_⟩
  intro ξ φ hφ
  have hsum := lfppDistOn_le_sum (ζ := ξ) (V := U) hφ v (fun _ => U)
    (fun _ => Subset.rfl) N hJall
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  calc
    _ ≤ ∑ i : Fin N, lfppDistOn ξ φ U (v i) (v (i + 1)) := hsum
    _ ≤ ∑ i : Fin N, r * ∑ j : Fin L × Fin 2,
        lfppDistance d ξ (fun u => φ (c i j + r • O i j u)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hw0, hwL] using hcost i ξ φ hφ
    _ = _ := by rw [Fintype.sum_prod_type, Finset.mul_sum]

end PositiveQMetric

#print axioms PositiveQMetric.e22_polygonal_cover
