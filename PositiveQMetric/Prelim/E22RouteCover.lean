import PositiveQMetric.Prelim.E22ShortStep

/-! A uniform finite cover of a chain of short buffered increments. -/

set_option autoImplicit false
noncomputable section
open Set
open HigherDimLFPP
open scoped BigOperators

namespace PositiveQMetric

theorem e22_short_chain_cover
    {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    (v : ℕ → Rd d) {U : Set (Rd d)} {r δ : ℝ}
    (hr : 0 < r) (hclear : (1 + 2 * Real.sqrt (d : ℝ)) * r < δ)
    (hstep : ∀ i < N, ‖v (i + 1) - v i‖ ≤ 2 * r)
    (hball : ∀ i < N, Metric.ball (v i) δ ⊆ U) :
    ∃ (c : Fin N × Fin 2 → Rd d)
      (O : Fin N × Fin 2 → Rd d ≃ₗᵢ[ℝ] Rd d),
      PcwJoined U (v 0) (v N) ∧
      ∀ (ξ : ℝ) (φ : Rd d → ℝ), Continuous φ →
        lfppDistOn ξ φ U (v 0) (v N) ≤
          r * ∑ j : Fin N × Fin 2,
            lfppDistance d ξ (fun w => φ (c j + r • O j w)) := by
  classical
  have hex (i : Fin N) := e22_short_step_cost hd hr (hstep i i.isLt) hclear (hball i i.isLt)
  choose z O₀ O₁ hJ hcost using hex
  let c : Fin N × Fin 2 → Rd d := fun j => if j.2 = 0 then v j.1 else z j.1
  let O : Fin N × Fin 2 → Rd d ≃ₗᵢ[ℝ] Rd d := fun j => if j.2 = 0 then O₀ j.1 else O₁ j.1
  have hJall (i : ℕ) (hi : i < N) : PcwJoined U (v i) (v (i + 1)) := hJ ⟨i, hi⟩
  have hstart : v 0 ∈ U := (hJall 0 hN).mem_left
  have hJoined : ∀ n ≤ N, PcwJoined U (v 0) (v n) := by
    intro n hn
    induction n with
    | zero => exact PcwJoined.refl hstart
    | succ n ih => exact (ih (by omega)).trans (hJall n (by omega))
  refine ⟨c, O, hJoined N le_rfl, ?_⟩
  intro ξ φ hφ
  have hsum := lfppDistOn_le_sum (ζ := ξ) (V := U) hφ v (fun _ => U)
    (fun _ => Subset.rfl) N hJall
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  calc
    _ ≤ ∑ i : Fin N, lfppDistOn ξ φ U (v i) (v (i + 1)) := hsum
    _ ≤ ∑ i : Fin N,
        (r * lfppDistance d ξ (fun w => φ (v i + r • O₀ i w)) +
          r * lfppDistance d ξ (fun w => φ (z i + r • O₁ i w))) :=
      Finset.sum_le_sum fun i _ => hcost i ξ φ hφ
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.sum_univ_two, c, O, mul_add]

end PositiveQMetric

#print axioms PositiveQMetric.e22_short_chain_cover
