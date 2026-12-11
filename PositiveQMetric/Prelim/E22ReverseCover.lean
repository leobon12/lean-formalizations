import PositiveQMetric.Prelim.E22ReverseGeometry

/-! Deterministic reverse LFPP chaining through consecutive copies. -/

set_option autoImplicit false
noncomputable section
open Set
open HigherDimLFPP
open scoped BigOperators

namespace PositiveQMetric

theorem e22_reverse_cover
    {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    {U : Set (Rd d)} {x y : Rd d} {R s S : ℝ}
    (hs : 0 < s) (hsep : s ≤ ‖y - x‖) (hsep' : ‖y - x‖ ≤ S)
    (hbound : ∀ z ∈ U, ‖z - x‖ ≤ R) (hlarge : R < (M : ℝ) * s)
    (hj : PcwJoined U x y) :
    ∃ (r : ℝ) (c : Fin M → Rd d) (O : Rd d ≃ₗᵢ[ℝ] Rd d),
      0 < r ∧ 1 / ((M : ℝ) * S) ≤ r ∧ r ≤ 1 / ((M : ℝ) * s) ∧
      ∀ (ξ : ℝ) (φ : Rd d → ℝ), Continuous φ →
        lfppDistance d ξ φ ≤
          r * ∑ i : Fin M, lfppDistOn ξ (fun w => φ (c i + r • O w)) U x y := by
  obtain ⟨O, r, hr, hrS, hrs, hleft, hright, hsub⟩ :=
    e22_reverse_similarity_copies hd hM hs hsep hsep' hbound hlarge
  let v : ℕ → Rd d := fun i => ((i : ℝ) / M) • e₁ d
  let c : ℕ → Rd d := fun i => v i - r • O x
  let T : ℕ → Rd d → Rd d := fun i w => c i + r • O w
  have hT (i : ℕ) (w : Rd d) : T i w = v i + r • O (w - x) := by
    dsimp [T, c]
    rw [map_sub, smul_sub]
    module
  have hTx (i : ℕ) : T i x = v i := by rw [hT]; simp
  have hTy (i : ℕ) : T i y = v (i + 1) := by
    rw [hT]
    simpa only [v, Nat.cast_add, Nat.cast_one] using hright i
  let Wi : ℕ → Set (Rd d) := fun i => if i < M then T i '' U else ∅
  have hWi (i : ℕ) : Wi i ⊆ cube d := by
    dsimp [Wi]
    split_ifs with hi
    · simpa only [hT, v] using hsub i hi
    · exact empty_subset _
  have hJ (i : ℕ) (hi : i < M) : PcwJoined (Wi i) (v i) (v (i + 1)) := by
    rw [show Wi i = T i '' U by simp only [Wi, hi, ite_true], ← hTx, ← hTy]
    obtain ⟨γ, hγ, hγU⟩ := hj
    exact ⟨fun t => T i (γ t), hγ.comp_contDiff (contDiff_simMap O (c i) r),
      fun t ht => ⟨γ t, hγU ht, rfl⟩⟩
  refine ⟨r, fun i => c i, O, hr, hrS, hrs, ?_⟩
  intro ξ φ hφ
  have hsum := lfppDistOn_le_sum (ζ := ξ) (V := cube d) hφ v Wi hWi M hJ
  have hv0 : v 0 = 0 := by simp [v]
  have hvM : v M = e₁ d := by simp [v, hM.ne']
  rw [hv0, hvM, ← Fin.sum_univ_eq_sum_range] at hsum
  rw [lfppDistance_eq_lfppDistOn]
  refine hsum.trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hcost := lfppDistOn_sim_image O (c i) hr ξ φ U x y
  have hWi' : Wi i = T i '' U := by simp only [Wi, i.isLt, ite_true]
  rw [hWi', ← hTx, ← hTy]
  exact hcost

end PositiveQMetric

#print axioms PositiveQMetric.e22_reverse_cover
