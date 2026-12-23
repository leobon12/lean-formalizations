import NonposCharge.Proofs.S11CntW
import NonposCharge.Proofs.S11CntK

/-!
# Proposition 11.17 (`prop:count`), Step 3: a good sub-label at every time
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Ext

variable {d : ℕ}

/-- The conclusion of Lemma 11.7 for `Λ`. -/
def ResL (d : ℕ) (ξ q : ℝ) (L : ℕ) (As b₁ : ℝ) : Prop :=
  ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
      IsLocallyRegular D → IsLocallyRegular E → Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
      ∀ (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ), NonposCharge.IsBump f → IsAdmissible ξ f X P T →
      ∀ τm τp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm → IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp →
      ∃ σm ∈ Icc 0 τm, ∃ σp ∈ Icc τp T, P σm ∈ cbox 0 8 \ obox 0 7 ∧ P σp ∈ cbox 0 8 \ obox 0 7 ∧
        intDist E (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc τp σp ∧ P s ∈ cbox 0 7 \ obox 0 6.5}

/-- The exponents `k` with `u = 2^{-k}`. -/
def 𝒬s (γ θ b₂ Ac : ℝ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌈1 + Ac + 5 * γ⌉₊ * m + 1)).filter fun q => 1 / 2 * Ac⁻¹ * (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ (2 : ℝ) ^ (-(q : ℝ)) ∧ (2 : ℝ) ^ (-(q : ℝ)) ≤ b₂⁻¹ * (2 : ℝ) ^ (-(θ * m))

theorem exists_q {γ θ b₂ Ac s T : ℝ} {m : ℕ} (hγ : 0 ≤ γ) (hAc : 1 ≤ Ac) (hb₂ : b₂ ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hm : 1 ≤ m) (hsm : b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) ≤ 1) (h1 : b₂ * s ≤ T) (h2 : T ≤ Ac * s)
    (h3 : T ≤ (2 : ℝ) ^ (-(θ * m))) (h4 : (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ T) : ∃ q ∈ 𝒬s γ θ b₂ Ac m, (2 : ℝ) ^ (-(q : ℝ)) ≤ s ∧ s ≤ 2 * (2 : ℝ) ^ (-(q : ℝ)) := by
  classical
  have hAc0 : 0 < Ac := by linarith
  have h5 : s ≤ b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) := by rw [inv_mul_eq_div, le_div_iff₀ hb₂.1]; linarith
  have h6 : Ac⁻¹ * (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ s := by rw [inv_mul_eq_div, div_le_iff₀ hAc0]; linarith
  obtain ⟨n, h7, h8⟩ := exists_nat_pow_near_of_lt_one hs (h5.trans hsm) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have e : ∀ k : ℕ, (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := fun k => by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  have h9 : s ≤ 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) := by rw [← e, pow_succ]; linarith
  rw [e] at h7
  refine ⟨n + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_), by linarith, h7.le.trans h5⟩, h7.le, h9⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h10 : (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 + Ac + γ * (2 * m + 3)) := by
    have a1 := h6.trans h9
    rw [Real.rpow_neg two_pos.le, Real.rpow_neg two_pos.le ((n + 1 : ℕ) : ℝ)] at a1
    have p1 : (0 : ℝ) < (2 : ℝ) ^ (γ * (2 * m + 3)) := Real.rpow_pos_of_pos two_pos _
    have p2 : (0 : ℝ) < (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) := Real.rpow_pos_of_pos two_pos _
    have a2 : Ac ≤ (2 : ℝ) ^ Ac := by
      have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hAc
      norm_num at this; linarith
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
    have a3 : (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) ≤ 2 * Ac * (2 : ℝ) ^ (γ * (2 * m + 3)) := by
      rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ p2, inv_mul_eq_div, div_le_iff₀ (by positivity)] at a1
      linarith
    exact a3.trans (by gcongr)
  have h11 := (Real.rpow_le_rpow_left_iff one_lt_two).1 h10
  have h12 : ((n + 1 : ℕ) : ℝ) ≤ (⌈1 + Ac + 5 * γ⌉₊ * m : ℕ) := by
    rw [Nat.cast_mul]
    calc ((n + 1 : ℕ) : ℝ) ≤ (1 + Ac + 5 * γ) * m := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith)
  exact_mod_cast h12

/-- Of the depths `j ∈ [3m/2, 2m]` one is not exceptional. -/
theorem exists_depth {m : ℕ} (hm : 1 ≤ m) {q₁ q₂ q₃ q₄ : ℕ → Prop} (h1 : Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₁ j} ≤ m / 25) (h2 : (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₂ j} : ℝ) ≤ 1 / 10 * m)
    (h3 : (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₃ j} : ℝ) ≤ 1 / 10 * m) (h4 : (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₄ j} : ℝ) ≤ 1 / 20 * (2 * m + 1)) :
    ∃ j, m ≤ j ∧ j ≤ 2 * m ∧ 3 * m ≤ 2 * j ∧ ¬ q₁ j ∧ ¬ q₂ j ∧ ¬ q₃ j ∧ ¬ q₄ j := by
  by_contra h
  push Not at h
  have hf : ∀ q : ℕ → Prop, {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q j}.Finite := fun q => (Set.finite_Icc m (2 * m)).subset fun j hj => ⟨hj.1, hj.2.1⟩
  have hsub : ((Finset.Icc (2 * m - m / 2) (2 * m) : Finset ℕ) : Set ℕ) ⊆ (({j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₁ j} ∪ {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₂ j}) ∪ {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₃ j}) ∪ {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₄ j} := fun j hj => by
    have h5 := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    have a1 : m ≤ j := by omega
    have a2 : 3 * m ≤ 2 * j := by omega
    by_cases b1 : q₁ j
    · exact Or.inl (Or.inl (Or.inl ⟨a1, h5.2, b1⟩))
    by_cases b2 : q₂ j
    · exact Or.inl (Or.inl (Or.inr ⟨a1, h5.2, b2⟩))
    by_cases b3 : q₃ j
    · exact Or.inl (Or.inr ⟨a1, h5.2, b3⟩)
    · exact Or.inr ⟨a1, h5.2, h j a1 h5.2 a2 b1 b2 b3⟩
  have h5 := Set.ncard_le_ncard hsub ((((hf _).union (hf _)).union (hf _)).union (hf _))
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h5
  have h6 := h5.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _))
  have h7 : m / 2 + 1 ≤ 2 * m + 1 - (2 * m - m / 2) := by omega
  have h8 : ((m / 2 : ℕ) : ℝ) + 1 ≥ m / 2 := by
    have : m < 2 * (m / 2 + 1) := by omega
    have : (m : ℝ) < 2 * ((m / 2 : ℕ) + 1) := by exact_mod_cast this
    linarith
  have h9 : (((m / 2 : ℕ) : ℝ) + 1) ≤ ((m / 25 : ℕ) : ℝ) + Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₂ j} + Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₃ j} + Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q₄ j} := by
    exact_mod_cast h7.trans (h6.trans (by omega))
  have h10 : ((m / 25 : ℕ) : ℝ) ≤ m / 25 := Nat.cast_div_le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end NonposCharge.Proofs.Cnt
