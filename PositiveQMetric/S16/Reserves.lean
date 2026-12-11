import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical reserves for the signed local contract

This file proves blueprint step SV-16.9, the finite numerical choices in the proof of
Proposition 13.19, paper §13.6, text lines 3631–3644. The leaf stubs have already been
chosen with total original `E` length below one quarter of the restoration budget.
The protected-middle and cut-stub lengths below are finite real lengths. The cut
contribution is `lam * (ℓᵢ + 2 * ηcut)`, with the corrected parentheses of (13.20).
-/

namespace PositiveQMetric

open scoped BigOperators

/-- SV-16.9: choose the wall multiplier, discount, contact reserve, active threshold,
and original-arm cap, in that order, from the fixed finite geometry. All choices are
independent of the original path subsequently tested in Proposition 13.19. -/
theorem s16_exists_numerical_reserves
    {I : Type*} [Fintype I] [Nonempty I]
    (cstar C A a ε η₀ L_T aWall cprime ηcut : ℝ)
    (a' ℓ stub : I → ℝ)
    (hcstar : 0 < cstar) (hC : 0 < C)
    (hA : 0 < A) (ha : 0 < a) (hε : 0 < ε)
    (hη₀ : 0 ≤ η₀) (hL_T : 0 ≤ L_T) (haWall : 0 < aWall)
    (haccess : 2 * η₀ < cstar * a / 4)
    (ha' : ∀ i, 0 < a' i) (_hηcut : 0 < ηcut)
    (_hℓ : ∀ i, 0 ≤ ℓ i) (_hstub : ∀ i, 0 ≤ stub i)
    (hcut : ∀ i, ℓ i + 2 * ηcut < cprime * a' i)
    (hstub_sum : ∑ i, stub i < ε / 4) :
    ∃ B : ℝ, max 2 (4 * A / aWall + 2) < B ∧
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ (2 * η₀ + lam * L_T) / cstar < a / 2 ∧
        ∃ δ : ℝ, 0 < δ ∧
          (∀ i, 2 * B * δ + lam * (ℓ i + 2 * ηcut) < cprime * lam * a' i) ∧
          (∑ i, (2 * δ + stub i)) < ε / 2 ∧
          ∃ b Tarm : ℝ,
            b = lam * (Finset.univ.inf' Finset.univ_nonempty a') / 4 ∧
            0 < b ∧ (∀ i, b < lam * a' i) ∧
            Tarm = 2 * C * A / lam ∧ 0 < Tarm ∧ C * A / lam < Tarm ∧
            A < B * aWall := by
  classical
  let B : ℝ := max 2 (4 * A / aWall + 2) + 1
  have hB : max 2 (4 * A / aWall + 2) < B := by dsimp [B]; linarith
  have hBpos : 0 < B := lt_trans (by norm_num : (0 : ℝ) < 2)
    (lt_of_le_of_lt (le_max_left _ _) hB)
  have hBwall : A < B * aWall := by
    have hbound : 4 * A / aWall + 2 < B := lt_of_le_of_lt (le_max_right _ _) hB
    have hquot : 4 * A < (B - 2) * aWall :=
      (div_lt_iff₀ haWall).mp (by linarith)
    nlinarith
  refine ⟨B, hB, ?_⟩
  have hslack : 0 < cstar * a / 2 - 2 * η₀ := by
    have : 0 < cstar * a := mul_pos hcstar ha
    linarith
  obtain ⟨lam₀, hlam₀, hlam₀small⟩ := exists_pos_mul_lt hslack (L_T + 1)
  let lam : ℝ := min lam₀ (1 / 2)
  have hlam : 0 < lam := lt_min hlam₀ (by norm_num)
  have hlamone : lam < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlamsmall : lam * L_T < cstar * a / 2 - 2 * η₀ := by
    have hcomp : (L_T + 1) * lam ≤ (L_T + 1) * lam₀ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    nlinarith
  have hinsert : (2 * η₀ + lam * L_T) / cstar < a / 2 := by
    apply (div_lt_iff₀ hcstar).mpr
    nlinarith
  refine ⟨lam, hlam, hlamone, hinsert, ?_⟩
  let gap : I → ℝ := fun i => cprime * a' i - (ℓ i + 2 * ηcut)
  let gmin : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
  have hgmin : 0 < gmin := by
    apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    intro i _
    dsimp [gap]
    linarith [hcut i]
  have hgmin_le (i : I) : gmin ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
  obtain ⟨δcut, hδcut, hδcut_small⟩ := exists_pos_mul_lt (mul_pos hlam hgmin) (2 * B)
  obtain ⟨δsum, hδsum, hδsum_small⟩ :=
    exists_pos_mul_lt (show (0 : ℝ) < ε / 4 by positivity) (2 * (Fintype.card I : ℝ))
  let δ : ℝ := min δcut δsum
  have hδ : 0 < δ := lt_min hδcut hδsum
  have hδcut_le : δ ≤ δcut := min_le_left _ _
  have hδsum_le : δ ≤ δsum := min_le_right _ _
  have hactive (i : I) :
      2 * B * δ + lam * (ℓ i + 2 * ηcut) < cprime * lam * a' i := by
    have hδbound : 2 * B * δ ≤ 2 * B * δcut :=
      mul_le_mul_of_nonneg_left hδcut_le (by positivity)
    have hgapbound : lam * gmin ≤ lam * gap i :=
      mul_le_mul_of_nonneg_left (hgmin_le i) hlam.le
    dsimp [gap] at hgapbound
    nlinarith
  have hsumδ : 2 * (Fintype.card I : ℝ) * δ < ε / 4 :=
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hδsum_le (by positivity)) hδsum_small
  have hrestore : (∑ i, (2 * δ + stub i)) < ε / 2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith
  refine ⟨δ, hδ, hactive, hrestore, ?_⟩
  let amin : ℝ := Finset.univ.inf' Finset.univ_nonempty a'
  have hamin : 0 < amin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => ha' i)
  have hamin_le (i : I) : amin ≤ a' i := Finset.inf'_le a' (Finset.mem_univ i)
  have hb : 0 < lam * amin / 4 := by positivity
  refine ⟨lam * amin / 4, 2 * C * A / lam, rfl, hb, ?_, rfl, ?_, ?_, hBwall⟩
  · intro i
    have hcomp : lam * amin ≤ lam * a' i := mul_le_mul_of_nonneg_left (hamin_le i) hlam.le
    nlinarith
  · positivity
  · have hcap : 0 < C * A / lam := by positivity
    calc
      C * A / lam < 2 * (C * A / lam) := by linarith
      _ = 2 * C * A / lam := by ring

end PositiveQMetric
