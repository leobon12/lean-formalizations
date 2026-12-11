import PositiveQMetric.S21.BinCount

/-!
# SV-21.18: the SV-21.6/.9 objects in PR-SV-21-B's form

The window levels at radius `1` as a finset, the bins `(n, j)` (dyadic unit × radius
class), the class universes (grid of mesh `64^j/4` in `‖·‖_∞ ≤ 4`) and `q = 2^{-n}`,
with the fields `hbins` (`a = 2`), `hq` and `hU` of `s21B_transferCountData_of_steps_ae`.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-- The window levels `Win(ε, 1)` as a finset (empty for `ε ≤ 0`). -/
def s21WinFinset (ε : ℝ) : Finset ℤ :=
  if h : 0 < ε then (HigherDimLQGMetric.s4c_scaleWin_finite h one_pos).toFinset else ∅

theorem s21_mem_winFinset {ε : ℝ} (hε : 0 < ε) {j : ℤ} :
    j ∈ s21WinFinset ε ↔ j ∈ HigherDimLQGMetric.scaleWin ε 1 := by
  simp only [s21WinFinset, dif_pos hε, Set.Finite.mem_toFinset]

/-- The bins `(n, j)`: dyadic unit × radius class. -/
def s21Bins (B₀ θ₀ ε : ℝ) : Finset (ℕ × ℤ) := s21DyadicBins B₀ θ₀ ε ×ˢ s21WinFinset ε

/-- The label universe of the class of a bin. -/
def s21BinUniverse (d : ℕ) (b : ℕ × ℤ) : Finset (Space d) :=
  (gridIndex d (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1)).image (gridPoint ((64 : ℝ) ^ b.2 / 4))

/-- **`hbins`, `hq`, `hU` of SV-21.18's data** for the class bins. -/
theorem s21_bins_fields {B₀ θ₀ : ℝ} (hB₀ : 0 ≤ B₀) (d : ℕ) :
    ∃ εMax CB : ℝ, 0 < εMax ∧ εMax ≤ 1 / 2 ∧ 0 ≤ CB ∧ ∀ ε ∈ Ioo 0 εMax,
      ((s21Bins B₀ θ₀ ε).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ (2 : ℕ) ∧
      ∀ b ∈ s21Bins B₀ θ₀ ε, (0 < (2 : ℝ)⁻¹ ^ b.1 ∧ (2 : ℝ)⁻¹ ^ b.1 ≤ 1 ∧
          (2 : ℝ)⁻¹ ^ b.1 ≤ ε ^ θ₀) ∧
        ((s21BinUniverse d b).card : ℝ) ≤ 37 ^ d * ε ^ (-2 * (d : ℝ)) := by
  obtain ⟨ε₁, CB, hε₁, hCB, hcount⟩ := s21_class_bin_count (θ₀ := θ₀) hB₀ d
  refine ⟨min ε₁ (1 / 2), CB, lt_min hε₁ (by norm_num), min_le_right _ _, hCB, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (by norm_num))
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε0 one_pos
  have hbins : s21Bins B₀ θ₀ ε = s21DyadicBins B₀ θ₀ ε ×ˢ hWfin.toFinset := by
    simp only [s21Bins, s21WinFinset, dif_pos hε0]
  rw [hbins]
  exact ⟨hcount ε ⟨hε0, hε.2.trans_le (min_le_left _ _)⟩ hWfin,
    fun b hb => s21_class_bin_fields hε0 hε1 hWfin b hb⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_mem_winFinset
#print axioms PositiveQMetric.s21_bins_fields
