import PositiveQMetric.S03.Inputs
import Mathlib.Tactic

/-!+# Smooth fallback mesh and its deterministic cost calculation

SV-08.9 and SV-08.10, paper (8.4), text lines 1720–1735.
The mesh depends on the full oscillation on the actual compact buffer.
This file proves the arithmetic behind the relative attachment and mass
bounds; it does not replace a finite graph's mass by its diameter.
-/

noncomputable section

namespace PositiveQMetric

/-- The fallback depth in the corrected blueprint. -/
def armFallbackDepth (N L J₀ : ℕ) (b ξ S I : ℝ) : ℕ :=
  N + ⌈b * L + ξ * (S - I) / Real.log 2⌉₊ + J₀

theorem armFallbackDepth_lower (N L J₀ : ℕ) (b ξ S I : ℝ) :
    (N : ℝ) + b * L + ξ * (S - I) / Real.log 2 + J₀ ≤
      (armFallbackDepth N L J₀ b ξ S I : ℝ) := by
  unfold armFallbackDepth
  push_cast
  linarith [Nat.le_ceil (b * L + ξ * (S - I) / Real.log 2)]

theorem armFallbackDepth_upper (N L J₀ : ℕ) {b ξ S I : ℝ}
    (hb : 0 ≤ b) (hξ : 0 ≤ ξ) (hIS : I ≤ S) :
    (armFallbackDepth N L J₀ b ξ S I : ℝ) ≤
      N + b * L + ξ * (S - I) / Real.log 2 + J₀ + 1 := by
  have harg : 0 ≤ b * L + ξ * (S - I) / Real.log 2 := by
    positivity
  have hceil := (Nat.ceil_lt_add_one harg).le
  unfold armFallbackDepth
  push_cast
  linarith

theorem rscale_eq_exp_log (n : ℕ) :
    rscale n = Real.exp (-(n : ℝ) * Real.log 2) := by
  rw [← dyadicScale_nat]
  simp only [dyadicScale, NNReal.coe_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- The oscillation cancels from the point-to-grid attachment ratio. -/
theorem fallback_mesh_oscillation_le (N L J₀ : ℕ) (b ξ S I : ℝ) :
    rscale (armFallbackDepth N L J₀ b ξ S I) * Real.exp (ξ * (S - I)) ≤
      Real.exp (-((N : ℝ) + J₀ + b * L) * Real.log 2) := by
  rw [rscale_eq_exp_log, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := armFallbackDepth_lower N L J₀ b ξ S I
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := mul_le_mul_of_nonneg_right h hlog.le
  rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hlog.ne'] at hm
  nlinarith

/-- A point-to-grid link and a fixed-width old crossing yield the relative
fallback bound. `upper` and `old` are actual nonnegative weighted lengths. -/
theorem fallback_attachment_le {N L J₀ : ℕ} {b ξ S I C w upper old : ℝ}
    (hC : 0 ≤ C) (hw : 0 < w)
    (hupper : upper ≤ C * rscale (armFallbackDepth N L J₀ b ξ S I) * Real.exp (ξ * S))
    (hold : w * Real.exp (ξ * I) ≤ old) :
    upper ≤ C / w * Real.exp (-((N : ℝ) + J₀ + b * L) * Real.log 2) * old := by
  have hmesh := fallback_mesh_oscillation_le N L J₀ b ξ S I
  have hfactor : Real.exp (ξ * S) = Real.exp (ξ * (S - I)) * Real.exp (ξ * I) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    upper ≤ C * rscale (armFallbackDepth N L J₀ b ξ S I) * Real.exp (ξ * S) := hupper
    _ = C * (rscale (armFallbackDepth N L J₀ b ξ S I) * Real.exp (ξ * (S - I))) *
        Real.exp (ξ * I) := by rw [hfactor]; ring
    _ ≤ C * Real.exp (-((N : ℝ) + J₀ + b * L) * Real.log 2) * Real.exp (ξ * I) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmesh hC) (Real.exp_nonneg _)
    _ = (C / w * Real.exp (-((N : ℝ) + J₀ + b * L) * Real.log 2)) *
        (w * Real.exp (ξ * I)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hold (by positivity)

/-- The field factor in the fallback mass has exactly `dS-(d-1)I`.
It is dominated by `(2d-1) sup |X_N|` as used in SV-08.10. -/
theorem fallback_extrema_factor_le {d : ℕ} (hd : 1 ≤ d) {ξ S I T : ℝ}
    (hξ : 0 ≤ ξ) (hS : S ≤ T) (hI : -I ≤ T) :
    ξ * ((d : ℝ) * S - ((d : ℝ) - 1) * I) ≤ ξ * (2 * (d : ℝ) - 1) * T := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := mul_le_mul_of_nonneg_left hS (show 0 ≤ (d : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hI (show 0 ≤ (d : ℝ) - 1 by linarith)
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.fallback_mesh_oscillation_le
#print axioms PositiveQMetric.fallback_attachment_le
#print axioms PositiveQMetric.fallback_extrema_factor_le
