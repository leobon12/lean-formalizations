import ConformalDimension.Radial.PB12Assembly

/-!
# The points `u_j^±` of blueprint B §B11 and their arithmetic (packet PB-12, part 7)

With `α = e^{−K}` (so `K₀ = log(1/α) = K`), `r_j = R₀ α^j`, `u_j = R₀ α^{j−1+ζ}`:
`u_j⁻ = (log(64 b R₀) + 2εK)/ξ − jK/ξ` (`uMinus`, `e^{ξ u_j⁻} = 64 b r_j e^{2εK}`) and
`u_j⁺ = (log(R₀/2) + (1 − ζ)K − 2εK)/ξ − jK/ξ` (`uPlus`, `e^{ξ u_j⁺} = (u_j/2) e^{−2εK}`). The intervals
`[u_j⁻, u_j⁺]` have the common length `ℓ = ((1 − ζ − 4ε)K − log(128 b))/ξ` and are spaced by `K/ξ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB12

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull ConformalDimension.Graph

variable {d : ℕ}

/-- The lower point `u_j⁻`. -/
def uMinus (ξ ε K b R₀ : ℝ) (j : ℕ) : ℝ := (Real.log (64 * b * R₀) + 2 * ε * K) / ξ - j * (K / ξ)

/-- The upper point `u_j⁺`. -/
def uPlus (ξ ε ζ K R₀ : ℝ) (j : ℕ) : ℝ := (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K) / ξ - j * (K / ξ)

/-- The common length `ℓ = ((1 − ζ − 4ε)K − log(128 b))/ξ` of the intervals `[u_j⁻, u_j⁺]`. -/
def ellB (ξ ε ζ K b : ℝ) : ℝ := ((1 - ζ - 4 * ε) * K - Real.log (128 * b)) / ξ

theorem rpow_exp_neg (K y : ℝ) : Real.exp (-K) ^ y = Real.exp (-(K * y)) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf

theorem xi_mul_uMinus {ξ ε K b R₀ : ℝ} (hξ : 0 < ξ) (j : ℕ) :
    ξ * uMinus ξ ε K b R₀ j = Real.log (64 * b * R₀) + 2 * ε * K - j * K := by
  unfold uMinus
  field_simp

theorem xi_mul_uPlus {ξ ε ζ K R₀ : ℝ} (hξ : 0 < ξ) (j : ℕ) :
    ξ * uPlus ξ ε ζ K R₀ j = Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K - j * K := by
  unfold uPlus
  field_simp

/-- The exterior condition at a good index: `64 b r_j < e^{ξ u_j⁻ − ξ − εK}` (as `εK > ξ`). -/
theorem out_cond {ξ ε K b R₀ : ℝ} (hξ : 0 < ξ) (hb : 0 < b) (hR₀ : 0 < R₀) (hεK : ξ < ε * K) (j : ℕ) :
    64 * b * rScale (Real.exp (-K)) R₀ (j : ℤ) < Real.exp (ξ * uMinus ξ ε K b R₀ j - ξ * 1 - ε * K) := by
  rw [xi_mul_uMinus hξ, rScale, rpow_exp_neg]
  simp only [Int.cast_natCast]
  have hpos : 0 < 64 * b * R₀ := by positivity
  have e : Real.exp (Real.log (64 * b * R₀) + 2 * ε * K - j * K - ξ * 1 - ε * K) =
      64 * b * (R₀ * Real.exp (-(K * j))) * Real.exp (ε * K - ξ) := by
    rw [show Real.log (64 * b * R₀) + 2 * ε * K - j * K - ξ * 1 - ε * K =
      Real.log (64 * b * R₀) + -(K * j) + (ε * K - ξ) by ring, Real.exp_add, Real.exp_add, Real.exp_log hpos]
    ring
  rw [e]
  exact lt_mul_of_one_lt_right (by positivity) (Real.one_lt_exp_iff.2 (by linarith))

/-- The interior condition at a good index: `e^{ξ} e^{ξ u_j⁺} e^{εK} < u_j/2` (as `εK > ξ`). -/
theorem in_cond {ξ ε ζ K R₀ : ℝ} (hξ : 0 < ξ) (hR₀ : 0 < R₀) (hεK : ξ < ε * K) (j : ℕ) :
    Real.exp (ξ * 1) * Real.exp (ξ * uPlus ξ ε ζ K R₀ j) * Real.exp (ε * K) <
      uScale (Real.exp (-K)) ζ R₀ (j : ℤ) / 2 := by
  rw [xi_mul_uPlus hξ, uScale, rpow_exp_neg]
  simp only [Int.cast_natCast]
  have hpos : 0 < R₀ / 2 := by positivity
  have e : Real.exp (ξ * 1) * Real.exp (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K - j * K) *
      Real.exp (ε * K) = R₀ * Real.exp (-(K * ((j : ℝ) - 1 + ζ))) / 2 * Real.exp (ξ - ε * K) := by
    rw [← Real.exp_add, ← Real.exp_add, show ξ * 1 + (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K - j * K) +
      ε * K = Real.log (R₀ / 2) + -(K * ((j : ℝ) - 1 + ζ)) + (ξ - ε * K) by ring, Real.exp_add, Real.exp_add,
      Real.exp_log hpos]
    ring
  rw [e]
  exact mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.2 (by linarith))

/-- The common length: `u_j⁺ − u_j⁻ = ℓ`. -/
theorem uPlus_sub_uMinus {ξ ε ζ K b R₀ : ℝ} (hb : 0 < b) (hR₀ : 0 < R₀) (j : ℕ) :
    uPlus ξ ε ζ K R₀ j - uMinus ξ ε K b R₀ j = ellB ξ ε ζ K b := by
  have hlog : Real.log (R₀ / 2) - Real.log (64 * b * R₀) = -Real.log (128 * b) := by
    rw [← Real.log_div (by positivity) (by positivity), show R₀ / 2 / (64 * b * R₀) = (128 * b)⁻¹ by
      field_simp; ring, Real.log_inv]
  have e : uPlus ξ ε ζ K R₀ j - uMinus ξ ε K b R₀ j =
      ((Real.log (R₀ / 2) - Real.log (64 * b * R₀)) + (1 - ζ - 4 * ε) * K) / ξ := by
    unfold uPlus uMinus; ring
  rw [e, hlog, ellB]
  ring

/-- Disjointness: for `i < j`, `u_j⁺ ≤ u_i⁻` (as `ℓ ≤ K/ξ`). -/
theorem uPlus_le_uMinus {ξ ε ζ K b R₀ : ℝ} (hξ : 0 < ξ) (hb : 0 < b) (hR₀ : 0 < R₀)
    (hℓK : ellB ξ ε ζ K b ≤ K / ξ) (hK : 0 ≤ K) {i j : ℕ} (hij : i < j) :
    uPlus ξ ε ζ K R₀ j ≤ uMinus ξ ε K b R₀ i := by
  have h1 := uPlus_sub_uMinus (ξ := ξ) (ε := ε) (ζ := ζ) (K := K) hb hR₀ j
  have h2 : uMinus ξ ε K b R₀ j = uMinus ξ ε K b R₀ i - ((j : ℝ) - i) * (K / ξ) := by
    unfold uMinus; ring
  have hji : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  have hKξ : 0 ≤ K / ξ := div_nonneg hK hξ.le
  nlinarith

/-- Reflection of the lower points: `u_j⁻ = A⁻ − j K/ξ`. -/
theorem uMinus_eq (ξ ε K b R₀ : ℝ) (j : ℕ) :
    uMinus ξ ε K b R₀ j = (Real.log (64 * b * R₀) + 2 * ε * K) / ξ - j * (K / ξ) := rfl

theorem uPlus_eq (ξ ε ζ K R₀ : ℝ) (j : ℕ) :
    uPlus ξ ε ζ K R₀ j = (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K) / ξ - j * (K / ξ) := rfl

open Classical in
/-- `#{j ≤ n : ¬F_*^{(b)}(0, j)} = #{i < n : thin band at i}` with `(b₁, b₂, C₀) = (3b/16, 1/4, 32b)`. -/
theorem card_not_fStarB (M : ContMetric d) {α ζ R₀ b : ℝ} (hα : 0 < α) (n : ℕ) :
    ((Finset.Icc 1 n).filter fun j : ℕ => ¬FStarB M α ζ R₀ b (j : ℤ) 0).card =
      ((Finset.range n).filter fun i : ℕ => IsThinBand M α ζ R₀ (3 * b / 16) (1 / 4) (32 * b) (i : ℤ)).card := by
  rw [← card_filter_Icc_eq_range]
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [not_fStarB_iff_isThinBand hα]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
  rw [this]

end ConformalDimension.Radial.PB12
