import ConformalDimension.Hull.Bands

/-!
# The parameter constraints (PA) of blueprint A §A8 (packet PA-2)

`ParamsA α ζ η` packages the constraints (PA) of blueprint A §A8 preamble:
`0 < ζ < 1`, `0 < α`, `α^ζ ≤ 2^{−7}` (C1: `u ≤ R/128`), `α^{1−ζ} < 2^{−6}` (C2: `64r < u`), `0 < η < β := 32α`.
With `R = r_{j−1} = R₀ α^{j−1}`, `r = r_j = αR` and `u = u_j = α^ζ R` (`Hull.rScale`, `Hull.uScale`), the derived
inequalities of the preamble are proved once here for every `R₀ > 0` and `j ∈ ℤ`:
`α < 2^{−13}`; `8r < u`, `16r < 2u`, `54r ≤ u` (from `64r < u`); `27r ≤ R/16`; `4u + 4r + 5R/16 < R/2`; `4r < R`;
`β < 1/2`; `η < 1/2`; `r_N ≤ r_j` for `j ≤ N`; and, for packet PA-3, `24 r_j + 2 r_{j−1} < 8 r_{j−1}` and
`1/(1 − α) ≤ 2`.
`alphaA ζ = min(2^{−7/ζ}, 2^{−6/(1−ζ)}/2)` is an explicit admissible upper bound for `α` (`ParamsA.of_le_alphaA`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

/-- **(PA)** The parameter constraints of blueprint A §A8: `0 < ζ < 1`, `0 < α`, `α^ζ ≤ 2^{−7}` (C1),
`α^{1−ζ} < 2^{−6}` (C2) and `0 < η < 32α`. -/
structure ParamsA (α ζ η : ℝ) : Prop where
  zeta_pos : 0 < ζ
  zeta_lt_one : ζ < 1
  alpha_pos : 0 < α
  C1 : α ^ ζ ≤ 1 / 128
  C2 : α ^ (1 - ζ) < 1 / 64
  eta_pos : 0 < η
  eta_lt : η < 32 * α

/-- An explicit admissible upper bound for `α` given `ζ`: `min(2^{−7/ζ}, 2^{−6/(1−ζ)}/2)` (the blueprint's
`α_A(ζ)`, made strict in the second constraint by the factor `1/2`). -/
def alphaA (ζ : ℝ) : ℝ := min ((2 : ℝ) ^ (-7 / ζ)) ((2 : ℝ) ^ (-6 / (1 - ζ)) / 2)

theorem alphaA_pos (ζ : ℝ) : 0 < alphaA ζ :=
  lt_min (Real.rpow_pos_of_pos two_pos _) (div_pos (Real.rpow_pos_of_pos two_pos _) two_pos)

namespace ParamsA

variable {α ζ η : ℝ}

/-- Every `α ∈ (0, alphaA ζ]` and `η ∈ (0, 32α)` satisfy (PA) (for `0 < ζ < 1`). -/
theorem of_le_alphaA (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hα : 0 < α) (hαA : α ≤ alphaA ζ) (hη0 : 0 < η)
    (hη : η < 32 * α) : ParamsA α ζ η := by
  refine ⟨hζ0, hζ1, hα, ?_, ?_, hη0, hη⟩
  · have h1 : α ≤ (2 : ℝ) ^ (-7 / ζ) := hαA.trans (min_le_left _ _)
    calc α ^ ζ ≤ ((2 : ℝ) ^ (-7 / ζ)) ^ ζ := Real.rpow_le_rpow hα.le h1 hζ0.le
      _ = 1 / 128 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hζ0.ne']
        norm_num
  · have h1 : α < (2 : ℝ) ^ (-6 / (1 - ζ)) := by
      have h2 : 0 < (2 : ℝ) ^ (-6 / (1 - ζ)) := Real.rpow_pos_of_pos two_pos _
      have := hαA.trans (min_le_right _ _)
      linarith
    have h1ζ : 0 < 1 - ζ := by linarith
    calc α ^ (1 - ζ) < ((2 : ℝ) ^ (-6 / (1 - ζ))) ^ (1 - ζ) := Real.rpow_lt_rpow hα.le h1 h1ζ
      _ = 1 / 64 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ h1ζ.ne']
        norm_num

variable (hP : ParamsA α ζ η)
include hP

theorem alpha_eq_mul : α = α ^ ζ * α ^ (1 - ζ) := by
  rw [← Real.rpow_add hP.alpha_pos, add_sub_cancel, Real.rpow_one]

/-- `α < 2^{−13}`. -/
theorem alpha_lt : α < 1 / 8192 := by
  have h2 : 0 < α ^ (1 - ζ) := Real.rpow_pos_of_pos hP.alpha_pos _
  calc α = α ^ ζ * α ^ (1 - ζ) := hP.alpha_eq_mul
    _ ≤ 1 / 128 * α ^ (1 - ζ) := mul_le_mul_of_nonneg_right hP.C1 h2.le
    _ < 1 / 128 * (1 / 64) := mul_lt_mul_of_pos_left hP.C2 (by norm_num)
    _ = 1 / 8192 := by norm_num

theorem alpha_lt_one : α < 1 := hP.alpha_lt.trans (by norm_num)

/-- `β = 32α < 1/2`. -/
theorem beta_lt_half : 32 * α < 1 / 2 := by linarith [hP.alpha_lt]

/-- `η < 1/2`. -/
theorem eta_lt_half : η < 1 / 2 := hP.eta_lt.trans hP.beta_lt_half

theorem eta_lt_one : η < 1 := hP.eta_lt_half.trans (by norm_num)

/-- `r_j = α r_{j−1}`. -/
theorem r_eq (R₀ : ℝ) (j : ℤ) : rScale α R₀ j = α * rScale α R₀ (j - 1) := rScale_eq hP.alpha_pos j

/-- `u_j = α^ζ r_{j−1}`. -/
theorem u_eq (R₀ : ℝ) (j : ℤ) : uScale α ζ R₀ j = α ^ ζ * rScale α R₀ (j - 1) := uScale_eq hP.alpha_pos j

/-- `r_j = α^{1−ζ} u_j`. -/
theorem r_eq_mul_u (R₀ : ℝ) (j : ℤ) : rScale α R₀ j = α ^ (1 - ζ) * uScale α ζ R₀ j := by
  rw [hP.r_eq, hP.u_eq, ← mul_assoc, ← Real.rpow_add hP.alpha_pos, sub_add_cancel, Real.rpow_one]

/-- **(C1)** `u_j ≤ r_{j−1}/128`. -/
theorem u_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (j : ℤ) : uScale α ζ R₀ j ≤ rScale α R₀ (j - 1) / 128 := by
  have hR : 0 ≤ rScale α R₀ (j - 1) := mul_nonneg hR₀ (Real.rpow_nonneg hP.alpha_pos.le _)
  rw [hP.u_eq]
  nlinarith [hP.C1]

/-- **(C2)** `64 r_j < u_j`. -/
theorem r64_lt_u {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) : 64 * rScale α R₀ j < uScale α ζ R₀ j := by
  have hu : 0 < uScale α ζ R₀ j := uScale_pos hP.alpha_pos hR₀ j
  rw [hP.r_eq_mul_u]
  nlinarith [hP.C2]

theorem r_pos {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) : 0 < rScale α R₀ j := rScale_pos hP.alpha_pos hR₀ j

theorem u_pos {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) : 0 < uScale α ζ R₀ j := uScale_pos hP.alpha_pos hR₀ j

/-- `8 r_j < u_j`. -/
theorem r8_lt_u {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) : 8 * rScale α R₀ j < uScale α ζ R₀ j := by
  have := hP.r64_lt_u hR₀ j
  have := hP.r_pos hR₀ j
  linarith

/-- `16 r_j < 2 u_j`. -/
theorem r16_lt_two_u {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) : 16 * rScale α R₀ j < 2 * uScale α ζ R₀ j := by
  have := hP.r8_lt_u hR₀ j
  linarith

/-- `54 r_j ≤ u_j`. -/
theorem r54_le_u {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) : 54 * rScale α R₀ j ≤ uScale α ζ R₀ j := by
  have := hP.r64_lt_u hR₀ j
  have := hP.r_pos hR₀ j
  linarith

/-- `27 r_j ≤ r_{j−1}/16`. -/
theorem r27_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (j : ℤ) : 27 * rScale α R₀ j ≤ rScale α R₀ (j - 1) / 16 := by
  have hR : 0 ≤ rScale α R₀ (j - 1) := mul_nonneg hR₀ (Real.rpow_nonneg hP.alpha_pos.le _)
  rw [hP.r_eq]
  nlinarith [hP.alpha_lt]

/-- `4 r_j < r_{j−1}`. -/
theorem r4_lt {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) : 4 * rScale α R₀ j < rScale α R₀ (j - 1) := by
  have hR : 0 < rScale α R₀ (j - 1) := hP.r_pos hR₀ _
  rw [hP.r_eq]
  nlinarith [hP.alpha_lt]

/-- `4 u_j + 4 r_j + 5 r_{j−1}/16 < r_{j−1}/2`. -/
theorem sum_lt {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) :
    4 * uScale α ζ R₀ j + 4 * rScale α R₀ j + 5 * rScale α R₀ (j - 1) / 16 < rScale α R₀ (j - 1) / 2 := by
  have hR : 0 < rScale α R₀ (j - 1) := hP.r_pos hR₀ _
  have h1 := hP.u_le hR₀.le j
  have h2 := hP.r4_lt hR₀ j
  have h3 := hP.r27_le hR₀.le j
  have h4 := hP.r_pos hR₀ j
  nlinarith

/-- `24 r_j + 2 r_{j−1} < 8 r_{j−1}` (used for parents of neighbours, blueprint A (N2)). -/
theorem r24_add_lt {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ℤ) :
    24 * rScale α R₀ j + 2 * rScale α R₀ (j - 1) < 8 * rScale α R₀ (j - 1) := by
  have hR : 0 < rScale α R₀ (j - 1) := hP.r_pos hR₀ _
  rw [hP.r_eq]
  nlinarith [hP.alpha_lt]

/-- `1/(1 − α) ≤ 2` (geometric sums of the scales, blueprint A (N1)). -/
theorem one_div_one_sub_alpha_le_two : 1 / (1 - α) ≤ 2 := by
  have h := hP.alpha_lt
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `r_N ≤ r_j` for `j ≤ N` (as `α < 1`). -/
theorem rScale_anti {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {j N : ℤ} (h : j ≤ N) : rScale α R₀ N ≤ rScale α R₀ j :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hP.alpha_pos hP.alpha_lt_one.le (by exact_mod_cast h)) hR₀

end ParamsA

end ConformalDimension.Graph
