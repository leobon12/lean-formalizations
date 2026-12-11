import PositiveQMetric.Prelim.E22BufferedFamily
import HigherDimLFPP.Exist.Concentration

/-! The reference point geometry `(0, e₁; B₂(0))` of (2.8) as a one-member buffered family.
The paper writes `B_r(z) = z + (-r, r)^d` (text line 187), so `B₂(0)` is `HigherDimLFPP.cube d`
and the reference distance is `HigherDimLFPP.lfppDistance d`. With this family, Lemma 2.7
compares the reference geometry itself (e.g. the stationary `b_n` or a sharp reference median)
with `a_(2^-n)`. -/

set_option autoImplicit false
noncomputable section
open Set
open HigherDimLFPP

namespace PositiveQMetric

/-- `(0, e₁; (-2,2)^d)`: one polygonal segment `[0, e₁]`, clearance `1/2`, separation `1`,
ambient radius `2 √d`. -/
def e22ReferenceFamily (d : ℕ) (hd : 0 < d) : E22BufferedFamily d Unit where
  x := fun _ => 0
  y := fun _ => e₁ d
  domain := fun _ => cube d
  isOpen := fun _ => isOpen_cube d
  R := 2 * Real.sqrt (d : ℝ)
  R_pos := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  bounded := by
    intro _ z hz
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i, ‖z i‖ ^ 2 ≤ (d : ℝ) * 2 ^ 2 := by
      calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin d, (2 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hz i).le 2
        _ = (d : ℝ) * 2 ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc √(∑ i, ‖z i‖ ^ 2) ≤ √((d : ℝ) * 2 ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 2 * √(d : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
            mul_comm]
  separation := 1
  separation_pos := one_pos
  separated := fun _ => by rw [sub_zero, norm_e₁ hd]
  clearance := 1 / 2
  clearance_pos := by norm_num
  segments := 1
  segments_pos := one_pos
  vertex := fun _ j => if j = 0 then 0 else e₁ d
  start := fun _ => by simp
  finish := fun _ => by simp
  buffer := by
    intro _ j hj t ht w hw i
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [↓reduceIte, one_ne_zero, AffineMap.lineMap_apply_module,
      smul_zero, zero_add] at hw
    have hwi : |w i - (t • e₁ d) i| < 1 / 2 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - t • e₁ d) i)
        (by simpa [dist_eq_norm] using hw)
    have hei : |(t • e₁ d) i| ≤ 1 := by
      rw [PiLp.smul_apply, e₁_ofLp, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      split_ifs <;> simp [ht.2]
    have htri : |w i| ≤ |w i - (t • e₁ d) i| + |(t • e₁ d) i| := by
      simpa using abs_add_le (w i - (t • e₁ d) i) ((t • e₁ d) i)
    linarith

end PositiveQMetric
