import PositiveQMetric.S07.Ratios

/-!
# The two short-bridge power estimates

SV-07.14–15, Lemma 7.5 and (7.7), paper text lines 1626–1646.
These scalar helpers retain the exponent `min p κ` in both sign cases
of `p - κ`, without changing any Gaussian variance coefficient.
-/

noncomputable section
namespace PositiveQMetric

theorem pow2_rpow (s t : ℝ) : (pow2 s) ^ t = pow2 (s * t) := by
  exact (Real.rpow_mul (by norm_num) _ _).symm

theorem bridge_power_at_scale {h p κ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hκ : 0 < κ) (k : ℕ) (hk : pow2 (-(k : ℝ)) ≤ h) :
    pow2 (-κ * k) ≤ h ^ min p κ := by
  calc
    pow2 (-κ * k) = (pow2 (-(k : ℝ))) ^ κ := by rw [pow2_rpow]; congr 1; ring
    _ ≤ h ^ κ := Real.rpow_le_rpow (pow2_pos _).le hk hκ.le
    _ ≤ h ^ min p κ := Real.rpow_le_rpow_of_exponent_ge hh hh1 (min_le_right _ _)

theorem bridge_power_below_cutoff {h p κ : ℝ} (hh : 0 < h) (n : ℕ)
    (hn : h ≤ pow2 (-(n : ℝ))) :
    h ^ p * pow2 ((p - κ) * n) ≤ h ^ min p κ := by
  by_cases hpk : p ≤ κ
  · rw [min_eq_left hpk]
    have hp2 : pow2 ((p - κ) * n) ≤ 1 := by
      simpa using pow2_mono (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hpk) (Nat.cast_nonneg n))
    simpa using mul_le_mul_of_nonneg_left hp2 (Real.rpow_nonneg hh.le p)
  · have hκp : κ ≤ p := le_of_not_ge hpk
    rw [min_eq_right hκp]
    have hpower : h ^ (p - κ) ≤ pow2 (-(n : ℝ) * (p - κ)) := by
      rw [← pow2_rpow]
      exact Real.rpow_le_rpow hh.le hn (sub_nonneg.mpr hκp)
    have hcancel : pow2 (-(n : ℝ) * (p - κ)) * pow2 ((p - κ) * n) = 1 := by
      rw [← pow2_add, show -(n : ℝ) * (p - κ) + (p - κ) * n = 0 by ring, pow2_zero]
    calc
      h ^ p * pow2 ((p - κ) * n) = h ^ κ *
          (h ^ (p - κ) * pow2 ((p - κ) * n)) := by
        rw [← mul_assoc, ← Real.rpow_add hh, add_sub_cancel]
      _ ≤ h ^ κ *
          (pow2 (-(n : ℝ) * (p - κ)) * pow2 ((p - κ) * n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpower (pow2_pos _).le) (Real.rpow_nonneg hh.le κ)
      _ = h ^ κ := by rw [hcancel, mul_one]

end PositiveQMetric
