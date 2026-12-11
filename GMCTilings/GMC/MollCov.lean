import GMCTilings.GMC.Kernel

/-!
# Lemma 4.0 of T3: the regularized covariances, in the form the `L²` theory uses

For `t ≤ s ≤ 2t`, `η^x = mollTest s x - mollTest t x` is mean-zero, bounded by `A (s-t) t^{-d-1}`, and supported in `B(x, 2t)` (`isBump_mollDiff`). So:

* `abs_pot_mollDiff_le`: `|Pη^x(u)| ≤ c (s-t)/(|u-x| + t)`;
* `abs_logCovRd_moll_mollDiff_le`: `|B(ρ_j(y-·), η^x)| ≤ c (s-t)/(|x-y| + t)` for `j ≤ 2t` (T3 Lemma 4.0(c), first part);
* `abs_logCovRd_mollDiff_le`: `|B(η^x, η^y)| ≤ c (s-t)²/(|x-y| + t)²` (T3 Lemma 4.0(c), second part);
* `logCovRd_mollTest_self`: `B(ρ_δ(x-·), ρ_δ(x-·)) = -log δ + κ_ρ` (T3 Lemma 4.0(b));
* `logCovRd_mollTest_le`: `B(ρ_δ(x-·), ρ_δ(y-·)) ≤ -log(|x-y| ∨ δ) + c` (T3 Lemma 4.0(a));
* `sphA_eq_integral`, `abs_sphA_mollTest_le`: the term `ℓ_δ`.

The derivative in `δ` of T3 Lemma 4.0(c) is replaced by these difference forms, which is all that the proof of Lemma 4.C needs (see `planning/reports/GST-W4.md`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem exists_rhoM_bound (d : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ u : Rd d, rhoM d u ≤ A := by
  obtain ⟨C, hC⟩ := (rhoM d).continuous.bounded_above_of_compact_support (rhoM d).hasCompactSupport
  refine ⟨|C| + 1, by positivity, fun u => ?_⟩
  have h1 := hC u
  rw [Real.norm_of_nonneg (rhoM_nonneg u)] at h1
  linarith [le_abs_self C]

/-- A bound for `ρ`. -/
noncomputable def rhoBar (d : ℕ) : ℝ := (exists_rhoM_bound d).choose

theorem rhoBar_pos (d : ℕ) : 0 < rhoBar d := (exists_rhoM_bound d).choose_spec.1

theorem rhoM_le (u : Rd d) : rhoM d u ≤ rhoBar d := (exists_rhoM_bound d).choose_spec.2 u

theorem exists_rhoM_lip (d : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : Rd d, |rhoM d u - rhoM d v| ≤ L * ‖u - v‖ := by
  obtain ⟨C, hC⟩ := (rhoM d).contDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (rhoM d).hasCompactSupport (by simp)
  refine ⟨C, C.2, fun u v => ?_⟩
  have := hC.dist_le_mul u v
  rwa [Real.dist_eq, dist_eq_norm] at this

/-- A Lipschitz constant for `ρ`. -/
noncomputable def rhoLip (d : ℕ) : ℝ := (exists_rhoM_lip d).choose

theorem rhoLip_nonneg (d : ℕ) : 0 ≤ rhoLip d := (exists_rhoM_lip d).choose_spec.1

theorem abs_rhoM_sub_le (u v : Rd d) : |rhoM d u - rhoM d v| ≤ rhoLip d * ‖u - v‖ :=
  (exists_rhoM_lip d).choose_spec.2 u v

theorem isBump_mollTest {δ : ℝ} (hδ : 0 < δ) (x : Rd d) : IsBump (mollTest δ x) (rhoBar d * (δ ^ d)⁻¹) δ x := by
  refine ⟨fun v => ?_, fun v hv => mollTest_eq_zero hδ hv⟩
  rw [mollTest_apply_eq hδ, abs_of_nonneg (mul_nonneg (by positivity) (rhoM_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (rhoM_le _) (by positivity)

theorem pow_sub_pow_le_mul {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (n : ℕ) :
    s ^ (n + 1) - t ^ (n + 1) ≤ ((n : ℝ) + 1) * s ^ n * (s - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : 0 ≤ s := ht.trans hts
    have h1 : s ^ (n + 1 + 1) - t ^ (n + 1 + 1) = s * (s ^ (n + 1) - t ^ (n + 1)) + t ^ (n + 1) * (s - t) := by ring
    have h2 : t ^ (n + 1) ≤ s ^ (n + 1) := pow_le_pow_left₀ ht hts _
    have h3 : 0 ≤ s - t := by linarith
    have h4 : s * (s ^ (n + 1) - t ^ (n + 1)) ≤ s * (((n : ℝ) + 1) * s ^ n * (s - t)) := mul_le_mul_of_nonneg_left ih hs
    have h5 : t ^ (n + 1) * (s - t) ≤ s ^ (n + 1) * (s - t) := mul_le_mul_of_nonneg_right h2 h3
    rw [h1]
    push_cast
    calc s * (s ^ (n + 1) - t ^ (n + 1)) + t ^ (n + 1) * (s - t)
        ≤ s * (((n : ℝ) + 1) * s ^ n * (s - t)) + s ^ (n + 1) * (s - t) := add_le_add h4 h5
      _ = _ := by ring

/-- The constant of `η^x`. -/
noncomputable def cEta (d : ℕ) : ℝ := (d : ℝ) * 2 ^ d * rhoBar d + 2 * rhoLip d

theorem cEta_nonneg (d : ℕ) : 0 ≤ cEta d := by
  have := rhoBar_pos d
  have := rhoLip_nonneg d
  unfold cEta
  positivity

/-- `η^x = mollTest s x - mollTest t x`. -/
noncomputable def mollDiff (s t : ℝ) (x : Rd d) : TestRd d := mollTest s x - mollTest t x

theorem mollDiff_apply (s t : ℝ) (x y : Rd d) : mollDiff s t x y = mollTest s x y - mollTest t x y := rfl

theorem integral_mollDiff {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Rd d) : ∫ v, mollDiff s t x v = 0 := by
  simp only [mollDiff_apply]
  rw [integral_sub (integrable_mollTest s x) (integrable_mollTest t x), integral_mollTest hs,
    integral_mollTest ht, sub_self]

/-- `η^x` is a bump of height `A (s-t) t^{-d-1}` and radius `2t`. -/
theorem isBump_mollDiff (hd : 1 ≤ d) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (hst : s ≤ 2 * t) (x : Rd d) :
    IsBump (mollDiff s t x) (cEta d * (s - t) * (t ^ (d + 1))⁻¹) (2 * t) x := by
  have hs : 0 < s := ht.trans_le hts
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hρ := rhoBar_pos (n + 1)
  have hL := rhoLip_nonneg (n + 1)
  have hst0 : 0 ≤ s - t := by linarith
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rw [mollDiff_apply, mollTest_apply_eq hs, mollTest_apply_eq ht]
    set w := v - x with hw
    by_cases hv : 2 * t ≤ ‖w‖
    · have h1 : rhoM (n + 1) (s⁻¹ • w) = 0 := by
        refine rhoM_eq_zero ?_
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
        exact (one_le_inv_mul₀ hs).2 (hst.trans hv)
      have h2 : rhoM (n + 1) (t⁻¹ • w) = 0 := by
        refine rhoM_eq_zero ?_
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
        refine (one_le_inv_mul₀ ht).2 (by linarith)
      rw [h1, h2]
      simp only [mul_zero, sub_self, abs_zero]
      have := cEta_nonneg (n + 1)
      positivity
    · have hw2 : ‖w‖ < 2 * t := not_le.1 hv
      have hn : s ^ (n + 1) - t ^ (n + 1) ≤ ((n : ℝ) + 1) * s ^ n * (s - t) := pow_sub_pow_le_mul ht.le hts n
      have hpow : t ^ (n + 1) ≤ s ^ (n + 1) := pow_le_pow_left₀ ht.le hts _
      have hsn : s ^ n ≤ 2 ^ n * t ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hs.le hst _
      have htpos : 0 < t ^ (n + 1) := pow_pos ht _
      have hspos : 0 < s ^ (n + 1) := pow_pos hs _
      -- the two pieces
      have e : (s ^ (n + 1))⁻¹ * rhoM (n + 1) (s⁻¹ • w) - (t ^ (n + 1))⁻¹ * rhoM (n + 1) (t⁻¹ • w) =
          ((s ^ (n + 1))⁻¹ - (t ^ (n + 1))⁻¹) * rhoM (n + 1) (s⁻¹ • w) +
            (t ^ (n + 1))⁻¹ * (rhoM (n + 1) (s⁻¹ • w) - rhoM (n + 1) (t⁻¹ • w)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h1 : |((s ^ (n + 1))⁻¹ - (t ^ (n + 1))⁻¹) * rhoM (n + 1) (s⁻¹ • w)| ≤
          (((n : ℝ) + 1) * 2 ^ (n + 1) * rhoBar (n + 1)) * (s - t) * (t ^ (n + 1 + 1))⁻¹ := by
        rw [abs_mul, abs_of_nonneg (rhoM_nonneg _)]
        have h3 : |(s ^ (n + 1))⁻¹ - (t ^ (n + 1))⁻¹| ≤ ((n : ℝ) + 1) * 2 ^ (n + 1) * (s - t) * (t ^ (n + 1 + 1))⁻¹ := by
          have e3 : (s ^ (n + 1))⁻¹ - (t ^ (n + 1))⁻¹ = -((s ^ (n + 1) - t ^ (n + 1)) / (s ^ (n + 1) * t ^ (n + 1))) := by
            field_simp
            ring
          rw [e3, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
          have h4 : s ^ (n + 1) - t ^ (n + 1) ≤ ((n : ℝ) + 1) * (2 ^ n * t ^ n) * (s - t) :=
            hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsn (by positivity)) hst0)
          have h5 : t ^ (n + 1) * t ^ (n + 1) ≤ s ^ (n + 1) * t ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hpow htpos.le
          calc (s ^ (n + 1) - t ^ (n + 1)) / (s ^ (n + 1) * t ^ (n + 1))
              ≤ (((n : ℝ) + 1) * (2 ^ n * t ^ n) * (s - t)) / (t ^ (n + 1) * t ^ (n + 1)) :=
                div_le_div₀ (by positivity) h4 (by positivity) h5
            _ = ((n : ℝ) + 1) * 2 ^ n * (s - t) * (t ^ (n + 1 + 1))⁻¹ := by
                field_simp
                ring
            _ ≤ _ := by
                have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hst0) (by positivity)
                exact mul_le_mul_of_nonneg_left this (by positivity)
        calc _ ≤ (((n : ℝ) + 1) * 2 ^ (n + 1) * (s - t) * (t ^ (n + 1 + 1))⁻¹) * rhoBar (n + 1) :=
              mul_le_mul h3 (rhoM_le _) (rhoM_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |(t ^ (n + 1))⁻¹ * (rhoM (n + 1) (s⁻¹ • w) - rhoM (n + 1) (t⁻¹ • w))| ≤
          (2 * rhoLip (n + 1)) * (s - t) * (t ^ (n + 1 + 1))⁻¹ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t ^ (n + 1))⁻¹)]
        have h3 := abs_rhoM_sub_le (d := n + 1) (s⁻¹ • w) (t⁻¹ • w)
        have h4 : ‖s⁻¹ • w - t⁻¹ • w‖ ≤ 2 * (s - t) / t := by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          have e4 : s⁻¹ - t⁻¹ = -((s - t) / (s * t)) := by field_simp; ring
          rw [e4, abs_neg, abs_of_nonneg (div_nonneg hst0 (by positivity))]
          calc (s - t) / (s * t) * ‖w‖ ≤ (s - t) / (t * t) * (2 * t) := by
                refine mul_le_mul ?_ hw2.le (norm_nonneg _) (by positivity)
                exact div_le_div_of_nonneg_left hst0 (by positivity)
                  (mul_le_mul_of_nonneg_right hts ht.le)
            _ = _ := by field_simp
        calc (t ^ (n + 1))⁻¹ * |rhoM (n + 1) (s⁻¹ • w) - rhoM (n + 1) (t⁻¹ • w)|
            ≤ (t ^ (n + 1))⁻¹ * (rhoLip (n + 1) * (2 * (s - t) / t)) :=
              mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hL)) (by positivity)
          _ = _ := by
              field_simp
              ring
      calc _ ≤ _ := add_le_add h1 h2
        _ = _ := by
            unfold cEta
            push_cast
            ring
  · rw [mollDiff_apply, mollTest_eq_zero hs (by linarith), mollTest_eq_zero ht (by linarith), sub_zero]

/-- The constant of the potential of `η^x`. -/
noncomputable def cPotDiff (d : ℕ) : ℝ := cS d * cEta d * 2 ^ (d + 1)

theorem cPotDiff_nonneg (d : ℕ) : 0 ≤ cPotDiff d := by
  have := cS_nonneg d
  have := cEta_nonneg d
  unfold cPotDiff
  positivity

/-- `|Pη^x(u)| ≤ c (s-t)/(|u-x| + t)`. -/
theorem abs_pot_mollDiff_le (hd : 1 ≤ d) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (hst : s ≤ 2 * t) (x u : Rd d) :
    |markovLogPot (mollDiff s t x) u| ≤ cPotDiff d * (s - t) / (‖u - x‖ + t) := by
  have hs : 0 < s := ht.trans_le hts
  have hst0 : 0 ≤ s - t := by linarith
  have h1 := abs_markovLogPot_le hd (isBump_mollDiff hd ht hts hst x) (by positivity) (integral_mollDiff hs ht x) u
  refine h1.trans ?_
  have hη := cS_nonneg d
  have hc := cEta_nonneg d
  have e : cS d * (cEta d * (s - t) * (t ^ (d + 1))⁻¹) * (2 * t) ^ (d + 1) = cPotDiff d * (s - t) := by
    unfold cPotDiff
    rw [mul_pow]
    have : t ^ (d + 1) ≠ 0 := (pow_pos ht _).ne'
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_left (mul_nonneg (cPotDiff_nonneg d) hst0) (by positivity) ?_
  linarith

/-- The constant of the mixed estimate. -/
noncomputable def cMix (d : ℕ) : ℝ := rhoBar d * vd d * (3 * (cS d * cEta d * 2 ^ (d + 1)))

theorem cMix_nonneg (d : ℕ) : 0 ≤ cMix d := by
  have := rhoBar_pos d
  have := vd_nonneg d
  have := cS_nonneg d
  have := cEta_nonneg d
  unfold cMix
  positivity

/-- **Lemma 4.0(c), first part, in difference form:** `|B(ρ_j(y-·), η^x)| ≤ c (s-t)/(|x-y| + t)` for `0 < j ≤ 2t`. -/
theorem abs_logCovRd_moll_mollDiff_le (hd : 1 ≤ d) {s t j : ℝ} (ht : 0 < t) (hts : t ≤ s) (hst : s ≤ 2 * t) (hj : 0 < j)
    (hj2 : j ≤ 2 * t) (x y : Rd d) :
    |logCovRd (mollTest j y) (mollDiff s t x)| ≤ cMix d * (s - t) / (‖x - y‖ + t) := by
  have hst0 : 0 ≤ s - t := by linarith
  have hS := cS_nonneg d
  have hE := cEta_nonneg d
  have hden : 0 < ‖x - y‖ + t := by positivity
  have hM : ∀ u, ‖u - y‖ < j → |markovLogPot (mollDiff s t x) u| ≤
      (3 * (cS d * cEta d * 2 ^ (d + 1))) * (s - t) / (‖x - y‖ + t) := by
    intro u hu
    have h1 := abs_pot_mollDiff_le hd ht hts hst x u
    refine h1.trans ?_
    unfold cPotDiff
    have hu2 : 0 < ‖u - x‖ + t := by positivity
    rw [div_le_div_iff₀ hu2 hden]
    have hxy : ‖x - y‖ ≤ ‖u - x‖ + ‖u - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub x u y
      rw [norm_sub_rev x u] at this
      exact this
    have h4 : ‖x - y‖ + t ≤ 3 * (‖u - x‖ + t) := by linarith [norm_nonneg (u - x)]
    have hC : 0 ≤ cS d * cEta d * 2 ^ (d + 1) * (s - t) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h4 hC
    have e : 3 * (cS d * cEta d * 2 ^ (d + 1)) * (s - t) * (‖u - x‖ + t) =
        cS d * cEta d * 2 ^ (d + 1) * (s - t) * (3 * (‖u - x‖ + t)) := by ring
    rw [e]
    exact h5
  have h1 := abs_logCovRd_le_of_pot_le (isBump_mollTest hj y) hj hM
  refine h1.trans (le_of_eq ?_)
  unfold cMix
  have : j ^ d ≠ 0 := (pow_pos hj _).ne'
  field_simp

/-- The constant of the second difference. -/
noncomputable def cSec (d : ℕ) : ℝ := cD d * cEta d ^ 2 * 4 ^ (d + 1)

theorem cSec_nonneg (d : ℕ) : 0 ≤ cSec d := by
  have := cD_nonneg d
  have := cEta_nonneg d
  unfold cSec
  positivity

/-- **Lemma 4.0(c), second part, in difference form:** `|B(η^x, η^y)| ≤ c (s-t)²/(|x-y| + t)²`. -/
theorem abs_logCovRd_mollDiff_le (hd : 1 ≤ d) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (hst : s ≤ 2 * t) (x y : Rd d) :
    |logCovRd (mollDiff s t x) (mollDiff s t y)| ≤ cSec d * (s - t) ^ 2 / (‖x - y‖ + t) ^ 2 := by
  have hs : 0 < s := ht.trans_le hts
  have hst0 : 0 ≤ s - t := by linarith
  have h1 := abs_logCovRd_le hd (isBump_mollDiff hd ht hts hst x) (isBump_mollDiff hd ht hts hst y) (by positivity)
    (integral_mollDiff hs ht x) (integral_mollDiff hs ht y)
  refine h1.trans ?_
  have e : cD d * (cEta d * (s - t) * (t ^ (d + 1))⁻¹) * (cEta d * (s - t) * (t ^ (d + 1))⁻¹) * (2 * t) ^ (2 * d + 2) =
      cSec d * (s - t) ^ 2 := by
    unfold cSec
    have h2 : (2 * t) ^ (2 * d + 2) = 4 ^ (d + 1) * (t ^ (d + 1)) ^ 2 := by
      calc (2 * t) ^ (2 * d + 2) = ((2 * t) ^ 2) ^ (d + 1) := by
            rw [← pow_mul]; congr 1
        _ = (4 * t ^ 2) ^ (d + 1) := by congr 1; ring
        _ = 4 ^ (d + 1) * (t ^ 2) ^ (d + 1) := mul_pow _ _ _
        _ = 4 ^ (d + 1) * (t ^ (d + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2]
    rw [h2]
    have : t ^ (d + 1) ≠ 0 := (pow_pos ht _).ne'
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_left (mul_nonneg (cSec_nonneg d) (by positivity)) (by positivity) ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (x - y)]) 2

/-! ### The variance, and the upper bound -/

/-- `Pρ_δ(x-·)(x + δa) = -log δ + Pρ(a)`. -/
theorem markovLogPot_mollTest_scale (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (x a : Rd d) :
    markovLogPot (mollTest δ x) (δ • a + x) = -Real.log δ + markovLogPot (rhoM d) a := by
  unfold markovLogPot
  have h1 := integral_comp_affinePt (fun v => -Real.log ‖δ • a + x - v‖ * mollTest δ x v) hδ x
  have hpow : (δ ^ d) ≠ 0 := (pow_pos hδ d).ne'
  have e1 : ∫ v, -Real.log ‖δ • a + x - v‖ * mollTest δ x v =
      δ ^ d * ∫ b, -Real.log ‖δ • a + x - (δ • b + x)‖ * mollTest δ x (δ • b + x) := by
    rw [h1]
    field_simp
  rw [e1, ← integral_const_mul]
  have hint : Integrable fun b => -Real.log ‖a - b‖ * rhoM d b := integrable_mul_log hd (rhoM d) a
  have e2 : -Real.log δ + ∫ b, -Real.log ‖a - b‖ * rhoM d b =
      ∫ b, (-Real.log δ * rhoM d b + -Real.log ‖a - b‖ * rhoM d b) := by
    rw [integral_add ((integrable_testOn (rhoM d)).const_mul _) hint, integral_const_mul, integral_rhoM, mul_one]
  rw [e2]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_point hd a] with b hb
  have hab : a - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have e3 : δ • a + x - (δ • b + x) = δ • (a - b) := by rw [smul_sub]; abel
  rw [e3, norm_smul, Real.norm_of_nonneg hδ.le, Real.log_mul hδ.ne' (norm_ne_zero_iff.2 hab),
    mollTest_apply_eq hδ]
  have e4 : δ⁻¹ • (δ • b + x - x) = b := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  rw [e4]
  field_simp
  ring

/-- `κ_ρ = B(ρ, ρ)`. -/
theorem kappaMoll_eq (d : ℕ) : kappaMoll d = logCovRd (rhoM d) (rhoM d) := by
  unfold kappaMoll logCovRd
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  simp only [rhoM]
  ring

/-- **Lemma 4.0(b):** `B(ρ_δ(x-·), ρ_δ(x-·)) = -log δ + κ_ρ`. -/
theorem logCovRd_mollTest_self (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    logCovRd (mollTest δ x) (mollTest δ x) = -Real.log δ + kappaMoll d := by
  rw [logCovRd_eq_integral_mul_pot, kappaMoll_eq, logCovRd_eq_integral_mul_pot]
  have h1 := integral_comp_affinePt (fun u => mollTest δ x u * markovLogPot (mollTest δ x) u) hδ x
  have hpow : (δ ^ d) ≠ 0 := (pow_pos hδ d).ne'
  have e1 : ∫ u, mollTest δ x u * markovLogPot (mollTest δ x) u =
      δ ^ d * ∫ a, mollTest δ x (δ • a + x) * markovLogPot (mollTest δ x) (δ • a + x) := by
    rw [h1]
    field_simp
  rw [e1, ← integral_const_mul]
  have hpc := continuous_markovLogPot hd (rhoM d)
  have hint : Integrable fun a => rhoM d a * markovLogPot (rhoM d) a :=
    ((rhoM d).continuous.mul hpc).integrable_of_hasCompactSupport (rhoM d).hasCompactSupport.mul_right
  have e2 : -Real.log δ + ∫ a, rhoM d a * markovLogPot (rhoM d) a =
      ∫ a, (-Real.log δ * rhoM d a + rhoM d a * markovLogPot (rhoM d) a) := by
    rw [integral_add ((integrable_testOn (rhoM d)).const_mul _) hint, integral_const_mul, integral_rhoM, mul_one]
  rw [e2]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [markovLogPot_mollTest_scale hd hδ, mollTest_apply_eq hδ]
  have e4 : δ⁻¹ • (δ • a + x - x) = a := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  rw [e4]
  field_simp

/-- The constant of the upper bound for the potential of a mollifier. -/
noncomputable def cPotUp (d : ℕ) : ℝ := Real.log 2 + rhoBar d * cNear d

theorem cPotUp_nonneg (d : ℕ) : 0 ≤ cPotUp d := by
  have := rhoBar_pos d
  have := cNear_nonneg d
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold cPotUp
  positivity

/-- `Pρ_δ(y-·)(u) ≤ -log(|u-y| ∨ δ) + c`. -/
theorem markovLogPot_mollTest_le (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (y u : Rd d) :
    markovLogPot (mollTest δ y) u ≤ -Real.log (max ‖u - y‖ δ) + cPotUp d := by
  have hρ := rhoBar_pos d
  have hc := cNear_nonneg d
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold cPotUp
  unfold markovLogPot
  rcases le_or_gt (2 * δ) ‖u - y‖ with hu | hu
  · have hupos : 0 < ‖u - y‖ := by linarith
    have hmax : max ‖u - y‖ δ = ‖u - y‖ := max_eq_left (by linarith)
    rw [hmax]
    have hbd : ∀ v, -Real.log ‖u - v‖ * mollTest δ y v ≤ (-Real.log ‖u - y‖ + Real.log 2) * mollTest δ y v := by
      intro v
      by_cases hv : δ ≤ ‖v - y‖
      · rw [mollTest_eq_zero hδ hv]
        simp
      · have hv' : ‖v - y‖ < δ := not_le.1 hv
        refine mul_le_mul_of_nonneg_right ?_ (mollTest_nonneg hδ y v)
        have h1 : ‖u - y‖ / 2 ≤ ‖u - v‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub u v y
          linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_div hupos.ne' (by norm_num)] at h2
        linarith
    have h3 := integral_mono (integrable_mul_log hd (mollTest δ y) u)
      ((integrable_mollTest δ y).const_mul (-Real.log ‖u - y‖ + Real.log 2)) hbd
    rw [integral_const_mul, integral_mollTest hδ, mul_one] at h3
    have h4 : 0 ≤ rhoBar d * cNear d := by positivity
    linarith
  · have hu16 : ‖u - y‖ ≤ 16 * δ := by linarith
    have hmax : max ‖u - y‖ δ ≤ 2 * δ := max_le hu.le (by linarith)
    have hmaxpos : 0 < max ‖u - y‖ δ := lt_max_of_lt_right hδ
    have h5 : -Real.log δ ≤ -Real.log (max ‖u - y‖ δ) + Real.log 2 := by
      have := Real.log_le_log hmaxpos hmax
      rw [Real.log_mul (by norm_num) hδ.ne'] at this
      linarith
    -- the near estimate, with mass one
    have e : ∫ v, -Real.log ‖u - v‖ * mollTest δ y v =
        -Real.log δ + ∫ v, -Real.log (‖u - v‖ / δ) * mollTest δ y v := by
      have i1 : Integrable fun v => -Real.log ‖u - v‖ * mollTest δ y v := integrable_mul_log hd _ u
      have i2 : Integrable fun v => Real.log δ * mollTest δ y v := (integrable_mollTest δ y).const_mul _
      have h6 : ∫ v, Real.log δ * mollTest δ y v = Real.log δ := by
        rw [integral_const_mul, integral_mollTest hδ, mul_one]
      have h7 : ∫ v, -Real.log (‖u - v‖ / δ) * mollTest δ y v =
          ∫ v, (-Real.log ‖u - v‖ * mollTest δ y v + Real.log δ * mollTest δ y v) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_ne_point hd u] with v hv
        have hv0 : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hv))
        rw [Real.log_div hv0 hδ.ne']
        ring
      rw [h7, integral_add i1 i2, h6]
      ring
    rw [e]
    have e2 : ∫ v, -Real.log (‖u - v‖ / δ) * mollTest δ y v = ∫ v in ball y δ, -Real.log (‖u - v‖ / δ) * mollTest δ y v := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
      have : δ ≤ ‖v - y‖ := by rwa [mem_ball, dist_eq_norm, not_lt] at hv
      rw [mollTest_eq_zero hδ this, mul_zero]
    have hint := integrableOn_abs_log_scaled hd hδ hu16
    have hmain := integral_abs_log_scaled_le hd hδ hu16
    have h8 : ∫ v in ball y δ, -Real.log (‖u - v‖ / δ) * mollTest δ y v ≤
        ∫ v in ball y δ, (rhoBar d * (δ ^ d)⁻¹) * |Real.log (‖u - v‖ / δ)| := by
      have hbound := norm_integral_le_of_norm_le (hint.integrable.const_mul (rhoBar d * (δ ^ d)⁻¹))
        (μ := volume.restrict (ball y δ)) (f := fun v => -Real.log (‖u - v‖ / δ) * mollTest δ y v)
        (ae_of_all _ fun v => by
          rw [norm_mul, norm_neg, Real.norm_eq_abs, mul_comm, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((isBump_mollTest hδ y).abs_le v) (abs_nonneg _))
      exact (le_abs_self _).trans hbound
    rw [integral_const_mul] at h8
    have h9 : (rhoBar d * (δ ^ d)⁻¹) * ∫ v in ball y δ, |Real.log (‖u - v‖ / δ)| ≤ rhoBar d * cNear d := by
      have hpow : 0 < δ ^ d := pow_pos hδ d
      have := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ rhoBar d * (δ ^ d)⁻¹)
      refine this.trans (le_of_eq ?_)
      field_simp
    rw [e2]
    linarith

/-- **Lemma 4.0(a), upper bound:** `B(ρ_δ(x-·), ρ_δ(y-·)) ≤ -log(|x-y| ∨ δ) + c`. -/
theorem logCovRd_mollTest_le (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (x y : Rd d) :
    logCovRd (mollTest δ x) (mollTest δ y) ≤ -Real.log (max ‖x - y‖ δ) + (cPotUp d + Real.log 2) := by
  rw [logCovRd_eq_integral_mul_pot]
  have hc := continuous_markovLogPot hd (mollTest δ y)
  have hi : Integrable fun u => mollTest δ x u * markovLogPot (mollTest δ y) u :=
    ((mollTest δ x).continuous.mul hc).integrable_of_hasCompactSupport (mollTest δ x).hasCompactSupport.mul_right
  have hbd : ∀ u, mollTest δ x u * markovLogPot (mollTest δ y) u ≤
      mollTest δ x u * (-Real.log (max ‖x - y‖ δ) + (cPotUp d + Real.log 2)) := by
    intro u
    by_cases hu : δ ≤ ‖u - x‖
    · rw [mollTest_eq_zero hδ hu]
      simp
    · refine mul_le_mul_of_nonneg_left ?_ (mollTest_nonneg hδ x u)
      have hu' : ‖u - x‖ < δ := not_le.1 hu
      have h1 := markovLogPot_mollTest_le hd hδ y u
      have hm1 : 0 < max ‖u - y‖ δ := lt_max_of_lt_right hδ
      have hm2 : 0 < max ‖x - y‖ δ := lt_max_of_lt_right hδ
      have h2 : max ‖x - y‖ δ ≤ 2 * max ‖u - y‖ δ := by
        refine max_le ?_ ?_
        · have h3 : ‖x - y‖ ≤ ‖x - u‖ + ‖u - y‖ := norm_sub_le_norm_sub_add_norm_sub x u y
          rw [norm_sub_rev x u] at h3
          have h4 := le_max_left ‖u - y‖ δ
          have h5 := le_max_right ‖u - y‖ δ
          linarith
        · have h5 := le_max_right ‖u - y‖ δ
          linarith
      have h6 := Real.log_le_log hm2 h2
      rw [Real.log_mul (by norm_num) hm1.ne'] at h6
      linarith
  have h7 := integral_mono hi ((integrable_mollTest δ x).mul_const _) hbd
  rwa [integral_mul_const, integral_mollTest hδ, one_mul] at h7

/-- The crude bound at fixed scales, for integrability. -/
theorem logCovRd_mollTest_le_crude (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Rd d) :
    logCovRd (mollTest s x) (mollTest t y) ≤ -Real.log t + cPotUp d := by
  rw [logCovRd_eq_integral_mul_pot]
  have hc := continuous_markovLogPot hd (mollTest t y)
  have hi : Integrable fun u => mollTest s x u * markovLogPot (mollTest t y) u :=
    ((mollTest s x).continuous.mul hc).integrable_of_hasCompactSupport (mollTest s x).hasCompactSupport.mul_right
  have hbd : ∀ u, mollTest s x u * markovLogPot (mollTest t y) u ≤ mollTest s x u * (-Real.log t + cPotUp d) := by
    intro u
    refine mul_le_mul_of_nonneg_left ?_ (mollTest_nonneg hs x u)
    have h1 := markovLogPot_mollTest_le hd ht y u
    have hm1 : t ≤ max ‖u - y‖ t := le_max_right _ _
    have := Real.log_le_log ht hm1
    linarith
  have h7 := integral_mono hi ((integrable_mollTest s x).mul_const _) hbd
  rwa [integral_mul_const, integral_mollTest hs, one_mul] at h7

/-! ### The term `ℓ_δ` -/

/-- `A(φ) = ∫ φ F₁`, by Fubini. -/
theorem sphA_eq_integral (hd : 2 ≤ d) (φ : TestRd d) : sphA φ = ∫ v, φ v * sphPot d v := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  obtain ⟨A, hA⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨D, hD⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Rd d)
  have hφ0 : ∀ v, D < ‖v‖ → φ v = 0 := by
    intro v hv
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have := hD hmem
    rw [mem_closedBall_zero_iff] at this
    linarith
  set f : Rd d → Rd d → ℝ := fun θ v => -Real.log ‖θ - v‖ * φ v with hf
  have hfm : Measurable (Function.uncurry f) := by
    unfold Function.uncurry
    simp only [hf]
    exact ((Real.measurable_log.comp (measurable_norm.comp (measurable_fst.sub measurable_snd))).neg).mul
      (φ.continuous.measurable.comp measurable_snd)
  have hint : Integrable (Function.uncurry f) ((unitSphereProb d).prod volume) := by
    rw [integrable_prod_iff hfm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun θ => integrable_mul_log hd1 φ θ, ?_⟩
    have hbound : ∀ᵐ θ ∂(unitSphereProb d), ‖∫ v, ‖Function.uncurry f (θ, v)‖‖ ≤
        A * ∫ w in ball (0 : Rd d) (D + 2), |Real.log ‖w‖| := by
      filter_upwards [ae_unitSphereProb_norm_le d] with θ hθ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
      have hD' : 0 ≤ D ∨ ¬ 0 ≤ D := em _
      -- pointwise: the integrand is bounded by `A |log|θ - v||` on `B(θ, D + 2)`
      have hbd : ∀ v, ‖Function.uncurry f (θ, v)‖ ≤
          A * (ball (0 : Rd d) (D + 2)).indicator (fun w => |Real.log ‖w‖|) (θ - v) := by
        intro v
        by_cases hv : D < ‖v‖
        · simp only [Function.uncurry, hf, hφ0 v hv, mul_zero, norm_zero]
          exact mul_nonneg hA0 (indicator_nonneg (fun _ _ => abs_nonneg _) _)
        · have hv' : ‖v‖ ≤ D := not_lt.1 hv
          have hmem : θ - v ∈ ball (0 : Rd d) (D + 2) := by
            rw [mem_ball_zero_iff]
            have := norm_sub_le θ v
            linarith
          rw [indicator_of_mem hmem]
          simp only [Function.uncurry, hf, norm_mul, norm_neg, Real.norm_eq_abs, mul_comm A]
          exact mul_le_mul_of_nonneg_left ((hA v)) (abs_nonneg _)
      have hIi : Integrable ((ball (0 : Rd d) (D + 2)).indicator fun w => |Real.log ‖w‖|) :=
        (integrableOn_abs_log hd1 (D + 2)).integrable_indicator isOpen_ball.measurableSet
      have h1 : Integrable fun v => (ball (0 : Rd d) (D + 2)).indicator (fun w => |Real.log ‖w‖|) (θ - v) :=
        hIi.comp_sub_left θ
      have h2 := integral_mono (((integrable_mul_log hd1 φ θ)).norm) (h1.const_mul A) hbd
      rw [integral_const_mul, integral_sub_left_eq_self (fun w => (ball (0 : Rd d) (D + 2)).indicator
        (fun w => |Real.log ‖w‖|) w) volume θ, integral_indicator isOpen_ball.measurableSet] at h2
      exact h2
    refine Integrable.of_bound ?_ _ hbound
    exact (hfm.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
  unfold sphA
  have e1 : ∀ u, markovLogPot φ u = ∫ v, f u v := fun u => rfl
  simp_rw [e1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [hf]
  rw [integral_mul_const, mul_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [norm_sub_rev θ v]

/-- `ℓ_δ` is bounded on bounded sets, uniformly in `δ ≤ 1`. -/
theorem abs_sphA_mollTest_le (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : Rd d) :
    |sphA (mollTest δ x)| ≤ 2 ^ d + Real.log (‖x‖ + 2) := by
  rw [sphA_eq_integral hd, ← Real.norm_eq_abs]
  have hbd : ∀ v, ‖mollTest δ x v * sphPot d v‖ ≤ mollTest δ x v * (2 ^ d + Real.log (‖x‖ + 2)) := by
    intro v
    rw [norm_mul, Real.norm_of_nonneg (mollTest_nonneg hδ x v), Real.norm_eq_abs]
    by_cases hv : δ ≤ ‖v - x‖
    · rw [mollTest_eq_zero hδ hv]
      simp
    · refine mul_le_mul_of_nonneg_left ?_ (mollTest_nonneg hδ x v)
      have hv' : ‖v - x‖ < δ := not_le.1 hv
      refine (abs_sphPot_le hd v).trans ?_
      have h1 : ‖v‖ + 1 ≤ ‖x‖ + 2 := by
        have := norm_le_norm_add_norm_sub' v x
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      linarith
  have h3 := norm_integral_le_of_norm_le ((integrable_mollTest δ x).mul_const _) (ae_of_all _ hbd)
  rwa [integral_mul_const, integral_mollTest hδ, one_mul] at h3

/-- `ℓ_δ → ℓ` uniformly on compacts. -/
theorem exists_abs_sphA_mollTest_sub_le (hd : 2 ≤ d) {K : Set (Rd d)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ x ∈ K, |sphA (mollTest δ x) - sphPot d x| ≤ ε := by
  have hc := continuous_sphPot hd
  obtain ⟨δ₀, hδ₀, h⟩ := exists_abs_mollFun_sub_le (f := sphPot d) isOpen_univ hK (subset_univ _)
    hc.locallyIntegrable hc.continuousOn hε
  refine ⟨δ₀, hδ₀, fun δ h1 h2 x hx => ?_⟩
  have e : sphA (mollTest δ x) = mollFun (sphPot d) δ x := sphA_eq_integral hd _
  rw [e]
  exact h δ h1 h2 x hx

end GMCTilings
