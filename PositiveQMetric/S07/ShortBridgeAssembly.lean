import PositiveQMetric.S07.BridgeArithmetic
import PositiveQMetric.S07.BridgeGeometry
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Assembly of the two short-bridge regimes

SV-07.15, Lemma 7.5/(7.7), paper text lines 1638–1646. This is the
final deterministic assembly helper. Its scale-bound premises are explicit
local proof obligations from SV-07.14 and the below-cutoff segment estimate;
this module does not assume them as properties of an arbitrary metric model.
-/

noncomputable section
open MeasureTheory Set

namespace PositiveQMetric

theorem exists_dyadic_distance_scale {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ k : ℕ, pow2 (-(k : ℝ)) ≤ h ∧ h < pow2 (-(k : ℝ) + 1) := by
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hh hh1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hp : ∀ j : ℕ, (1 / 2 : ℝ) ^ j = pow2 (-(j : ℝ)) := by
    intro j
    rw [pow2_neg_nat]
    norm_num
  rw [hp] at hhi
  rw [hp] at hlo
  by_cases heq : h = pow2 (-(k : ℝ))
  · refine ⟨k, heq.ge, ?_⟩
    rw [heq, pow2_add]
    have hp2 : pow2 1 = 2 := by norm_num [pow2]
    rw [hp2]
    nlinarith [pow2_pos (-(k : ℝ))]
  · refine ⟨k + 1, hlo.le, ?_⟩
    have he : -((k + 1 : ℕ) : ℝ) + 1 = -(k : ℝ) := by push_cast; ring
    rw [he]
    exact hhi.lt_of_ne heq

/-- Assemble the actual normalized LFPP integrals once the two local scale
estimates and the separated buffered-family bound have been proved. -/
theorem deterministic_short_bridges_of_scale_bounds
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Space d → Ω → ℝ) (ξ : ℝ) (B : ℕ → ℝ)
    {V0 : Set (Space d)} {p κ C H : ℝ} (hp : 0 < p) (hκ : 0 < κ)
    (hC : 0 < C) (hH : 0 < H) (k0 : ℕ)
    (hzero : ∀ n x, x ∈ V0 →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X n z ω)
        (HigherDimLFPP.cube d) x x / B n) ^ p ∂P) = 0)
    (hnear : ∀ n k : ℕ, k0 ≤ k → k ≤ n → ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k : ℝ)) ≤ dist x y → dist x y < pow2 (-(k : ℝ) + 1) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X n z ω)
        (HigherDimLFPP.cube d) x y / B n) ^ p ∂P) ≤ C * pow2 (-κ * k))
    (hbelow : ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
      dist x y ≤ pow2 (-(n : ℝ)) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X n z ω)
        (HigherDimLFPP.cube d) x y / B n) ^ p ∂P) ≤
          C * (dist x y) ^ p * pow2 ((p - κ) * n))
    (hfar : ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k0 : ℝ)) ≤ dist x y →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X n z ω)
        (HigherDimLFPP.cube d) x y / B n) ^ p ∂P) ≤ H) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X n z ω)
        (HigherDimLFPP.cube d) x y / B n) ^ p ∂P) ≤ M * (dist x y) ^ min p κ := by
  let β := min p κ
  have hβ : 0 < β := lt_min hp hκ
  let h0 := pow2 (-(k0 : ℝ))
  let M := max C (H / h0 ^ β)
  have h0pos : 0 < h0 := pow2_pos _
  have hM : 0 < M := hC.trans_le (le_max_left _ _)
  refine ⟨M, hM, fun n x hx y hy => ?_⟩
  by_cases hxy : x = y
  · subst y
    rw [hzero n x hx, dist_self, Real.zero_rpow hβ.ne', mul_zero]
  have hh : 0 < dist x y := dist_pos.mpr hxy
  have hpower0 : 0 ≤ (dist x y) ^ β := (Real.rpow_pos_of_pos hh β).le
  by_cases hfarxy : h0 ≤ dist x y
  · calc
      _ ≤ H := hfar n x hx y hy hfarxy
      _ = (H / h0 ^ β) * h0 ^ β := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos h0pos β).ne').symm
      _ ≤ (H / h0 ^ β) * (dist x y) ^ β := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow h0pos.le hfarxy hβ.le) (div_pos hH (Real.rpow_pos_of_pos h0pos β)).le
      _ ≤ M * (dist x y) ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) hpower0
  · have hsmall : dist x y < h0 := lt_of_not_ge hfarxy
    have h01 : h0 ≤ 1 := by
      simpa using pow2_mono (neg_nonpos.mpr (Nat.cast_nonneg k0))
    have hh1 : dist x y ≤ 1 := hsmall.le.trans h01
    obtain ⟨k, hklo, hkhi⟩ := exists_dyadic_distance_scale hh hh1
    have hkk0 : k0 ≤ k := by
      by_contra h
      have hle : pow2 (-(k0 : ℝ)) ≤ pow2 (-(k : ℝ)) :=
        pow2_mono (neg_le_neg (Nat.cast_le.mpr (by omega)))
      exact (not_le_of_gt hsmall) (hle.trans hklo)
    by_cases hkn : k ≤ n
    · exact (hnear n k hkk0 hkn x hx y hy hklo hkhi).trans
        ((mul_le_mul_of_nonneg_left (bridge_power_at_scale hh hh1 hκ k hklo) hC.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hpower0))
    · have hhn : dist x y ≤ pow2 (-(n : ℝ)) := by
        apply hkhi.le.trans
        apply pow2_mono
        have hnk : (n : ℝ) + 1 ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
        linarith
      have hnum := bridge_power_below_cutoff (p := p) (κ := κ) hh n hhn
      calc
        _ ≤ C * (dist x y) ^ p * pow2 ((p - κ) * n) := hbelow n x hx y hy hhn
        _ ≤ C * (dist x y) ^ β := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnum hC.le
        _ ≤ M * (dist x y) ^ β := mul_le_mul_of_nonneg_right (le_max_left _ _) hpower0

end PositiveQMetric
