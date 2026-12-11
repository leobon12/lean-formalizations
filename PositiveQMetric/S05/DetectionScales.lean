import PositiveQMetric.S03.Inputs
import HigherDimLFPP.Perc.Clusters
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Fixed geometric constants for fine-shell detection

SV-05.4, the bad-chain estimate in the proof of Lemma 5.2,
paper text lines 1237–1244 (PDF p. 23). Taking the lattice span to be
`2^(ell-h)` removes floor errors; `h` is chosen once from the macroscopic
width and the fixed reference-shell radius.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace PositiveQMetric

theorem rscale_mul_two_pow (n : ℕ) : rscale n * (2 : ℝ) ^ n = 1 := by
  simp only [rscale, inv_pow, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0)]

theorem rscale_antitone : Antitone rscale := by
  intro n m hnm
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hnm

theorem rscale_mul_span {h ell : ℕ} (hhe : h ≤ ell) :
    rscale ell * (2 : ℝ) ^ (ell - h) = rscale h := by
  have he : ell = h + (ell - h) := by omega
  calc
    _ = ((2 : ℝ)⁻¹ ^ h * (2 : ℝ)⁻¹ ^ (ell - h)) * (2 : ℝ) ^ (ell - h) := by
      rw [rscale, ← pow_add, ← he]
    _ = rscale h := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow,
        mul_one, rscale]

theorem exists_detection_scale {R w : ℝ} (hR : 0 < R) (hw : 0 < w) :
    ∃ h : ℕ, ∀ ell : ℕ, h ≤ ell →
      (((2 ^ (ell - h) : ℕ) : ℝ) + 2) * rscale ell < w / 3 ∧
      (2 * R + 1) * rscale ell < 2 * w / 3 := by
  have ht : Tendsto rscale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heps : 0 < min (w / 9) (2 * w / (3 * (2 * R + 1))) := by positivity
  obtain ⟨h, hh⟩ := eventually_atTop.mp (ht.eventually_lt_const heps)
  refine ⟨h, fun ell hell => ?_⟩
  have hhsmall := hh h le_rfl
  have hs := rscale_antitone hell
  have hspan := rscale_mul_span hell
  have hh₁ := lt_of_lt_of_le hhsmall (min_le_left _ _)
  have hh₂ := lt_of_lt_of_le hhsmall (min_le_right _ _)
  constructor
  · push_cast
    nlinarith
  · have hden : 0 < 3 * (2 * R + 1) := by positivity
    have hmul := (lt_div_iff₀ hden).mp hh₂
    nlinarith

/-- Exact conversion of the lattice Peierls bound to the source's
`C 2^(d ell) exp(-c 2^ell)` form. -/
theorem detection_peierls_bound (d M : ℕ) {h ell : ℕ} (hhe : h ≤ ell) :
    (2 * ((M * 2 ^ ell : ℕ) : ℝ) + 1) ^ d *
        ((2 : ℝ)⁻¹) ^ (2 ^ (ell - h) : ℕ) ≤
      (2 * (M : ℝ) + 1) ^ d *
        Real.exp ((d : ℝ) * ell * Real.log 2 -
          (Real.log 2 * rscale h) * (2 : ℝ) ^ ell) := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ ell := one_le_pow₀ (by norm_num)
  have hbase : 2 * ((M * 2 ^ ell : ℕ) : ℝ) + 1 ≤
      (2 * (M : ℝ) + 1) * (2 : ℝ) ^ ell := by push_cast; nlinarith
  have hcard : (2 * ((M * 2 ^ ell : ℕ) : ℝ) + 1) ^ d ≤
      (2 * (M : ℝ) + 1) ^ d * (2 : ℝ) ^ (d * ell) := by
    have h := pow_le_pow_left₀ (by positivity) hbase d
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm ell d] using h
  have hspan : (2 : ℝ) ^ (ell - h) = rscale h * (2 : ℝ) ^ ell := by
    calc
      (2 : ℝ) ^ (ell - h) = (rscale ell * (2 : ℝ) ^ ell) * (2 : ℝ) ^ (ell - h) := by
        rw [rscale_mul_two_pow, one_mul]
      _ = (rscale ell * (2 : ℝ) ^ (ell - h)) * (2 : ℝ) ^ ell := by ring
      _ = rscale h * (2 : ℝ) ^ ell := by rw [rscale_mul_span hhe]
  have hexp : ((2 : ℝ)⁻¹) ^ (2 ^ (ell - h) : ℕ) =
      Real.exp (-(Real.log 2 * rscale h) * (2 : ℝ) ^ ell) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹), ← Real.exp_nat_mul, Real.log_inv]
    push_cast
    rw [hspan]
    congr 1
    ring
  rw [hexp]
  calc
    _ ≤ ((2 * (M : ℝ) + 1) ^ d * (2 : ℝ) ^ (d * ell)) *
        Real.exp (-(Real.log 2 * rscale h) * (2 : ℝ) ^ ell) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = _ := by
      have h1 : Real.exp ((d : ℝ) * ell * Real.log 2) = (2 : ℝ) ^ (d * ell) := by
        rw [show (d : ℝ) * ell * Real.log 2 = ((d * ell : ℕ) : ℝ) * Real.log 2 by
          push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have h2 : Real.exp (-(Real.log 2 * rscale h) * (2 : ℝ) ^ ell) =
          (Real.exp (Real.log 2 * rscale h * (2 : ℝ) ^ ell))⁻¹ := by
        rw [← Real.exp_neg]
        ring_nf
      rw [Real.exp_sub, h1, h2]
      ring

end PositiveQMetric

#print axioms PositiveQMetric.exists_detection_scale
#print axioms PositiveQMetric.detection_peierls_bound
