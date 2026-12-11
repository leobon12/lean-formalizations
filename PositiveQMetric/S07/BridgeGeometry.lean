import PositiveQMetric.S07.Envelopes
import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Field.OscBlock
import HigherDimLFPP.Paths.Compare
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Internal geometry for deterministic short bridges

SV-07.14–15, Lemma 7.5/(7.7), paper text lines 1626–1646.
These are genuine internal-distance statements: every use of a real
path infimum retains a joined-path proof in the smaller domain.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace PositiveQMetric

theorem pow2_neg_nat (n : ℕ) : pow2 (-(n : ℝ)) = (2 : ℝ)⁻¹ ^ n := by
  simp only [pow2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

/-- A single dyadic buffer depth works at every point of a fixed compact set. -/
theorem compact_local_cubes_inside {d : ℕ} {V0 : Set (Space d)}
    (hcompact : IsCompact V0) (hinside : V0 ⊆ HigherDimLFPP.cube d)
    {L : ℝ} (hL : 0 < L) :
    ∃ k0 : ℕ, ∀ k ≥ k0, ∀ x ∈ V0,
      HigherDimLFPP.Osc.box x (L * pow2 (-(k : ℝ))) ⊆ HigherDimLFPP.cube d := by
  obtain ⟨δ, hδ, hbuffer⟩ := hcompact.exists_cthickening_subset_open
    (HigherDimLFPP.isOpen_cube d) hinside
  have hr : Tendsto (fun k : ℕ => pow2 (-(k : ℝ))) atTop (𝓝 0) := by
    simp_rw [pow2_neg_nat]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim := hr.const_mul (Real.sqrt (d : ℝ) * L)
  simp only [mul_zero] at hlim
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hlim.eventually_lt_const hδ)
  refine ⟨k0, fun k hk x hx z hz => hbuffer ?_⟩
  apply Metric.mem_cthickening_of_dist_le z x δ V0 hx
  rw [dist_eq_norm]
  exact (HigherDimLFPP.Osc.norm_sub_le_of_mem_box
    (mul_pos hL (pow2_pos _)).le hz).trans (by nlinarith [hk0 k hk])

/-- Restricting to a local buffered domain, then splitting the density,
gives the pathwise comparison used before the coarse/fine moment product. -/
theorem internal_distance_le_coarse_times_fine {d : ℕ} {ξ S : ℝ}
    (hξ : 0 ≤ ξ) {G F : Space d → ℝ} (hG : Continuous G) (hF : Continuous F)
    {V U : Set (Space d)} {x y : Space d} (hVU : V ⊆ U)
    (hjoin : HigherDimLFPP.PcwJoined V x y) (hcoarse : ∀ z ∈ V, G z ≤ S) :
    HigherDimLFPP.lfppDistOn ξ (G + F) U x y ≤
      Real.exp (ξ * S) * HigherDimLFPP.lfppDistOn ξ F V x y := by
  apply (HigherDimLFPP.lfppDistOn_mono hVU hjoin).trans
  apply HigherDimLFPP.lfppDistOn_le_mul_of_exp_le (hG.add hF) hF (Real.exp_pos _).le
  intro z hz
  rw [Pi.add_apply, mul_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcoarse z hz) hξ)) (Real.exp_pos _).le

/-- The below-cutoff segment stays in the requested domain. -/
theorem internal_distance_le_segment_sup {d : ℕ} {ξ S : ℝ} (hξ : 0 ≤ ξ)
    {φ : Space d → ℝ} (hφ : Continuous φ) {U : Set (Space d)} {x y : Space d}
    (hseg : MapsTo (HigherDimLFPP.segPath x y) (Icc 0 1) U)
    (hsup : ∀ t ∈ Icc (0 : ℝ) 1, φ (HigherDimLFPP.segPath x y t) ≤ S) :
    HigherDimLFPP.lfppDistOn ξ φ U x y ≤ Real.exp (ξ * S) * dist x y := by
  simpa only [dist_eq_norm, norm_sub_rev] using
    HigherDimLFPP.lfppDistOn_le_of_segment hφ hseg (fun t ht =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsup t ht) hξ))

end PositiveQMetric
