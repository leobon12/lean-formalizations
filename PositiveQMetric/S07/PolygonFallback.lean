import PositiveQMetric.S07.Inputs
import HigherDimLFPP.Paths.DistOn

/-!
# The fixed buffered polygon fallback

SV-07.7, the fallback in Lemma 4.5 carried into (7.4), paper text
lines 1164–1171 and 1551–1553. The bound uses the actual prescribed
polygon in its actual internal domain, uniformly over the fixed family.
-/

noncomputable section
open Set

namespace PositiveQMetric

theorem buffered_family_distance_le_sup {d : ℕ} {ι : Type*}
    (Γ : E22BufferedFamily d ι) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (φ : C(Space d, ℝ)) (g : ι) :
    HigherDimLFPP.PcwJoined (Γ.domain g) (Γ.x g) (Γ.y g) ∧
      HigherDimLFPP.lfppDistOn ξ φ (Γ.domain g) (Γ.x g) (Γ.y g) ≤
        (2 * Γ.R * Γ.segments) * Real.exp (ξ * s07_globalSup φ Γ.R) := by
  have hseg : ∀ j < Γ.segments, Set.MapsTo
      (HigherDimLFPP.segPath (Γ.vertex g j) (Γ.vertex g (j + 1))) (Icc 0 1) (Γ.domain g) := by
    intro j hj t ht
    have h := Γ.buffer g j hj t ht
    have hm : AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t ∈
        Metric.ball (AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t) Γ.clearance :=
      Metric.mem_ball_self Γ.clearance_pos
    simpa only [AffineMap.lineMap_apply_module', HigherDimLFPP.segPath, add_comm] using h hm
  have hjoin : ∀ j < Γ.segments, HigherDimLFPP.PcwJoined (Γ.domain g)
      (Γ.vertex g j) (Γ.vertex g (j + 1)) := fun j hj =>
    ⟨_, HigherDimLFPP.isPcwC1Path_segPath _ _, hseg j hj⟩
  have hjoins : ∀ n ≤ Γ.segments, HigherDimLFPP.PcwJoined (Γ.domain g)
      (Γ.vertex g 0) (Γ.vertex g n) := by
    intro n hn
    induction n with
    | zero =>
        exact HigherDimLFPP.PcwJoined.refl ((hjoin 0 Γ.segments_pos).mem_left)
    | succ n ih => exact (ih (by omega)).trans (hjoin n (by omega))
  have hsup : ∀ z ∈ Γ.domain g, φ z ≤ s07_globalSup φ Γ.R := by
    letI : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) Γ.R) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box _ _)
    intro z hz
    have hzbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) Γ.R := by
      intro i
      simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using
        (PiLp.norm_apply_le z i).trans (Γ.bounded g z hz)
    exact le_ciSup ((isCompact_range
      (φ.continuous.comp continuous_subtype_val : Continuous
        (fun w : HigherDimLFPP.Osc.box (0 : Space d) Γ.R => φ w))).bddAbove) ⟨z, hzbox⟩
  have hstep : ∀ j < Γ.segments,
      HigherDimLFPP.lfppDistOn ξ φ (Γ.domain g)
        (Γ.vertex g j) (Γ.vertex g (j + 1)) ≤
          Real.exp (ξ * s07_globalSup φ Γ.R) * (2 * Γ.R) := by
    intro j hj
    have hl := HigherDimLFPP.lfppDistOn_le_of_segment φ.continuous (hseg j hj)
      (fun t ht => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hsup _ (hseg j hj ht)) hξ))
    apply hl.trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    nlinarith [norm_sub_le (Γ.vertex g (j + 1)) (Γ.vertex g j),
      Γ.bounded g _ (hjoin j hj).mem_right, Γ.bounded g _ (hjoin j hj).mem_left]
  have hsum := HigherDimLFPP.lfppDistOn_le_sum (ζ := ξ) φ.continuous (Γ.vertex g)
    (fun _ => Γ.domain g) (fun _ => Set.Subset.refl _) Γ.segments hjoin
  rw [Γ.start, Γ.finish] at hsum
  have hfulljoin := hjoins Γ.segments le_rfl
  rw [Γ.start, Γ.finish] at hfulljoin
  refine ⟨hfulljoin, hsum.trans ?_⟩
  calc
    _ ≤ ∑ _j ∈ Finset.range Γ.segments,
        Real.exp (ξ * s07_globalSup φ Γ.R) * (2 * Γ.R) :=
      Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)
    _ = (2 * Γ.R * Γ.segments) * Real.exp (ξ * s07_globalSup φ Γ.R) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end PositiveQMetric
