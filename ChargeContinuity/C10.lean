import ChargeContinuity.C10Main
import ChargeContinuity.SkelCB

/-!
# The statement for `StC11`

`stC10 : Skel.StC10 d`, from `tilting` with `k = 0`, the balls of the two sites, `δ = 1`. `SkelCB` is imported for the name of the statement only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C10

variable {d : ℕ} [NeZero d]

/-- the other end of a unit edge from the site `0`: a nonzero site of level `0` or `1` -/
theorem edge_facts {k' : ℕ} {i' : Zd d} (h : Skel.IsEdge 0 0 k' i') : k' ≤ 1 ∧ ∃ j, 1 ≤ |i' j| := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · refine ⟨zero_le_one, ?_⟩
    by_contra hn
    push Not at hn
    have h1 : ∑ j, |(0 : Zd d) j - i' j| = 0 := Finset.sum_eq_zero fun j _ => by
      rw [Pi.zero_apply, zero_sub, abs_neg]; exact le_antisymm (Int.lt_add_one_iff.1 (hn j)) (abs_nonneg _)
    exact zero_ne_one (h1.symm.trans h)
  · exact ⟨le_rfl, 0, by simp [Skel.child, Skel.e1]⟩

/-- the two balls of a unit edge have distance at least `1` -/
theorem edge_sep {k' : ℕ} {i' : Zd d} (h : Skel.IsEdge 0 0 k' i') : ∀ z ∈ Skel.sball 0 (0 : Zd d), ∀ z' ∈ Skel.sball k' i', 1 ≤ ‖z - z'‖ := by
  intro z hz z' hz'
  obtain ⟨hk, j, hj⟩ := edge_facts h
  have h1 : Skel.msh k' ≤ 1 := Skel.msh_le_one k'
  have h2 : 1 / 2 ≤ Skel.msh k' := by
    have h3 : (2 : ℝ)⁻¹ ^ 1 ≤ (2 : ℝ)⁻¹ ^ k' := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    rw [Skel.msh]; linarith
  have h0 : Skel.sctr 0 (0 : Zd d) = 0 := HigherDimLFPP.DGZ.latPt_zero _
  rw [Skel.sball, h0, mem_closedBall_zero_iff, Skel.msh_zero] at hz
  rw [Skel.sball, Metric.mem_closedBall, dist_eq_norm] at hz'
  have h4 : 4 ≤ ‖Skel.sctr k' i'‖ := by
    refine le_trans ?_ (PiLp.norm_apply_le (Skel.sctr k' i') j)
    rw [Skel.sctr, HigherDimLFPP.DGZ.latPt_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
    have h5 : (1 : ℝ) ≤ |(i' j : ℝ)| := by exact_mod_cast hj
    nlinarith
  have h6 : ‖Skel.sctr k' i'‖ ≤ ‖z' - Skel.sctr k' i'‖ + ‖z - z'‖ + ‖z‖ := by
    have e : Skel.sctr k' i' = -(z' - Skel.sctr k' i') + -(z - z') + z := by abel
    calc ‖Skel.sctr k' i'‖ = ‖-(z' - Skel.sctr k' i') + -(z - z') + z‖ := congrArg _ e
      _ ≤ _ := norm_add₃_le.trans_eq (by rw [norm_neg, norm_neg])
  linarith

/-- **`StC10`, tilting at finite depth**, for the unit edges. -/
theorem stC10 (d : ℕ) [NeZero d] : Skel.StC10 d := by
  intro _ K β h0 h1
  obtain ⟨C, hC, H⟩ := tilting K (CanHi.sq_lt_of_lt_sqrt h0 h1) one_pos
  set V : ℝ≥0∞ := volume (Metric.closedBall (0 : Space d) 1)
  have hV0 : 0 < V := Metric.measure_closedBall_pos _ _ one_pos
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨C * (V.toReal * V.toReal), mul_pos hC (mul_pos (ENNReal.toReal_pos hV0.ne' hV) (ENNReal.toReal_pos hV0.ne' hV)), ?_⟩
  intro t χ D _ hD Ω _ P S k' i' he c p a₀ _ hp ha₀ hyp
  have hr : ∀ k : ℕ, 0 < Skel.msh k / 32 := fun k => by have := Skel.msh_pos k; positivity
  have hfr : ∀ (k : ℕ) (i : Zd d), volume (frontier (Skel.sball k i)) = 0 := fun k i => by
    rw [Skel.sball, frontier_closedBall _ (hr k).ne']; exact Measure.addHaar_sphere _ _ _
  have hvol : ∀ (k : ℕ) (i : Zd d), volume (Skel.sball k i) ≤ V := fun k i => by
    rw [Skel.sball, Measure.addHaar_closedBall_center]
    exact measure_mono (Metric.closedBall_subset_closedBall (by linarith [Skel.msh_le_one k]))
  have h2 := H hD S 0 k' (A := Skel.sball 0 (0 : Zd d)) (A' := Skel.sball k' i') (F := Metric.closedBall (Skel.sctr 0 (0 : Zd d)) (Skel.L0 d)) Metric.isBounded_closedBall Metric.isBounded_closedBall (hfr _ _) (hfr _ _)
    (edge_sep he) (isCompact_closedBall _ _) (ENNReal.ofReal c) (ENNReal.ofReal p) fun a₁ ha₁ => ⟨min a₁ a₀, ⟨lt_min ha₁ ha₀, min_le_left _ _⟩, fun z hz z' hz' => by
      have h3 := hyp z hz z' hz' (min a₁ a₀) ⟨lt_min ha₁ ha₀, min_le_right _ _⟩
      simp only [Skel.Off, not_le] at h3
      exact h3⟩
  refine h2.trans ((mul_le_mul_right (mul_le_mul' (hvol _ _) (hvol _ _)) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV]
  ring

end ChargeContinuity.C10
