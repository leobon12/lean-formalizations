import HigherDimLFPP.Field.OscBlock

/-! The expected supremum on a fixed cutoff-sized ball. This extracts
the chaining application used in `Osc.block_tail`; it does not bound the
absolute field, so its constant is independent of the point variance. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open HigherDimLFPP

namespace PositiveQMetric

/-- The mean supremum of a centered band field on a cutoff-sized ball is
bounded independently of the width of the scale band. -/
theorem band_local_sup_mean
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {κ : Rd d → ℝ} {a b : ℝ} (ha : 0 < a)
    {H : Rd d → Ω → ℝ} (hH : IsBandVersion P W κ a b H)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ z w : Rd d,
      ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2)
    (g : Rd d) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω => ⨆ z : closedBall g (r * a), H z ω) P ∧
      ∫ ω, (⨆ z : closedBall g (r * a), H z ω) ∂P ≤ Osc.blockConst d L r := by
  let K := closedBall g (r * a)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall g _)
  have : Nonempty K := ⟨⟨g, mem_closedBall_self (by positivity)⟩⟩
  let X : K → Ω → ℝ := fun z ω => H z ω
  have hX : IsGaussianProcess X P := (hH.isGaussianProcess hW).comp_right Subtype.val
  have h0 : ∀ z, ∫ ω, X z ω ∂P = 0 := fun z => hH.integral_eq_zero hW z
  have hc : ∀ ω, Continuous fun z => X z ω := fun ω =>
    (hH.continuous ω).comp continuous_subtype_val
  refine LQGMetric.SupTail.integrable_iSup_of_continuous hX hc ?_
  intro n t
  have hnorm : ∀ z : K, ‖(z : Rd d) - g‖ ≤ r * a := fun z => by
    simpa only [K, mem_closedBall, dist_eq_norm] using z.property
  have hdiam : ∀ z w : K, ‖(z : Rd d) - w‖ ≤ 2 * r * a := fun z w => by
    calc
      ‖(z : Rd d) - w‖ = ‖((z : Rd d) - g) - ((w : Rd d) - g)‖ := by
        rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(z : Rd d) - g‖ + ‖(w : Rd d) - g‖ := norm_sub_le _ _
      _ ≤ 2 * r * a := by linarith [hnorm z, hnorm w]
  have h := LQGMetric.SupTail.integral_iSup_family_le hX h0
    (n := n + 1) (d := d) (Nat.succ_pos n) t
    (fun z => WithLp.ofLp (z : Rd d))
    (L := Real.sqrt (2 * r * L * Real.sqrt (d : ℝ) / a))
    (a := 2 * r * a) (Real.sqrt_nonneg _)
    (fun i j => (Osc.norm_ofLp_sub_le _ _).trans (hdiam _ _)) (fun i j => ?_)
  · rwa [Osc.chain_identity hL0 hr ha] at h
  · dsimp only [X]
    rw [Osc.integral_sub_sq hH hW]
    exact (hL _ _).trans (Osc.incr_le_chain hL0 hr ha (hdiam _ _))

end PositiveQMetric

#print axioms PositiveQMetric.band_local_sup_mean
