import LBMHigherDim.GMC.L1Phase.FirstMoment
import LBMHigherDim.GMC.Ident.Support

/-!
# Full support of the canonical GMC for every subcritical parameter (packet LBM-GMC1)

Blueprint L1, Proposition L1.19 (GMC-8) for `α² < 2d`: the named input (N4) `CanonFullSupportInput d α`
(`canonFullSupportInput_of_sq_lt_two_mul`). Same proof as GMC2B's `canonFullSupportInput_of_sq_lt`: GMC2B's
Kolmogorov 0–1 law (`IsCovField.measure_seqGMC_eq_zero_or_one`, every real `γ`) and the first moment
`E Ψ_α(h)(U) = ∫_U w_α > 0`, now available in the `L¹` phase (`lintegral_canonGMC_apply_of_sq_lt_two_mul`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- **The named input (N4), Proposition L1.19 (GMC-8), every `α² < 2d`**: a.s. `Ψ_α(h)(U) > 0` for every nonempty open
`U`. -/
theorem canonFullSupportInput_of_sq_lt_two_mul (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < 2 * d) : CanonFullSupportInput.{u} d α := by
  intro Ω _ P _ h hh
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  have key : ∀ U : Set (Rd d), IsOpen U → U.Nonempty → ∀ᵐ ω ∂P, 0 < canonGMC α (h ω) U := by
    intro U hU hne
    have hrel : ∀ᵐ ω ∂P, (canonGMC α (h ω) U = 0 ↔ seqGMC d α (fun i => h ω (gsTest d i)) U = 0) := by
      filter_upwards [hh.2] with ω hω
      rw [canonGMC_of_sphereAvg_eq_zero α hω, withDensity_apply_eq_zero'
        (measurable_gmcWeight d α).ennreal_ofReal.aemeasurable, ← wickGMC_eq_seqGMC]
      have e : {x | ENNReal.ofReal (gmcWeight d α x) ≠ 0} = univ := by
        ext x
        simp only [mem_setOf_eq, mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact gmcWeight_pos d α x
      rw [e, univ_inter]
    have hF : Measurable fun ω => seqGMC d α (fun i => h ω (gsTest d i)) U :=
      ((Measure.measurable_coe hU.measurableSet).comp (measurable_seqGMC α)).comp
        (measurable_pi_iff.2 fun i => hc.measurable_eval _)
    have hS : MeasurableSet {ω | seqGMC d α (fun i => h ω (gsTest d i)) U = 0} := hF (measurableSet_singleton 0)
    rcases hc.measure_seqGMC_eq_zero_or_one hd α hU.measurableSet with h0 | h1
    · have hne' : ∀ᵐ ω ∂P, seqGMC d α (fun i => h ω (gsTest d i)) U ≠ 0 := by
        rw [ae_iff]
        simpa only [ne_eq, not_not] using h0
      filter_upwards [hne', hrel] with ω h1 h2
      exact pos_iff_ne_zero.2 fun h3 => h1 (h2.1 h3)
    · exfalso
      have hae : ∀ᵐ ω ∂P, seqGMC d α (fun i => h ω (gsTest d i)) U = 0 := by
        rw [ae_iff]
        have := (prob_compl_eq_zero_iff hS).2 h1
        simpa only [compl_setOf] using this
      have hΨU : Measurable fun ω => canonGMC α (h ω) U :=
        (Measure.measurable_coe hU.measurableSet).comp ((measurable_canonGMC' α).comp hc.measurable)
      have h2 : ∫⁻ ω, canonGMC α (h ω) U ∂P = 0 := by
        rw [lintegral_eq_zero_iff hΨU]
        filter_upwards [hae, hrel] with ω h3 h4
        exact h4.2 h3
      rw [lintegral_canonGMC_apply_of_sq_lt_two_mul hd hα hh hU.measurableSet,
        setLIntegral_eq_zero_iff hU.measurableSet (measurable_gmcWeight d α).ennreal_ofReal] at h2
      have h3 : volume U = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [h2] with x hx hxU
        exact (ENNReal.ofReal_pos.2 (gmcWeight_pos d α x)).ne' (hx hxU)
      exact (hU.measure_pos volume hne).ne' h3
  set z : ℕ → Rd d := TopologicalSpace.denseSeq (Rd d)
  have hball : ∀ᵐ ω ∂P, ∀ k m : ℕ, 0 < canonGMC α (h ω) (Metric.ball (z k) (1 / ((m : ℝ) + 1))) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun m =>
      key _ Metric.isOpen_ball (Metric.nonempty_ball.2 (by positivity))
  filter_upwards [hball] with ω hω U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt x
    (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  have hsub : Metric.ball (z k) (1 / ((m : ℝ) + 1)) ⊆ U := by
    intro y hy
    refine hεU ?_
    rw [Metric.mem_ball] at hy ⊢
    have := dist_triangle y (z k) x
    rw [dist_comm (z k) x] at this
    linarith
  exact (hω k m).trans_le (measure_mono hsub)

end LBMHigherDim
