import LBMHigherDim.GMC.L2Phase

/-!
# The first moment of the canonical map on Borel sets (blueprint L1, Theorem L1.7(iii); GMCInput "first moment")

For `α² < d` and every normalized LGF `h`: `E Ψ_α(h)(A) = ∫_A w_α dx` for every Borel `A` (`lintegral_canonGMC_apply`). Proof:
the intensity measure `ν = P.bind (Ψ_α ∘ h)` and `w_α dx` agree on nonnegative `C_c` functions (`integral_integral_canonGMC`),
hence are equal (Riesz uniqueness, `Measure.ext_of_integral_eq_on_compactlySupported`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

instance isLocallyFiniteMeasure_wickGMC (γ : ℝ) (g : DistRd d) : IsLocallyFiniteMeasure (wickGMC γ g) := by
  rw [wickGMC_eq_vagueLim]
  infer_instance

theorem isLocallyFiniteMeasure_smul_ofReal (c : ℝ) (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (ENNReal.ofReal c • μ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  exact ⟨s, hs, by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμs⟩

/-- `Ψ_α(g)` is locally finite (`d ≥ 2`). -/
theorem isLocallyFiniteMeasure_canonGMC (hd : 2 ≤ d) (α : ℝ) (g : DistRd d) :
    IsLocallyFiniteMeasure (canonGMC α g) := by
  unfold canonGMC
  have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := wickGMC α (addConst g (-sphereAvg g 1 0)))
    (continuous_gmcWeight hd α)
  exact isLocallyFiniteMeasure_smul_ofReal _ _

/-- **First moment on Borel sets**: `E Ψ_α(h)(A) = ∫_A w_α` for `α² < d` (Theorem L1.7(iii); GMCInput). -/
theorem lintegral_canonGMC_apply (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {A : Set (Rd d)}
    (hA : MeasurableSet A) :
    ∫⁻ ω, canonGMC α (h ω) A ∂P = ∫⁻ x in A, ENNReal.ofReal (gmcWeight d α x) := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  have hmeas : Measurable fun ω => canonGMC α (h ω) := (measurable_canonGMC' α).comp hh.1.measurable
  set ν : Measure (Rd d) := P.bind fun ω => canonGMC α (h ω) with hν
  set μw : Measure (Rd d) := volume.withDensity fun x => ENNReal.ofReal (gmcWeight d α x) with hμw
  have hw := continuous_gmcWeight hd α
  -- nonnegative `C_c` functions
  have key : ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂ν = ∫⁻ x, ENNReal.ofReal (f x) ∂μw := by
    intro f hf hfc hf0
    have hF : Continuous fun x => f x * gmcWeight d α x := hf.mul hw
    have hFc : HasCompactSupport fun x => f x * gmcWeight d α x := hfc.mul_right
    have hF0 : ∀ x, 0 ≤ f x * gmcWeight d α x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d α x).le
    -- integrability of `ω ↦ ∫ f dΨ_α(h ω)`
    have hae : (fun ω => ∫ x, f x ∂(canonGMC α (h ω))) =ᵐ[P]
        fun ω => ∫ x, f x * gmcWeight d α x ∂(wickGMC α (h ω)) := by
      filter_upwards [hh.2] with ω hω
      rw [canonGMC_of_sphereAvg_eq_zero α hω, integral_withDensity_eq_integral_toReal_smul
        (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1
      funext x
      rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]
    have hint : Integrable (fun ω => ∫ x, f x ∂(canonGMC α (h ω))) P :=
      (((hc.wickGMC_L2 hd hα hF hFc hF0).1.integrable one_le_two).congr hae.symm)
    rw [Measure.lintegral_bind hmeas.aemeasurable hf.measurable.ennreal_ofReal.aemeasurable]
    have e1 : ∀ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂(canonGMC α (h ω)) =
        ENNReal.ofReal (∫ x, f x ∂(canonGMC α (h ω))) := fun ω => by
      have := isLocallyFiniteMeasure_canonGMC hd α (h ω)
      exact (ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc)
        (ae_of_all _ hf0)).symm
    simp_rw [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => integral_nonneg hf0),
      integral_integral_canonGMC hd hα hh hf hfc hf0, hμw,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gmcWeight d α).ennreal_ofReal
        hf.measurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal (hF.integrable_of_hasCompactSupport hFc) (ae_of_all _ hF0)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gmcWeight_pos d α x).le, mul_comm]
  -- `ν` is locally finite
  have hlfw : IsLocallyFiniteMeasure μw := IsLocallyFiniteMeasure.withDensity_ofReal hw
  have hlfν : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (‖x‖ + 1)
    have hsub : Metric.ball x 1 ⊆ Metric.closedBall (0 : Rd d) n := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub' y x
      linarith [norm_sub_rev y x]
    have hχ := key (GMCTilings.cutoffBall d n) (GMCTilings.continuous_cutoffBall n)
      (GMCTilings.hasCompactSupport_cutoffBall n) (GMCTilings.cutoffBall_nonneg n)
    calc ν (Metric.ball x 1) ≤ ∫⁻ y, ENNReal.ofReal (GMCTilings.cutoffBall d n y) ∂ν := by
          rw [← lintegral_indicator_one measurableSet_ball]
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Metric.ball x 1
          · rw [indicator_of_mem hy, GMCTilings.cutoffBall_eq_one (hsub hy)]
            simp
          · rw [indicator_of_notMem hy]
            exact bot_le
      _ = ∫⁻ y, ENNReal.ofReal (GMCTilings.cutoffBall d n y) ∂μw := hχ
      _ < ⊤ := ((GMCTilings.continuous_cutoffBall n).integrable_of_hasCompactSupport
          (GMCTilings.hasCompactSupport_cutoffBall n)).lintegral_lt_top
  -- Riesz uniqueness
  have hνw : ν = μw := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    have hp := key (fun x => max (f x) 0) (f.continuous.max continuous_const)
      (f.hasCompactSupport.comp_left (g := fun t : ℝ => max t 0) (by simp)) fun x => le_max_right _ _
    have hn := key (fun x => max (-f x) 0) (f.continuous.neg.max continuous_const)
      (f.hasCompactSupport.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)) fun x => le_max_right _ _
    have hsplit : ∀ μ : Measure (Rd d), IsLocallyFiniteMeasure μ →
        ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ).toReal -
          (∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ).toReal := by
      intro μ _
      have i1 : Integrable (fun x => max (f x) 0) μ := (f.continuous.max continuous_const).integrable_of_hasCompactSupport
        (f.hasCompactSupport.comp_left (g := fun t : ℝ => max t 0) (by simp))
      have i2 : Integrable (fun x => max (-f x) 0) μ :=
        (f.continuous.neg.max continuous_const).integrable_of_hasCompactSupport
          (f.hasCompactSupport.neg.comp_left (g := fun t : ℝ => max t 0) (by simp))
      have e1 : ∫ x, max (f x) 0 ∂μ = (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => le_max_right _ _) i1.1
      have e2 : ∫ x, max (-f x) 0 ∂μ = (∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => le_max_right _ _) i2.1
      rw [← e1, ← e2, ← integral_sub i1 i2]
      congr 1
      funext x
      rcases le_total (f x) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]
        ring
    rw [hsplit ν hlfν, hsplit μw hlfw, hp, hn]
  rw [← Measure.bind_apply hA hmeas.aemeasurable, ← hν, hνw, hμw, withDensity_apply _ hA]

end LBMHigherDim
