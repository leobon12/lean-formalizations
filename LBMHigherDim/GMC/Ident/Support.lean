import LBMHigherDim.GMC.Ident.SeqGMC

/-!
# Full support of the canonical GMC (blueprint L1, Proposition L1.19, GMC-8)

The Gram–Schmidt coordinates `ξ_i = (h, ψ_i)` are independent (`IsCovField.iIndep_gsCoord`), and the event
`{𝔐_γ(h)(U) = 0}` is a tail event of `(ξ_i)` (`seqGMC_zeroFirst_apply_eq_zero_iff`). Kolmogorov's zero–one law
(Mathlib `measure_zero_or_one_of_measurableSet_limsup_atTop`) gives `P(𝔐_γ(h)(U) = 0) ∈ {0, 1}` for EVERY real `γ`
(`IsCovField.measure_seqGMC_eq_zero_or_one`). In the `L²` phase `E Ψ_α(h)(U) = ∫_U w_α > 0` (GMC2's
`lintegral_canonGMC_apply`) excludes `1`; countably many balls give the named input (N4) `CanonFullSupportInput d α`
for `α² < d` (`canonFullSupportInput_of_sq_lt`). This replaces the blueprint's Cameron–Martin zero–one law for the
spherical map `Ψ^sph` (Theorem L1.22 (e)) by Kolmogorov's law for the Gram–Schmidt coordinates; no shift covariance under
general continuous functions is needed.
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

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The Gram–Schmidt coordinates `(h, ψ_i)` are independent (uncorrelated in a Gaussian family). -/
theorem _root_.GMCTilings.IsCovField.iIndep_gsCoord (hd : 2 ≤ d) (hh : GMCTilings.IsCovField h P) :
    iIndep (fun i => MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance) P := by
  have hG : IsGaussianProcess (fun (p : (_ : ℕ) × Unit) (ω : Ω) => h ω (gsTest d p.1)) P := by
    have e : (fun (p : (_ : ℕ) × Unit) (ω : Ω) => h ω (gsTest d p.1)) =
        (fun (φ : TestRd d) (ω : Ω) => h ω φ) ∘ fun p : (_ : ℕ) × Unit => gsTest d p.1 := rfl
    rw [e]
    exact hh.gaussian.comp_right _
  have hind := hG.iIndepFun_of_covariance_eq_zero (X := fun (t : ℕ) (_ : Unit) (ω : Ω) => h ω (gsTest d t))
    (fun t s => (hh.measurable_eval _).aemeasurable) fun t₁ t₂ hne s₁ s₂ => by
      rw [hh.cov, ← Copy.covBil_eq]
      exact covBil_gsTest_of_ne hd hne
  rw [iIndepFun_iff_iIndep] at hind
  refine iIndep_of_iIndep_of_le hind fun i => ?_
  have hm := (measurable_pi_apply (() : Unit)).comp (comap_measurable fun ω (_ : Unit) => h ω (gsTest d i))
  exact hm.comap_le

/-- **Zero–one law** for the Wick GMC: `P(𝔐_γ(h)(U) = 0) ∈ {0, 1}`, every real `γ`, every Borel `U`. -/
theorem _root_.GMCTilings.IsCovField.measure_seqGMC_eq_zero_or_one (hd : 2 ≤ d) (hh : GMCTilings.IsCovField h P)
    (γ : ℝ) {U : Set (Rd d)} (hU : MeasurableSet U) :
    P {ω | seqGMC d γ (fun i => h ω (gsTest d i)) U = 0} = 0 ∨
      P {ω | seqGMC d γ (fun i => h ω (gsTest d i)) U = 0} = 1 := by
  set s : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance with hs
  have hle : ∀ i, s i ≤ mΩ := fun i => (hh.measurable_eval _).comap_le
  have hF : Measurable fun η : ℕ → ℝ => seqGMC d γ η U := (Measure.measurable_coe hU).comp (measurable_seqGMC γ)
  have hE : MeasurableSet {η : ℕ → ℝ | seqGMC d γ η U = 0} := hF (measurableSet_singleton 0)
  refine measure_zero_or_one_of_measurableSet_limsup_atTop hle (hh.iIndep_gsCoord hd) ?_
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  have hT : Measurable[⨆ i, ⨆ (_ : i ≥ n), s i] fun ω => zeroFirst n fun i => h ω (gsTest d i) := by
    letI : MeasurableSpace Ω := ⨆ i, ⨆ (_ : i ≥ n), s i
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i < n
    · simp only [zeroFirst, if_pos hi]
      exact measurable_const
    · simp only [zeroFirst, if_neg hi]
      exact (comap_measurable (fun ω => h ω (gsTest d i))).mono
        (le_iSup₂_of_le (f := fun j (_ : j ≥ n) => s j) i (not_lt.1 hi) le_rfl) le_rfl
  have e : {ω | seqGMC d γ (fun i => h ω (gsTest d i)) U = 0} =
      (fun ω => zeroFirst n fun i => h ω (gsTest d i)) ⁻¹' {η | seqGMC d γ η U = 0} := by
    ext ω
    simp only [mem_setOf_eq, mem_preimage, seqGMC_zeroFirst_apply_eq_zero_iff hd]
  rw [e]
  exact hT hE

end Field

/-- **The named input (N4), Proposition L1.19 (GMC-8), `L²` phase**: for `d ≥ 2` and `α² < d`, a.s. `Ψ_α(h)(U) > 0`
for every nonempty open `U`. -/
theorem canonFullSupportInput_of_sq_lt (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : CanonFullSupportInput.{u} d α := by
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
      rw [lintegral_canonGMC_apply hd hα hh hU.measurableSet,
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
