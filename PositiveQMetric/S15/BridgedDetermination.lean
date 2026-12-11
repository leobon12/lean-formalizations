import PositiveQMetric.S15.FiberVariance
import PositiveQMetric.S15.ArmPassage
import PositiveQMetric.S15.Bridges
import PositiveQMetric.S12.BridgedRealization
import PositiveQMetric.S12.BridgedNoiseGraph
import PositiveQMetric.S11.LinkRecovery

/-!
# Proposition 13.10 (and the recovery inputs of 13.11) with the landed producers

* `realization_geometry`, `realization_reconstruction`, `realization_rational_posfin`:
  for the limit metric of a realization `ρ : S11.S11Realization d` of the actual
  LFPP coupling (PR-SV-11), the S12 geometry inputs (Prop. 12.7, Lemma 12.10),
  the global rational-envelope reconstruction (Prop. 12.11 at `U = ℝ^d`, S12's
  `rationalEnvelope_rationalArray_eq`) and positivity/finiteness of rational
  distances (Prop. 12.3, (12.4)) are theorems.
* `bridged_noise_fibers_rational_constant`: SV-15.5 (all noise fibers, all
  rational pairs) for metric codes that are realized limits; the geometry,
  reconstruction and positivity hypotheses are gone. Remaining: Cor. 13.9 for
  conditional replicas, the 12.17 cell products, SV-15.2's measurable geodesic
  selections, measurability.
* `quantitativeRationalLinkRecoveryInput_of_realization`: S15's quantitative
  link-recovery input for the LFPP sequence of a realization, from the landed
  SV-11.18 (`S11.eventual_quantitative_rational_link_recovery`).
  `bridged_original_sequence_recovery`, `bridged_allArm_passage`: SV-15.8 for the
  realized LFPP sequence with no input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- The S12 geometry inputs used by SV-15.1–SV-15.5, for a realized limit. -/
theorem realization_geometry (hd : 3 ≤ d) (ρ : S11.S11Realization d) :
    MetricBallsBoundedInput (ρ.metric (by omega)).toExtMetric ∧
      BoundedPathGermAccessInput (ρ.metric (by omega)).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (ρ.metric (by omega)).toExtMetric :=
  ⟨ρ.metricBallsBoundedInput _, ρ.boundedPathGermAccessInput hd,
    ρ.localIntrinsicRationalDensityInput _⟩

/-- Global rational-envelope reconstruction for a realized limit. -/
theorem realization_reconstruction (hd : 0 < d) (ρ : S11.S11Realization d)
    (x : Space d × Space d) :
    (ρ.metric hd).toExtMetric x = S12.rationalEnvelope (fun pq =>
      (ρ.metric hd).toExtMetric (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) x :=
  (rationalEnvelope_rationalArray_eq (ρ.metric hd) (ρ.rational_near hd) x).symm

/-- Rational distances of a realized limit are positive (distinct points) and finite. -/
theorem realization_rational_posfin (hd : 0 < d) (ρ : S11.S11Realization d)
    (a b : Fin d → ℚ) (hab : a ≠ b) :
    0 < (ρ.metric hd).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ∧
      (ρ.metric hd).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞ := by
  refine ⟨pos_iff_ne_zero.mpr fun h0 => hab ?_, ((ρ.prop_12_3 hd).2.2.2.2 a b).2⟩
  have he := ((ρ.metric hd).toExtMetric.eq_zero_iff _ _).mp h0
  funext i
  have hi := congrArg (fun z : Space d => z i) he
  simpa [HigherDimLFPP.ratPt] using hi

/-- **SV-15.5 bridged.** For metric codes that are realized LFPP limits, a.e. noise
fiber has a.s. constant rational distances, simultaneously for all rational pairs;
no geometry, reconstruction or positivity hypothesis remains. -/
theorem bridged_noise_fibers_rational_constant (hd : 3 ≤ d) {S M : Type*} [MeasurableSpace S]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    (lawW : Measure S) [IsProbabilityMeasure lawW] (κ : Kernel S M) [IsMarkovKernel κ]
    (real : M → S11.S11Realization d) (e : ℕ ≃ (Fin d → ℤ))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (c : ℝ≥0) (hc : 1 ≤ c)
    (hcellMeas : ∀ (δ' : ℝ) (θ : Fin d → ℝ) i,
      Measurable fun m => cellArray ((real m).metric (by omega)).toExtMetric δ' θ i)
    (hpairMeas : ∀ a b : Fin d → ℚ, Measurable fun m =>
      ((real m).metric (by omega)).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b))
    (hprod : ∀ n (θ : Fin d → ℝ), ∀ᵐ w ∂lawW,
      iIndepFun (fun i m => cellArray ((real m).metric (by omega)).toExtMetric (δ n) θ i) (κ w))
    (hcopy : ∀ᵐ w ∂lawW, ∀ᵐ mm ∂(κ w).prod (κ w), ∀ a b : Fin d → ℚ,
      ((real mm.2).metric (by omega)).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ≤
        (c : ℝ≥0∞) * ((real mm.1).metric (by omega)).toExtMetric
          (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b))
    (sel : (Fin d → ℚ) → (Fin d → ℚ) → M → C(unitInterval, Space d))
    (len : (Fin d → ℚ) → (Fin d → ℚ) → M → ℝ≥0)
    (hselm : ∀ a b, Measurable fun zt : M × unitInterval => sel a b zt.1 zt.2)
    (hlenm : ∀ a b, Measurable (len a b))
    (hsel : ∀ a b : Fin d → ℚ, a ≠ b → ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w,
      IsConstantSpeedGeodesic ((real m).metric (by omega)).toExtMetric (HigherDimLFPP.ratPt a)
        (HigherDimLFPP.ratPt b) (sel a b m) (len a b m)) :
    ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, ∀ a b : Fin d → ℚ,
      (((real m).metric (by omega)).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal =
        ∫ m', (((real m').metric (by omega)).toExtMetric
          (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal ∂κ w :=
  noise_fibers_rational_constant lawW κ (fun m => (real m).metric (by omega)) e δ hδ hδlim c hc
    hcellMeas hpairMeas hprod
    (Eventually.of_forall fun w => Eventually.of_forall fun m => realization_geometry hd (real m))
    (Eventually.of_forall fun w => Eventually.of_forall fun m =>
      realization_reconstruction (by omega) (real m))
    (Eventually.of_forall fun w a b hab => Eventually.of_forall fun m =>
      realization_rational_posfin (by omega) (real m) a b hab)
    hcopy sel len hselm hlenm hsel

/-- S15's quantitative link-recovery input for the LFPP sequence of a realization,
from the landed SV-11.18. -/
theorem quantitativeRationalLinkRecoveryInput_of_realization (hd : 0 < d)
    (ρ : S11.S11Realization d) :
    QuantitativeRationalLinkRecoveryInput ρ.Dext (ρ.metric hd).toExtMetric := by
  intro P hP hfin hnc O hO hPO a η ha hη hball
  have hfinite : ∀ n x y, ρ.Dext n (x, y) < ∞ := fun n x y => ENNReal.ofReal_lt_top
  have h := S11.eventual_quantitative_rational_link_recovery (ρ.metric hd) ρ.Dext
    (ρ.lscTendsto hd) (fun n => ρ.Dext_isLength n) hfinite (fun n => ρ.continuous_Dext_val n)
    (ρ.bounded_unit hd) (ρ.rational_near hd)
    (fun p q => ((ρ.prop_12_3 hd).2.2.2.2 p q).1) hP hfin hnc ha hη hball
  filter_upwards [h] with n ⟨Q, hQc, hQlen, hQd, hQO, hQ0, hQ1⟩
  have hQe : ContinuousOn Q (Icc 0 1) := by
    have h2 := (ρ.continuous_Dext_val n).comp_continuousOn hQc.2
    simpa only [Function.comp_def, ExtMetric.val_pt] using h2
  exact ⟨Q, hQc, hQe, hQO, hQd, hQlen, hQ0, hQ1⟩

/-- **SV-15.8 for the realized LFPP sequence (no inputs).** -/
theorem bridged_original_sequence_recovery (hd : 0 < d) (ρ : S11.S11Realization d)
    {P : ℝ → Space d} (hP : (ρ.metric hd).toExtMetric.IsCurve P 0 1)
    (hfin : (ρ.metric hd).toExtMetric.len P 0 1 < ∞)
    {O : Set (Space d)} (hO : IsOpen O) (hPO : MapsTo P (Icc 0 1) O) :
    ∃ (N : ℕ) (Qn : ℕ → ℝ → Space d),
      (∀ n, N ≤ n → (ρ.Dext n).IsCurve (Qn n) 0 1 ∧ ContinuousOn (Qn n) (Icc 0 1) ∧
        MapsTo (Qn n) (Icc 0 1) O) ∧
      TendstoUniformlyOn Qn P atTop (Icc 0 1) ∧
      Tendsto (fun n => (ρ.Dext n).len (Qn n) 0 1) atTop
        (𝓝 ((ρ.metric hd).toExtMetric.len P 0 1)) ∧
      (∀ p : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt p → ∀ n, N ≤ n → Qn n 0 = P 0) ∧
      (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → ∀ n, N ≤ n → Qn n 1 = P 1) :=
  original_sequence_recovery ρ.Dext (ρ.metric hd).toExtMetric
    (sv12_continuous_val (ρ.metric hd) (ρ.metricBallsBoundedInput hd))
    (quantitativeRationalLinkRecoveryInput_of_realization hd ρ)
    (ρ.epigraphConvergenceInput hd) hP hfin hO hPO

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.bridged_noise_fibers_rational_constant
#print axioms PositiveQMetric.S15.quantitativeRationalLinkRecoveryInput_of_realization
#print axioms PositiveQMetric.S15.bridged_original_sequence_recovery
