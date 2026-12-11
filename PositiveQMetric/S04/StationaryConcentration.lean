import PositiveQMetric.S04.GaussianFunctionals
import PositiveQMetric.S04.GaussianSetDistance
import PositiveQMetric.S04.Inputs
import PositiveQMetric.S04.FunctionalQuantileTransfer

/-!
# SV-04.3: concentration for the stationary convolution model

Paper Lemma 4.1, (4.4), lines 911–949. The Gaussian process here is the
shared literal `stationaryField`, identified with its white-noise integral.
The named inputs are exactly the §2 point-variance and compact-supremum
estimates. No metric concentration result is an input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open scoped NNReal

namespace PositiveQMetric

theorem stationaryField_gaussian {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d}
    (hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ))
    (t : ℝ≥0) : IsGaussianProcess
      (fun z ω => stationaryField ρ t (Hfine ω) z) P :=
  (hW.isGaussianProcess_comp
    (fun z => convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z)).congr
      (fun z => (stationaryField_ae_eq_integral K ρ t hp z).symm)

theorem stationaryField_integral_eq_zero {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d}
    (hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ))
    (t : ℝ≥0) (z : Space d) : ∫ ω, stationaryField ρ t (Hfine ω) z ∂P = 0 := by
  rw [integral_congr_ae (stationaryField_ae_eq_integral K ρ t hp z)]
  exact hW.integral_eq_zero _

theorem integrable_stationaryField_compactSup {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} (hInput : E21StationaryCompactSupInput P ρ Hfine)
    {V : Set (Space d)} (hV : IsCompact V) (n : ℕ) :
    Integrable (fun ω => ⨆ z : V, |stationaryField ρ (n : ℝ≥0) (Hfine ω) z|) P := by
  obtain ⟨C, -, h⟩ := hInput V hV.isBounded 1 zero_lt_one
  have hi := (h n).1
  have hm : AEMeasurable (fun ω => ⨆ z : V,
      |stationaryField ρ (n : ℝ≥0) (Hfine ω) z|) P := by
    simpa only [one_mul, Real.log_exp] using hi.aestronglyMeasurable.aemeasurable.log
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (iSup_abs_nonneg V _), one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- The stationary field has compact-functional Gaussian concentration,
uniformly in every integer cutoff, with variance scale `C (n+1)`. -/
theorem stationary_functional_concentration {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} (hm : Measurable Hfine)
    (hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ))
    (hvar : StationaryPointVarianceInput K ρ)
    (hsup : E21StationaryCompactSupInput P ρ Hfine) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ {V : Set (Space d)}, IsCompact V →
      ∀ {L : ℝ} {F : (Space d → ℝ) → ℝ}, IsSupLipschitzOn V L F →
      Integrable (fun ω => F (stationaryField ρ (n : ℝ≥0) (Hfine ω))) P ∧
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |F (stationaryField ρ (n : ℝ≥0) (Hfine ω)) -
        ∫ ω, F (stationaryField ρ (n : ℝ≥0) (Hfine ω)) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * L ^ 2 * (C * ((n : ℝ) + 1))))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨C₀, hC₀, hv⟩ := hvar
  let C := C₀ + Real.log 2 + 1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n V hV L F hF => ?_⟩
  have hmeas : ∀ z : Space d, Measurable fun ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z :=
    fun z => (measurable_stationaryField ρ (n : ℝ≥0)).comp (hm.prodMk measurable_const)
  have hvariance : ∀ z : Space d,
      Var[fun ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z; P] ≤
        (Real.sqrt (C * ((n : ℝ) + 1))) ^ 2 := by
    intro z
    rw [variance_congr (stationaryField_ae_eq_integral K ρ n hp z)]
    change Var[W (convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale (n : ℝ≥0)) z); P] ≤ _
    rw [hW.variance_eq, Real.sq_sqrt (by positivity)]
    have hh := (abs_le.mp (hv n z)).2
    dsimp [C]
    simp only [NNReal.coe_natCast] at hh
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hh := gaussian_field_functional_concentration
    (fun z ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z)
    (stationaryField_gaussian hW K ρ hp n)
    (fun ω => continuous_stationaryField ρ n (Hfine ω)) hmeas
    (stationaryField_integral_eq_zero hW K ρ hp n) hV
    (integrable_stationaryField_compactSup ρ hsup hV n)
    (Real.sqrt_nonneg _) hvariance hF
  simpa only [mul_pow, Real.sq_sqrt (show 0 ≤ C * ((n : ℝ) + 1) by positivity), mul_assoc] using hh

/-- Median-centred form of (4.4) for any positive compact log-distance
functional of the literal stationary convolution field. -/
theorem stationary_log_functional_median_tail
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} (hm : Measurable Hfine)
    (hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ))
    (hvar : StationaryPointVarianceInput K ρ)
    (hsup : E21StationaryCompactSupInput P ρ Hfine)
    {V : Set (Space d)} (hV : IsCompact V) {ξ : ℝ} (hξ : 0 < ξ)
    (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      P {ω | t < |Real.log (Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω)))
          (ENNReal.ofReal (1 / 2 : ℝ)))|} ≤
      ENNReal.ofReal (C * Real.exp (-t ^ 2 / (C * ((n : ℝ) + 1)))) := by
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨C, hC, htail⟩ := stationary_functional_concentration hW K ρ hm hp hvar hsup
  let D := fun n : ℕ => fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))
  have hc : ∀ n ω, Continuous fun z => stationaryField ρ (n : ℝ≥0) (Hfine ω) z :=
    fun n ω => continuous_stationaryField ρ n (Hfine ω)
  have hmX : ∀ n z, Measurable fun ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z :=
    fun n z => (measurable_stationaryField ρ n).comp (hm.prodMk measurable_const)
  apply log_median_tail_of_gaussian_mean_tail D
    (fun n => (measurable_positive_logLipschitz_functional _ (hc n) (hmX n) hV hΦ hpos).aemeasurable)
    (fun n => ae_of_all _ fun ω => hpos _ (hc n ω))
    (mul_pos (sq_pos_of_pos hξ) hC) (fun n => ∫ ω, Real.log (D n ω) ∂P)
  intro n t ht
  have hh := (htail n hV hΦ).2 t ht
  simpa only [D, sq_abs, mul_assoc, mul_left_comm, mul_comm] using hh

/-- SV-04.3 in the stationary convolution model, for unrestricted distances
between arbitrary nonempty disjoint compact sets. The uniform compact log
bounds justify the limit; no global field supremum is used. -/
theorem stationary_unrestricted_log_setDistance_concentration
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} (hm : Measurable Hfine)
    (hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ))
    (hvar : StationaryPointVarianceInput K ρ)
    (hsup : E21StationaryCompactSupInput P ρ Hfine) (ξ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∀ {A B : Set (Space d)}, IsCompact A → A.Nonempty → IsCompact B → B.Nonempty →
        Disjoint A B →
      Integrable (fun ω => Real.log (lfppSetDist ξ
        (stationaryField ρ (n : ℝ≥0) (Hfine ω)) univ A B)) P ∧
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (lfppSetDist ξ (stationaryField ρ (n : ℝ≥0) (Hfine ω)) univ A B) -
        ∫ ω, Real.log (lfppSetDist ξ (stationaryField ρ (n : ℝ≥0) (Hfine ω)) univ A B) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ξ ^ 2 * (C * ((n : ℝ) + 1))))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨C₀, hC₀, hv⟩ := hvar
  let C := C₀ + Real.log 2 + 1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n A B hA hAne hB hBne hAB => ?_⟩
  have hmeas : ∀ z : Space d, Measurable fun ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z :=
    fun z => (measurable_stationaryField ρ (n : ℝ≥0)).comp (hm.prodMk measurable_const)
  have hvariance : ∀ z : Space d,
      Var[fun ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z; P] ≤
        (Real.sqrt (C * ((n : ℝ) + 1))) ^ 2 := by
    intro z
    rw [variance_congr (stationaryField_ae_eq_integral K ρ n hp z)]
    change Var[W (convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale (n : ℝ≥0)) z); P] ≤ _
    rw [hW.variance_eq, Real.sq_sqrt (by positivity)]
    have hh := (abs_le.mp (hv n z)).2
    dsimp [C]
    simp only [NNReal.coe_natCast] at hh
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hh := gaussian_unrestricted_log_setDistance_concentration
    (fun z ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z)
    (stationaryField_gaussian hW K ρ hp n)
    (fun ω => continuous_stationaryField ρ n (Hfine ω)) hmeas
    (stationaryField_integral_eq_zero hW K ρ hp n)
    (fun V hV => integrable_stationaryField_compactSup ρ hsup hV n)
    (Real.sqrt_nonneg _) hvariance ξ hA hAne hB hBne hAB
  simpa only [mul_pow, sq_abs,
    Real.sq_sqrt (show 0 ≤ C * ((n : ℝ) + 1) by positivity), mul_assoc] using hh

end PositiveQMetric

#print axioms PositiveQMetric.stationaryField_gaussian
#print axioms PositiveQMetric.stationary_functional_concentration
#print axioms PositiveQMetric.stationary_log_functional_median_tail
#print axioms PositiveQMetric.stationary_unrestricted_log_setDistance_concentration
