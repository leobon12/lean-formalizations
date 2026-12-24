/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.GFF.PushforwardLaw
import InteractingSLE.Spec.Coupling.MartMeans2Sub

/-!
# Conformal transport of a conditional zero-boundary GFF on a random subdomain

Packet PROVE-AUX61-FIBK, the transport step of the chart law (Astra's follow-up 4 §1.1: "Map `D` to `H`, taking the
current tip to zero and the same original target to infinity"). The landed transports
(`Chart.isCondZeroBoundaryGFF_pullField_random`, `Chart.IsConformal.zeroGFFTestCov_pushTest_sub`) cover a field on the
WHOLE chart domain, resp. tests supported in the subdomain. A local-set decomposition lives on the random subdomain
`D ∖ A` and is tested by every test function, so both are generalized here:

* **`dualCov_transport_zs`**: SupercriticalConformalCovariance's `dualCov_transport` needs the pairings only with the
  test space of the target;
* **`Chart.IsConformal.integral_testMeasPos_pushTest`** (and `Neg`): for every test `φ` on `ℍ` (not necessarily
  supported in `O`) and `f` smooth with compact support in `inv '' O`, `∫ f d(pushTest φ)⁺ = ∫_O (f ∘ inv) dφ⁺`;
* **`Chart.IsConformal.zeroGFFTestCov_image_pushTest`**: `‖pushTest φ, pushTest ψ‖_{H⁻¹(inv '' O)} =
  ‖φ, ψ‖_{H⁻¹(O)}` for every open `O ⊆ ℍ` and ALL tests `φ, ψ` on `ℍ`;
* **`Chart.isCondZeroBoundaryGFF_pullField_random_sub`**: conditionally on `𝒢`, a zero-boundary GFF on the random
  subdomain `inv_ω '' O_ω` of a `𝒢`-measurable random chart, written in the chart coordinate, is a zero-boundary GFF
  on `O_ω`.

Deterministic and measure-theoretic helpers with distinct names; they replace no source theorem. R48/R77: nothing here
uses Theorem 1.2/1.3, `Theorem12ParamStatement`, `Theorem13Statement`, any `*_of_param` result, or Astra's
post-contact kernel.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open QuantumZipper (H isOpen_H zeroGFFTestCov dualCov dualNormSq zeroSpace testMeasPos testMeasNeg)
open LQGMetric (TestOn DistOn)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

namespace InteractingSLE.Sec5.Aux61UnionK

/-- **`dualCov_transport` with pairings on the target test space only.** -/
theorem dualCov_transport_zs {Φ : ℂ → ℂ} {U V : Opens ℂ} (hΦ : IsConformalBijection Φ U V)
    {μ₁ μ₂ μ₁' μ₂' : Measure ℂ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₁']
    [IsFiniteMeasure μ₂']
    (hpair₁ : ∀ f ∈ zeroSpace V, ∫ y, f y ∂μ₁' = ∫ y, f y ∂((μ₁.restrict U).map Φ))
    (hpair₂ : ∀ f ∈ zeroSpace V, ∫ y, f y ∂μ₂' = ∫ y, f y ∂((μ₂.restrict U).map Φ)) :
    dualCov V (zeroSpace V) μ₁' μ₂' = dualCov U (zeroSpace U) μ₁ μ₂ := by
  have hae₁ : AEMeasurable Φ (μ₁.restrict U) :=
    ContinuousOn.aemeasurable hΦ.1.continuousOn U.isOpen.measurableSet
  have hae₂ : AEMeasurable Φ (μ₂.restrict U) :=
    ContinuousOn.aemeasurable hΦ.1.continuousOn U.isOpen.measurableSet
  have hpairAdd : ∀ f ∈ zeroSpace V,
      ∫ y, f y ∂(μ₁' + μ₂') = ∫ y, f y ∂(((μ₁ + μ₂).restrict U).map Φ) := by
    intro f hf
    have hfint₁' : Integrable f μ₁' := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
    have hfint₂' : Integrable f μ₂' := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
    have hfint₁ : Integrable f ((μ₁.restrict U).map Φ) := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
    have hfint₂ : Integrable f ((μ₂.restrict U).map Φ) := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
    rw [Measure.restrict_add, AEMeasurable.map_add₀ hae₁ hae₂, integral_add_measure hfint₁' hfint₂',
      integral_add_measure hfint₁ hfint₂, hpair₁ f hf, hpair₂ f hf]
  unfold dualCov
  rw [SupercriticalConformalCovariance.ZBConformal.dualNormSq_transport hΦ hpairAdd,
    SupercriticalConformalCovariance.ZBConformal.dualNormSq_transport hΦ hpair₁,
    SupercriticalConformalCovariance.ZBConformal.dualNormSq_transport hΦ hpair₂]

/-! ### The pairings of a transported test function with the target test space -/

section Pairing

variable {c : Chart}

/-- The transported test function is SupercriticalConformalCovariance's `confPushTest` of `inv : ℍ → U`. -/
theorem coe_pushTest_eq_confPushTest (hc : c.IsConformal) (φ : TestOn upperHalfPlaneOpens) :
    ⇑(Chart.pushTest hc φ) = ⇑(confPushTest hc.isConformalBijection φ) := by
  change ⇑(GFF.testIncl c.dom upperHalfPlaneOpens (confPushTest hc.isConformalBijection φ)) = _
  exact GFF.coe_testIncl hc.dom_le _

/-- A smooth function supported in `inv '' O` vanishes at `inv x` for `x ∈ ℍ ∖ O`. -/
theorem apply_inv_eq_zero_of_notMem (hc : c.IsConformal) {O : Opens ℂ} (hO : (O : Set ℂ) ⊆ H) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (c.imageOpens O : Set ℂ)) {x : ℂ} (hxH : x ∈ H) (hxO : x ∉ (O : Set ℂ)) :
    f (c.2.1 x) = 0 := by
  by_contra hne
  have hmem : c.2.1 x ∈ c.2.1 '' (O : Set ℂ) := by
    rw [← hc.coe_imageOpens hO]
    exact hf.2.2 (subset_tsupport f hne)
  obtain ⟨u, huO, hu⟩ := hmem
  exact hxO (hc.injOn (hO huO) hxH hu ▸ huO)

/-- **Pairing of the positive part** of a transported test function (any test on `ℍ`) with a smooth function
supported in `inv '' O`: it only sees the positive part of the test on `O`. -/
theorem integral_testMeasPos_pushTest (hc : c.IsConformal) {O : Opens ℂ} (hO : (O : Set ℂ) ⊆ H)
    (φ : TestOn upperHalfPlaneOpens) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (c.imageOpens O : Set ℂ)) :
    ∫ y, f y ∂(testMeasPos (Chart.pushTest hc φ)) = ∫ y, f y ∂(((testMeasPos φ).restrict O).map c.2.1) := by
  have hfc : Continuous f := hf.1.continuous
  have hae : AEMeasurable c.2.1 ((testMeasPos φ).restrict O) :=
    ContinuousOn.aemeasurable (hc.1.continuousOn.mono hO) O.isOpen.measurableSet
  rw [QuantumZipper.K3.integral_testMeasPos_K3 (Chart.pushTest hc φ).continuous.measurable,
    coe_pushTest_eq_confPushTest hc φ,
    SupercriticalConformalCovariance.ZBConformal.integral_max_confPushTest hc.isConformalBijection φ f,
    integral_map hae hfc.aestronglyMeasurable, ← integral_indicator O.isOpen.measurableSet,
    QuantumZipper.K3.integral_testMeasPos_K3 φ.continuous.measurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  by_cases hxO : x ∈ (O : Set ℂ)
  · rw [indicator_of_mem hxO]
  · rw [indicator_of_notMem hxO, mul_zero]
    by_cases hφx : φ x ≤ 0
    · rw [max_eq_right hφx, zero_mul]
    · have hxH : x ∈ H := φ.tsupport_subset (subset_tsupport φ (by
        intro h0; exact hφx (le_of_eq h0)))
      rw [apply_inv_eq_zero_of_notMem hc hO hf hxH hxO, mul_zero]

/-- **Pairing of the negative part** of a transported test function with a smooth function supported in
`inv '' O`. -/
theorem integral_testMeasNeg_pushTest (hc : c.IsConformal) {O : Opens ℂ} (hO : (O : Set ℂ) ⊆ H)
    (φ : TestOn upperHalfPlaneOpens) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (c.imageOpens O : Set ℂ)) :
    ∫ y, f y ∂(testMeasNeg (Chart.pushTest hc φ)) = ∫ y, f y ∂(((testMeasNeg φ).restrict O).map c.2.1) := by
  have hfc : Continuous f := hf.1.continuous
  have hae : AEMeasurable c.2.1 ((testMeasNeg φ).restrict O) :=
    ContinuousOn.aemeasurable (hc.1.continuousOn.mono hO) O.isOpen.measurableSet
  rw [QuantumZipper.K3.integral_testMeasNeg_K3 (Chart.pushTest hc φ).continuous.measurable,
    coe_pushTest_eq_confPushTest hc φ,
    SupercriticalConformalCovariance.ZBConformal.integral_max_neg_confPushTest hc.isConformalBijection φ f,
    integral_map hae hfc.aestronglyMeasurable, ← integral_indicator O.isOpen.measurableSet,
    QuantumZipper.K3.integral_testMeasNeg_K3 φ.continuous.measurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  by_cases hxO : x ∈ (O : Set ℂ)
  · rw [indicator_of_mem hxO]
  · rw [indicator_of_notMem hxO, mul_zero]
    by_cases hφx : -φ x ≤ 0
    · rw [max_eq_right hφx, zero_mul]
    · have hxH : x ∈ H := φ.tsupport_subset (subset_tsupport φ (by
        intro h0; exact hφx (by rw [h0, neg_zero])))
      rw [apply_inv_eq_zero_of_notMem hc hO hf hxH hxO, mul_zero]

/-- **Conformal invariance of the zero-boundary covariance on a subdomain, for all tests**: for an open `O ⊆ ℍ`
and test functions `φ, ψ` on `ℍ`, `⟨pushTest φ, pushTest ψ⟩_{H⁻¹(inv '' O)} = ⟨φ, ψ⟩_{H⁻¹(O)}`. -/
theorem zeroGFFTestCov_image_pushTest (hc : c.IsConformal) {O : Opens ℂ} (hO : (O : Set ℂ) ⊆ H)
    (φ ψ : TestOn upperHalfPlaneOpens) :
    zeroGFFTestCov (c.2.1 '' (O : Set ℂ)) (Chart.pushTest hc φ) (Chart.pushTest hc ψ) =
      zeroGFFTestCov O φ ψ := by
  have hΦ := hc.isConformalBijection_sub hO
  have fin : ∀ χ : TestOn upperHalfPlaneOpens, IsFiniteMeasure (testMeasPos χ) ∧ IsFiniteMeasure (testMeasNeg χ) :=
    fun χ => ⟨(QuantumZipper.K3.isGoodMeas_withDensity χ.continuous χ.hasCompactSupport).1,
      (QuantumZipper.K3.isGoodMeas_withDensity χ.continuous.neg χ.hasCompactSupport.neg).1⟩
  have := (fin φ).1
  have := (fin φ).2
  have := (fin ψ).1
  have := (fin ψ).2
  have := (fin (Chart.pushTest hc φ)).1
  have := (fin (Chart.pushTest hc φ)).2
  have := (fin (Chart.pushTest hc ψ)).1
  have := (fin (Chart.pushTest hc ψ)).2
  rw [← hc.coe_imageOpens hO]
  unfold zeroGFFTestCov
  rw [dualCov_transport_zs hΦ (fun f hf => integral_testMeasPos_pushTest hc hO φ hf)
      (fun f hf => integral_testMeasPos_pushTest hc hO ψ hf),
    dualCov_transport_zs hΦ (fun f hf => integral_testMeasPos_pushTest hc hO φ hf)
      (fun f hf => integral_testMeasNeg_pushTest hc hO ψ hf),
    dualCov_transport_zs hΦ (fun f hf => integral_testMeasNeg_pushTest hc hO φ hf)
      (fun f hf => integral_testMeasPos_pushTest hc hO ψ hf),
    dualCov_transport_zs hΦ (fun f hf => integral_testMeasNeg_pushTest hc hO φ hf)
      (fun f hf => integral_testMeasNeg_pushTest hc hO ψ hf)]

end Pairing

/-! ### The random-chart transport on a random subdomain -/

/-- **Conditional law of the field transported by a `𝒢`-measurable random chart, on a random subdomain.** If,
conditionally on `𝒢`, `X` is a zero-boundary GFF on the random open set `inv_ω '' O_ω` (extended by zero), for open
`O_ω ⊆ ℍ` and a `𝒢`-measurable chart, then `X ∘ inv` is, conditionally on `𝒢`, a zero-boundary GFF on `O_ω`. -/
theorem isCondZeroBoundaryGFF_pullField_random_sub {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {c : Ω → Chart} (hc : ∀ ω, (c ω).IsConformal)
    (hdom : ∀ z, MeasurableSet[𝒢] {ω | z ∈ (c ω).dom})
    (hfwd : ∀ z, Measurable[𝒢] ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).1 z))
    {O : Ω → Opens ℂ} (hO : ∀ ω, (O ω : Set ℂ) ⊆ H) {X : Ω → DistOn upperHalfPlaneOpens} (hX : Measurable X)
    (hcond : IsCondZeroBoundaryGFF P 𝒢 (fun ω => (c ω).2.1 '' (O ω : Set ℂ)) X) :
    IsCondZeroBoundaryGFF P 𝒢 (fun ω => (O ω : Set ℂ)) (fun ω => Chart.pullField (hc ω) (X ω)) := by
  intro φ
  have hT : ∀ z, Measurable[𝒢] fun ω => Chart.pushTest (hc ω) φ z := fun z =>
    @Chart.measurable_pushTest_apply Ω 𝒢 c hc hdom hfwd φ z
  have hΨ : ∀ ω, ∃ μ : Measure (DistOn upperHalfPlaneOpens), IsProbabilityMeasure μ ∧
      ∀ χ : TestOn upperHalfPlaneOpens, ∫ u, Complex.exp (Complex.I * (u χ : ℂ)) ∂μ =
        ((Real.exp (-(1 / 2) * zeroGFFTestCov ((c ω).2.1 '' (O ω : Set ℂ)) χ χ) : ℝ) : ℂ) := fun ω => by
    obtain ⟨μ, hμ, hμχ⟩ := RandomTest.exists_zbExtLaw ((hc ω).imageOpens_subset_H (hO ω))
    refine ⟨μ, hμ, fun χ => ?_⟩
    rw [hμχ χ, (hc ω).coe_imageOpens (hO ω)]
  have h := RandomTest.condExp_cexp_apply_ae_eq h𝒢 hX
    (Ψ := fun ω χ => ((Real.exp (-(1 / 2) * zeroGFFTestCov ((c ω).2.1 '' (O ω : Set ℂ)) χ χ) : ℝ) : ℂ))
    hΨ hcond hT
  simp only [Chart.pullField_apply]
  refine h.trans (Eventually.of_forall fun ω => ?_)
  simp only [zeroGFFTestCov_image_pushTest (hc ω) (hO ω) φ φ]

end InteractingSLE.Sec5.Aux61UnionK
