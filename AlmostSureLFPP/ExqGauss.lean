import AlmostSureLFPP.ExqPlane
import LQGMetric.Field.HeatMollifyUnif
import LQGMetric.Field.MeasurableAvg
import LQGMetric.Field.CircleAvgIndep

/-!
# The exponent in the plane, part 3: Gaussian tails at scale one

For the whole-space field `h` with sphere average zero in `ℝ²`, the suprema over a fixed ball of `h ∗ ϱ` and of the heat mollification at scale one have Gaussian tails (Fernique).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open LQGMetric (heatMollify heatTrunc)
open scoped ENNReal

namespace AlmostSureLFPP.Exq

instance : IsProbabilityMeasure (normLGFLaw 2) := (HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl).1

theorem isNormalizedLGF_id : IsNormalizedLGF (id : Distribution 2 → Distribution 2) (normLGFLaw 2) := (HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl).2.1

theorem map_normLGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) : P.map h = normLGFLaw 2 :=
  (HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl).2.2 _ inferInstance hh.map_id

/-- All pairings of the normalized field are jointly Gaussian and centered. -/
theorem gaussian_apply : IsGaussianProcess (fun (φ : Test 2) (h : Distribution 2) => h φ) (normLGFLaw 2) ∧ ∀ φ : Test 2, ∫ h : Distribution 2, h φ ∂normLGFLaw 2 = 0 := by
  let P := LQGDimension.ExistAsm.stdP
  let W := ConformalDimension.Field.stdWN 2
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := 2)
  let H := ConformalDimension.Chaos.hbar P W
  have hH : IsNormalizedLGF H P := ConformalDimension.Chaos.isNormalizedLGF_hbar le_rfl hW
  have hlaw : P.map H = normLGFLaw 2 := map_normLGF hH
  constructor
  · have hG : IsGaussianProcess (fun (φ : Test 2) ω => H ω φ) P := by
      refine (hW.isGaussianProcess_comp (fun φ : Test 2 =>
        HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ) -
          (∫ x, φ x) • ConformalDimension.Chaos.sphVecLim 2)).congr ?_
      intro φ
      exact (ConformalDimension.Chaos.hbar_ae le_rfl hW φ).symm
    constructor
    intro I
    have hm : Measurable (fun h : Distribution 2 => I.restrict (fun φ => h φ)) :=
      measurable_pi_iff.mpr fun i => HigherDimLQGMetric.measurable_distOn_apply i.1
    refine ⟨hm.aemeasurable, ?_⟩
    rw [← hlaw, Measure.map_map hm hH.1.measurable]
    exact (hG.hasGaussianLaw I).isGaussian_map
  · intro φ
    rw [← hlaw, integral_map hH.1.measurable.aemeasurable
      (HigherDimLQGMetric.measurable_distOn_apply φ).aestronglyMeasurable]
    rw [integral_congr_ae (ConformalDimension.Chaos.hbar_ae le_rfl hW φ), hW.integral_eq_zero]

/-- Fernique's tail for a centered Gaussian field with continuous paths on a compact space. -/
theorem tail_of_gaussian {K : Type*} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] [T2Space K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (F : Ω → C(K, ℝ)) (hF : Measurable F)
    (hG : IsGaussianProcess (fun x ω => F ω x) P) (h0 : ∀ x, ∫ ω, F ω x ∂P = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : ℝ, 0 ≤ T → P {ω | T ≤ ‖F ω‖} ≤ ENNReal.ofReal (C * Real.exp (-c * T ^ 2)) := by
  let μ := P.map F
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hG' : IsGaussianProcess (fun x : K => fun f : C(K, ℝ) => f x) μ := by
    constructor
    intro I
    have hm : Measurable (fun f : C(K, ℝ) => I.restrict (fun x => f x)) :=
      measurable_pi_iff.mpr fun i => (continuous_eval_const i.1).measurable
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hF]
    exact (hG.hasGaussianLaw I).isGaussian_map
  have h0' : ∀ x : K, ∫ f : C(K, ℝ), f x ∂μ = 0 := by
    intro x
    rw [integral_map hF.aemeasurable (continuous_eval_const x).measurable.aestronglyMeasurable]
    exact h0 x
  obtain ⟨c, hc, hint'⟩ := compactGaussian_fernique μ hG' h0'
  have hint : Integrable (fun ω => Real.exp (c * ‖F ω‖ ^ 2)) P := hint'.comp_aemeasurable hF.aemeasurable
  let C := ∫ ω, Real.exp (c * ‖F ω‖ ^ 2) ∂P
  have hC : 1 ≤ C := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
      _ ≤ C := integral_mono (integrable_const _) hint fun h => Real.one_le_exp (by positivity)
  refine ⟨c, C, hc, by linarith, fun T hT => ?_⟩
  have ht := (hint.const_mul (Real.exp (-c * T ^ 2))).measure_le_integral
    (ae_of_all _ fun h => by positivity) (s := {ω | T ≤ ‖F ω‖}) (fun h hh => ?_)
  · simpa only [integral_const_mul, mul_comm C] using ht
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    have hsq := pow_le_pow_left₀ hT hh 2
    nlinarith

/-- Tail of `sup_{‖x‖ ≤ R} |(h ∗ ϱ)(x)|`. -/
theorem tail_mollify (ϱ : Mollifier 2) (R : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
    normLGFLaw 2 {h | ∃ x : Space 2, ‖x‖ ≤ R ∧ T < |mollify ϱ ⟨1, one_pos⟩ h x|} ≤ ENNReal.ofReal (C * Real.exp (-c * T ^ 2)) := by
  let K : Compacts (Space 2) := ⟨Metric.closedBall 0 R, isCompact_closedBall _ _⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  obtain ⟨c, C, hc, hC, h⟩ := tail_of_gaussian (compactMollifiedField ϱ ⟨1, one_pos⟩ K) (measurable_compactMollifiedField ϱ _ K)
    (P := normLGFLaw 2) (gaussian_apply.1.comp_right (fun x : K => mollifierTest ϱ ⟨1, one_pos⟩ x.1)) (fun x => gaussian_apply.2 _)
  refine ⟨c, C, hc, hC, fun T hT => (measure_mono ?_).trans (h T hT)⟩
  rintro g ⟨x, hx, hlt⟩
  have := (compactMollifiedField ϱ ⟨1, one_pos⟩ K g).norm_coe_le_norm ⟨x, mem_closedBall_zero_iff.2 hx⟩
  exact hlt.le.trans this

theorem measurable_toC : Measurable toC := (isWholePlaneGFF_toC isNormalizedLGF_id.1).measurable

/-- Tail of the supremum over a ball of the heat mollification at scale one. -/
theorem tail_heat (R : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
    normLGFLaw 2 {h | ∃ z : ℂ, ‖z‖ ≤ R ∧ T < |heatMollify 1 (toC h) z|} ≤ ENNReal.ofReal (C * Real.exp (-c * T ^ 2)) := by
  let K : Compacts ℂ := ⟨Metric.closedBall 0 R, isCompact_closedBall _ _⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  have hh := isWholePlaneGFF_toC isNormalizedLGF_id.1
  have hae : ∀ᵐ g ∂normLGFLaw 2, Continuous (heatMollify 1 (toC g)) := by
    filter_upwards [hh.ae_tendstoLocallyUniformly_heatMollify 1 one_ne_zero] with g hg using hg.2
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hc : ∀ g, g ∉ N → Continuous (heatMollify 1 (toC g)) := fun g hg => by
    by_contra h
    exact hg (hN h)
  classical
  let F : Distribution 2 → C(K, ℝ) := fun g => if h : g ∈ N then 0 else ⟨fun z => heatMollify 1 (toC g) z, (hc g h).comp continuous_subtype_val⟩
  have hFe : ∀ g, g ∉ N → ∀ z : K, F g z = heatMollify 1 (toC g) z := fun g hg z => by simp [F, hg]
  have hm : ∀ z : ℂ, Measurable fun g => heatMollify 1 (toC g) z := fun z => (LQGMetric.measurable_heatMollify_left 1 z).comp measurable_toC
  have hF : Measurable F := by
    refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
    have : (fun g => F g z) = fun g => if g ∈ N then 0 else heatMollify 1 (toC g) z := by
      funext g
      by_cases hg : g ∈ N
      · simp [F, hg]
      · simp [F, hg]
    rw [this]
    exact Measurable.ite hNm measurable_const (hm z)
  have hNae : ∀ᵐ g ∂normLGFLaw 2, g ∉ N := by rw [ae_iff]; simpa using hN0
  have hlim : ∀ z : K, ∀ᵐ g ∂normLGFLaw 2, Tendsto (fun n : ℕ => g (push (heatTrunc (1 ^ 2 / 2) (z : ℂ) n))) atTop (𝓝 (F g z)) := by
    intro z
    filter_upwards [hh.ae_tendsto_heatMollify 1 one_ne_zero z, hNae] with g hg hgN
    rw [hFe g hgN]
    exact hg
  have hGn : ∀ n : ℕ, IsGaussianProcess (fun (z : K) (g : Distribution 2) => g (push (heatTrunc (1 ^ 2 / 2) (z : ℂ) n))) (normLGFLaw 2) :=
    fun n => gaussian_apply.1.comp_right (fun z : K => push (heatTrunc (1 ^ 2 / 2) (z : ℂ) n))
  have hFm : ∀ z, Measurable fun g => F g z := fun z => (continuous_eval_const z).measurable.comp hF
  have hG : IsGaussianProcess (fun (z : K) g => F g z) (normLGFLaw 2) :=
    LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto hGn (fun n z => gaussian_apply.2 _) hFm hlim
  have h0 : ∀ z : K, ∫ g, F g z ∂normLGFLaw 2 = 0 := fun z =>
    (LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto (fun n => (hGn n).hasGaussianLaw_eval z) (fun n => gaussian_apply.2 _) (hFm z).aemeasurable (hlim z)).2.1
  obtain ⟨c, C, hcp, hC, h⟩ := tail_of_gaussian F hF hG h0
  refine ⟨c, C, hcp, hC, fun T hT => ?_⟩
  have h1 : ∀ᵐ g ∂normLGFLaw 2, g ∈ {h | ∃ z : ℂ, ‖z‖ ≤ R ∧ T < |heatMollify 1 (toC h) z|} → g ∈ {g | T ≤ ‖F g‖} := by
    filter_upwards [hNae] with g hg
    rintro ⟨z, hz, hlt⟩
    have h2 := (F g).norm_coe_le_norm ⟨z, mem_closedBall_zero_iff.2 hz⟩
    rw [hFe g hg] at h2
    exact hlt.le.trans h2
  exact (measure_mono_ae h1).trans (h T hT)

end AlmostSureLFPP.Exq
