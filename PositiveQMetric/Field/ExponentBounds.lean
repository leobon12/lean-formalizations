import PositiveQMetric.Field.Normalizer
import HigherDimLFPP.Exist.CrudeBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import ConformalDimension.Chaos.NormCov
import ConformalDimension.Chaos.SphereGrid

/-!
# Elementary bounds for the paper's internal normalizer

The reference observable is the actual compact-mollifier, cube-internal point distance.
The deterministic distance comparison and lower-quantile argument are reused from
`HigherDimLFPP`; no sharp-band normalizer is substituted for the paper's median.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- A bound on the mollified field over the open reference cube bounds the actual path
infimum from both sides. -/
theorem internalPointDistance_exp_bounds (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : Scale) (h : Distribution d.1) {M : ℝ}
    (hM : ∀ x ∈ HigherDimLFPP.cube d.1, |mollify ρ ε h x| ≤ M) :
    Real.exp (-(|ξ| * M)) ≤ internalPointDistance ξ ρ ε h ∧
      internalPointDistance ξ ρ ε h ≤ Real.exp (|ξ| * M) := by
  have hd : 0 < d.1 := by have := d.2; omega
  exact ⟨HigherDimLFPP.exp_neg_le_lfppDistance hd (continuous_mollify ρ ε h) hM,
    HigherDimLFPP.lfppDistance_le_exp hd (continuous_mollify ρ ε h) hM⟩

/-- A supremum tail of probability at most `1/4` gives the two-sided lower-median bound.
The event is allowed to be nonmeasurable, since the probability is its outer measure. -/
theorem internalPointMedian_exp_bounds (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : Scale) (M : ℝ)
    (hM : wholeSpaceLaw d {h | ∃ x ∈ HigherDimLFPP.cube d.1,
      M ≤ |mollify ρ ε h x|} ≤ (4 : ℝ≥0∞)⁻¹) :
    Real.exp (-(|ξ| * M)) ≤ internalPointMedian d ξ ρ ε ∧
      internalPointMedian d ξ ρ ε ≤ Real.exp (|ξ| * M) := by
  rw [internalPointMedian, HigherDimLQGMetric.l6a_lowerMedian_eq_lowerQuantile_map _ _
    (measurable_internalPointDistance ξ ρ ε).aemeasurable]
  apply HigherDimLFPP.Crude.lowerQuantile_mem_Icc_of_measure_le
    (measurable_internalPointDistance ξ ρ ε).aemeasurable
    (by norm_num) (by norm_num) (δ := (4 : ℝ≥0∞)⁻¹) (by norm_num) (by norm_num)
  refine (measure_mono ?_).trans hM
  intro h hh
  by_contra hno
  have hb := internalPointDistance_exp_bounds d ξ ρ ε h (fun x hx => by
    exact le_of_lt (lt_of_not_ge (fun hge => hno ⟨x, hx, hge⟩)))
  rcases hh with hh | hh
  · exact (not_lt_of_ge hb.1) hh
  · exact (not_lt_of_ge hb.2) hh

/-- The same quantitative estimate after taking the logarithm. Positivity was proved for
the actual lower median independently of this estimate. -/
theorem abs_log_internalPointMedian_le (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : Scale) (M : ℝ)
    (hM : wholeSpaceLaw d {h | ∃ x ∈ HigherDimLFPP.cube d.1,
      M ≤ |mollify ρ ε h x|} ≤ (4 : ℝ≥0∞)⁻¹) :
    |Real.log (internalPointMedian d ξ ρ ε)| ≤ |ξ| * M := by
  obtain ⟨hlo, hhi⟩ := internalPointMedian_exp_bounds d ξ ρ ε M hM
  have hlo' := Real.log_le_log (Real.exp_pos _) hlo
  have hhi' := Real.log_le_log (internalPointMedian_pos d ξ ρ ε) hhi
  rw [Real.log_exp] at hlo' hhi'
  exact abs_le.mpr ⟨hlo', hhi'⟩


/-- All test pairings of the sphere-pinned field are jointly centered Gaussian, including
nonzero-mass tests. This follows by law transfer from the library's explicitly normalized
white-noise realization. -/
theorem wholeSpace_isGaussianProcess_apply (d : Dimension) :
    IsGaussianProcess (fun (φ : Test d.1) (h : Distribution d.1) => h φ) (wholeSpaceLaw d) := by
  letI : NeZero d.1 := ⟨by have := d.2; omega⟩
  have hd : 2 ≤ d.1 := by have := d.2; omega
  let P := LQGDimension.ExistAsm.stdP
  let W := ConformalDimension.Field.stdWN d.1
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d.1)
  let H := ConformalDimension.Chaos.hbar P W
  have hH : HigherDimLQGMetric.IsNormalizedLGF H P :=
    ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have hlaw : P.map H = wholeSpaceLaw d := wholeSpaceLaw_bridge d P hH
  have hG : IsGaussianProcess (fun (φ : Test d.1) ω => H ω φ) P := by
    refine (hW.isGaussianProcess_comp (fun φ : Test d.1 =>
      HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ) -
        (∫ x, φ x) • ConformalDimension.Chaos.sphVecLim d.1)).congr ?_
    intro φ
    exact (ConformalDimension.Chaos.hbar_ae hd hW φ).symm
  constructor
  intro I
  have hm : Measurable (fun h : Distribution d.1 => I.restrict (fun φ => h φ)) :=
    measurable_pi_iff.mpr fun i => HigherDimLQGMetric.measurable_distOn_apply i.1
  refine ⟨hm.aemeasurable, ?_⟩
  rw [← hlaw, Measure.map_map hm hH.1.measurable]
  exact (hG.hasGaussianLaw I).isGaussian_map

/-- Centering holds for arbitrary tests after the source's unit-sphere pinning. -/
theorem wholeSpace_integral_apply (d : Dimension) (φ : Test d.1) :
    ∫ h : Distribution d.1, h φ ∂wholeSpaceLaw d = 0 := by
  letI : NeZero d.1 := ⟨by have := d.2; omega⟩
  have hd : 2 ≤ d.1 := by have := d.2; omega
  let P := LQGDimension.ExistAsm.stdP
  let W := ConformalDimension.Field.stdWN d.1
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d.1)
  let H := ConformalDimension.Chaos.hbar P W
  have hH : HigherDimLQGMetric.IsNormalizedLGF H P :=
    ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have hlaw : P.map H = wholeSpaceLaw d := wholeSpaceLaw_bridge d P hH
  rw [← hlaw, integral_map hH.1.measurable.aemeasurable
    (HigherDimLQGMetric.measurable_distOn_apply φ).aestronglyMeasurable]
  rw [integral_congr_ae (ConformalDimension.Chaos.hbar_ae hd hW φ), hW.integral_eq_zero]

section CompactGaussian

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] [T2Space K]

private theorem pair_eval_measurableSpace :
    (inferInstance : MeasurableSpace (C(K, ℝ) × C(K, ℝ))) =
      MeasurableSpace.comap (fun p : C(K, ℝ) × C(K, ℝ) => fun x => (p.1 x, p.2 x))
        MeasurableSpace.pi := by
  change (MeasurableSpace.comap Prod.fst ContinuousMap.measurableSpace) ⊔
    (MeasurableSpace.comap Prod.snd ContinuousMap.measurableSpace) = _
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rw [← iSup_sup_eq]
  congr 1
  funext x
  change _ = MeasurableSpace.comap (fun p : C(K, ℝ) × C(K, ℝ) => (p.1 x, p.2 x))
    (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance)
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  rfl

private theorem compactGaussian_rotation (μ : Measure C(K, ℝ)) [IsProbabilityMeasure μ]
    (hG : IsGaussianProcess (fun x (f : C(K, ℝ)) => f x) μ)
    (h0 : ∀ x : K, ∫ f, f x ∂μ = 0) (θ : ℝ) :
    (μ.prod μ).map (ContinuousLinearMap.rotation θ) = μ.prod μ := by
  let R := ContinuousLinearMap.rotation (E := C(K, ℝ)) θ
  have hR : Measurable R := R.continuous.measurable
  let e : C(K, ℝ) × C(K, ℝ) → K → ℝ × ℝ := fun p x => (p.1 x, p.2 x)
  have he : Measurable e := measurable_pi_iff.mpr fun x =>
    ((continuous_eval_const x).measurable.comp measurable_fst).prodMk
      ((continuous_eval_const x).measurable.comp measurable_snd)
  have hfin (I : Finset K) :
      ((μ.prod μ).map R).map (fun p => I.restrict (e p)) =
        (μ.prod μ).map (fun p => I.restrict (e p)) := by
    let m : C(K, ℝ) → I → ℝ := fun f => I.restrict f
    have hm : Measurable m := measurable_pi_iff.mpr fun i => (continuous_eval_const i.1).measurable
    let ν := μ.map m
    have hν : IsGaussian ν := (hG.hasGaussianLaw I).isGaussian_map
    have hν0 : ∫ v, id v ∂ν = 0 := by
      rw [integral_map hm.aemeasurable (by fun_prop : AEStronglyMeasurable id ν)]
      ext i
      calc (∫ f, id (m f) ∂μ) i = ∫ f, m f i ∂μ :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).integral_comp_comm
            (hG.hasGaussianLaw I).integrable).symm
        _ = 0 := h0 i.1
    let s : (I → ℝ) × (I → ℝ) → I → ℝ × ℝ := fun p i => (p.1 i, p.2 i)
    have hs : Measurable s := measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    let r := ContinuousLinearMap.rotation (E := I → ℝ) θ
    have hr : Measurable r := r.continuous.measurable
    have hmr : Measurable (Prod.map m m) := hm.prodMap hm
    have hcomm : (fun p => I.restrict (e (R p))) = s ∘ r ∘ Prod.map m m := by
      funext p
      ext i <;> simp [e, R, r, m, s, ContinuousLinearMap.rotation_apply]
    have hc : (fun p => I.restrict (e p)) = s ∘ Prod.map m m := rfl
    have hei : Measurable (fun p => I.restrict (e p)) := measurable_pi_iff.mpr fun i =>
      ((continuous_eval_const i.1).measurable.comp measurable_fst).prodMk
        ((continuous_eval_const i.1).measurable.comp measurable_snd)
    rw [Measure.map_map hei hR]
    change (μ.prod μ).map (fun p => I.restrict (e (R p))) = _
    rw [hcomm, ← Measure.map_map hs (hr.comp hmr), ← Measure.map_map hr hmr,
      ← Measure.map_prod_map μ μ hm hm]
    rw [IsGaussian.map_rotation_eq_self hν0 θ, hc, ← Measure.map_map hs hmr,
      ← Measure.map_prod_map μ μ hm hm]
  have hproc := ProbabilityTheory.isProjectiveLimit_map
    (P := (μ.prod μ).map R) (X := fun x p => e p x) he.aemeasurable
  have hproc' := ProbabilityTheory.isProjectiveLimit_map
    (P := μ.prod μ) (X := fun x p => e p x) he.aemeasurable
  have hmaps : ((μ.prod μ).map R).map e = (μ.prod μ).map e := by
    apply hproc.unique
    intro I
    rw [hproc' I]
    exact (hfin I).symm
  ext S hS
  have hS' : @MeasurableSet _ (MeasurableSpace.comap e MeasurableSpace.pi) S := by
    rw [← pair_eval_measurableSpace]
    exact hS
  obtain ⟨T, hT, rfl⟩ := hS'
  have ht := congrArg (fun ν : Measure (K → ℝ × ℝ) => ν T) hmaps
  rw [Measure.map_apply he hT, Measure.map_apply he hT] at ht
  exact ht

/-- A centered continuous Gaussian process on a compact metric space has a Gaussian
exponential moment for its supremum norm. Finite-dimensional rotation invariance and the
proved Mathlib Fernique theorem are the only probabilistic inputs. -/
theorem compactGaussian_fernique (μ : Measure C(K, ℝ)) [IsProbabilityMeasure μ]
    (hG : IsGaussianProcess (fun x (f : C(K, ℝ)) => f x) μ)
    (h0 : ∀ x : K, ∫ f, f x ∂μ = 0) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun f => Real.exp (c * ‖f‖ ^ 2)) μ :=
  exists_integrable_exp_sq_of_map_rotation_eq_self (compactGaussian_rotation μ hG h0 _)


end CompactGaussian


/-- The actual compact-kernel convolution restricted to a compact working region. -/
def compactMollifiedField {d : ℕ} (ρ : Mollifier d) (ε : Scale)
    (K : TopologicalSpace.Compacts (Space d)) (h : Distribution d) : C(K, ℝ) :=
  ⟨fun x => mollify ρ ε h x.1, (continuous_mollify ρ ε h).comp continuous_subtype_val⟩

theorem measurable_compactMollifiedField {d : ℕ} (ρ : Mollifier d) (ε : Scale)
    (K : TopologicalSpace.Compacts (Space d)) : Measurable (compactMollifiedField ρ ε K) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ ε x.1)

/-- The fixed-scale compact supremum has a Gaussian exponential moment for the literal
arbitrary smooth compact mollifier. -/
theorem compactMollifiedField_fernique (d : Dimension) (ρ : Mollifier d.1) (ε : Scale)
    (K : TopologicalSpace.Compacts (Space d.1)) :
    ∃ c : ℝ, 0 < c ∧ Integrable
      (fun h => Real.exp (c * ‖compactMollifiedField ρ ε K h‖ ^ 2)) (wholeSpaceLaw d) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  let F := compactMollifiedField ρ ε K
  let μ := (wholeSpaceLaw d).map F
  have hF : Measurable F := measurable_compactMollifiedField ρ ε K
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr
    inferInstance
  have hG : IsGaussianProcess (fun x : K => fun f : C(K, ℝ) => f x) μ := by
    constructor
    intro I
    have hm : Measurable (fun f : C(K, ℝ) => I.restrict (fun x => f x)) :=
      measurable_pi_iff.mpr fun i => (continuous_eval_const i.1).measurable
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hF]
    exact (((wholeSpace_isGaussianProcess_apply d).comp_right
      (fun x : K => mollifierTest ρ ε x.1)).hasGaussianLaw I).isGaussian_map
  have h0 : ∀ x : K, ∫ f : C(K, ℝ), f x ∂μ = 0 := by
    intro x
    rw [integral_map hF.aemeasurable (continuous_eval_const x).measurable.aestronglyMeasurable]
    exact wholeSpace_integral_apply d (mollifierTest ρ ε x.1)
  obtain ⟨c, hc, hint⟩ := compactGaussian_fernique μ hG h0
  exact ⟨c, hc, hint.comp_aemeasurable hF.aemeasurable⟩


/-- Constant shifts commute with the literal compact convolution because the mollifier has
unit mass. -/
theorem mollify_addConst {d : ℕ} (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (c : ℝ) (x : Space d) :
    mollify ρ ε (HigherDimLQGMetric.addConst h c) x = mollify ρ ε h x + c := by
  rw [mollify, HigherDimLQGMetric.addConst_apply, integral_mollifierTest]
  simp only [mul_one]
  rfl

/-- The exact change of scale for the paper's compact convolution. -/
theorem mollify_affine_unit {d : ℕ} (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (z x : Space d) :
    mollify ρ ε h (ε.1 • x + z) =
      mollify ρ ⟨1, zero_lt_one⟩ (HigherDimLQGMetric.affineComp ε.1 z h) x := by
  change h (mollifierTest ρ ε (ε.1 • x + z)) =
    HigherDimLQGMetric.affineComp ε.1 z h (mollifierTest ρ ⟨1, zero_lt_one⟩ x)
  rw [HigherDimLQGMetric.affineComp_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  apply TestFunction.ext
  intro y
  change (ε.1 ^ d)⁻¹ * ρ.1 (ε.1⁻¹ • ((ε.1 • x + z) - y)) =
    (ε.1 ^ d)⁻¹ * (HigherDimLQGMetric.testAffinePull ε.1 z
      (mollifierTest ρ ⟨1, zero_lt_one⟩ x)) y
  rw [HigherDimLQGMetric.testAffinePull_apply ε.2.ne', mollifierTest_apply]
  simp only [one_pow, inv_one, one_mul, one_smul]
  congr 1
  congr 1
  rw [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ε.2.ne', one_smul]
  module

/-- A compact supremum tail for any fixed positive scale, with genuine finite constants. -/
theorem compactMollifiedField_tail (d : Dimension) (ρ : Mollifier d.1) (ε : Scale)
    (K : TopologicalSpace.Compacts (Space d.1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      wholeSpaceLaw d {h | T ≤ ‖compactMollifiedField ρ ε K h‖} ≤
        ENNReal.ofReal (C * Real.exp (-c * T ^ 2)) := by
  obtain ⟨c, hc, hint⟩ := compactMollifiedField_fernique d ρ ε K
  let C := ∫ h, Real.exp (c * ‖compactMollifiedField ρ ε K h‖ ^ 2) ∂wholeSpaceLaw d
  have hC : 1 ≤ C := by
    calc (1 : ℝ) = ∫ _ : Distribution d.1, (1 : ℝ) ∂wholeSpaceLaw d := by simp
      _ ≤ C := integral_mono (integrable_const _) hint fun h => Real.one_le_exp (by positivity)
  refine ⟨c, C, hc, by linarith, fun T hT => ?_⟩
  have ht := (hint.const_mul (Real.exp (-c * T ^ 2))).measure_le_integral
    (ae_of_all _ fun h => by positivity)
    (s := {h | T ≤ ‖compactMollifiedField ρ ε K h‖}) (fun h hh => ?_)
  · simpa only [integral_const_mul, mul_comm C] using ht
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    have hsq := pow_le_pow_left₀ hT hh 2
    nlinarith


/-- Gaussian tails on one cell of the smoothing scale. The constants are uniform in its
center on a fixed bounded region. -/
theorem exists_localMollifiedSup_tail (d : Dimension) (ρ : Mollifier d.1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ A : ℝ, 0 ≤ A →
      ∀ z : Space d.1, ‖z‖ ≤ R →
      wholeSpaceLaw d {h | ∃ x : Space d.1,
        ‖x - z‖ ≤ Real.sqrt d.1 * Real.exp (-t) ∧
        2 * A * t ≤ |mollify ρ ⟨Real.exp (-t), Real.exp_pos _⟩ h x|} ≤
          ENNReal.ofReal (C * Real.exp (-c * A ^ 2 * t)) := by
  let K : TopologicalSpace.Compacts (Space d.1) :=
    ⟨Metric.closedBall 0 (Real.sqrt d.1), isCompact_closedBall _ _⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  obtain ⟨c, C, hc, hC, htail⟩ := compactMollifiedField_tail d ρ ⟨1, zero_lt_one⟩ K
  let V := ConformalDimension.Chaos.sphVarConst d.1 R
  refine ⟨min c (1 / 4), C + 2, max 1 V, lt_min hc (by norm_num), by linarith,
    le_max_left _ _, fun t ht A hA z hz => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 V).trans ht
  have ht0 : 0 < t := by linarith
  have htV : V ≤ t := (le_max_right 1 V).trans ht
  let ε : Scale := ⟨Real.exp (-t), Real.exp_pos _⟩
  have hε1 : ε.1 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let F : Distribution d.1 → Distribution d.1 := fun h => HigherDimLQGMetric.addConst
    (HigherDimLQGMetric.affineComp ε.1 z h) (-HigherDimLQGMetric.sphereAvg h ε.1 z)
  have hF : Measurable F := HigherDimLQGMetric.measurable_addConst.comp
    ((HigherDimLQGMetric.measurable_affineComp ε.1 z).prodMk
      (HigherDimLQGMetric.measurable_sphereAvg_left ε.1 z).neg)
  have hFlaw : (wholeSpaceLaw d).map F = wholeSpaceLaw d := wholeSpace_scaling d ε z
  let B : Set (Distribution d.1) := {h | A * t ≤ ‖compactMollifiedField ρ ⟨1, zero_lt_one⟩ K (F h)‖}
  let S : Set (Distribution d.1) := {h | A * t ≤ |HigherDimLQGMetric.sphereAvg h ε.1 z|}
  have hB : wholeSpaceLaw d B ≤ ENNReal.ofReal (C * Real.exp (-c * (A * t) ^ 2)) := by
    have hm := (measurable_compactMollifiedField ρ ⟨1, zero_lt_one⟩ K).norm
    have hset : MeasurableSet {h : Distribution d.1 |
      A * t ≤ ‖compactMollifiedField ρ ⟨1, zero_lt_one⟩ K h‖} :=
      measurableSet_le measurable_const hm
    change wholeSpaceLaw d (F ⁻¹' {h | A * t ≤ ‖compactMollifiedField ρ ⟨1, zero_lt_one⟩ K h‖}) ≤ _
    rw [← Measure.map_apply hF hset, hFlaw]
    exact htail (A * t) (by positivity)
  have hS : wholeSpaceLaw d S ≤ ENNReal.ofReal (2 * Real.exp (-(A ^ 2 * t / 4))) := by
    have hh := (wholeSpaceLaw_characterization d).2.1
    have hd : 2 ≤ d.1 := by have := d.2; omega
    have hvar := ConformalDimension.Chaos.variance_sphereAvg_le hd hh ε.2 hε1 hz
    change _ ≤ -Real.log (Real.exp (-t)) + V at hvar
    rw [Real.log_exp, neg_neg] at hvar
    simp only [id_eq] at hvar
    have hlaw := ConformalDimension.Chaos.hasLaw_sphereAvg hd hh ε.2 z
    have ht := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw (by positivity : 0 < 2 * t)
      ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le (by linarith :
        Var[(fun h : Distribution d.1 => HigherDimLQGMetric.sphereAvg h ε.1 z); wholeSpaceLaw d] ≤ 2 * t))
      (by positivity : 0 ≤ A * t)
    have he : -(A * t) ^ 2 / (2 * (2 * t)) = -(A ^ 2 * t / 4) := by
      field_simp
      ring
    rw [he] at ht
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ht
  have hsub : {h : Distribution d.1 | ∃ x : Space d.1,
      ‖x - z‖ ≤ Real.sqrt d.1 * Real.exp (-t) ∧ 2 * A * t ≤ |mollify ρ ε h x|} ⊆ B ∪ S := by
    rintro h ⟨x, hx, hlarge⟩
    by_contra hno
    have hB' : ‖compactMollifiedField ρ ⟨1, zero_lt_one⟩ K (F h)‖ < A * t :=
      lt_of_not_ge fun hb => hno (Or.inl hb)
    have hS' : |HigherDimLQGMetric.sphereAvg h ε.1 z| < A * t :=
      lt_of_not_ge fun hs => hno (Or.inr hs)
    let y := ε.1⁻¹ • (x - z)
    have hy : y ∈ K := by
      change ‖y - 0‖ ≤ Real.sqrt d.1
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ε.2)]
      change ε.1⁻¹ * ‖x - z‖ ≤ Real.sqrt d.1
      calc ε.1⁻¹ * ‖x - z‖ ≤ ε.1⁻¹ * (Real.sqrt d.1 * ε.1) :=
            mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ε.2.le)
        _ = Real.sqrt d.1 := by field_simp [ε.2.ne']
    have hexy : ε.1 • y + z = x := by
      rw [smul_smul, mul_inv_cancel₀ ε.2.ne', one_smul, sub_add_cancel]
    have he := mollify_affine_unit ρ ε h z y
    rw [hexy] at he
    have hm : mollify ρ ε h x = compactMollifiedField ρ ⟨1, zero_lt_one⟩ K (F h) ⟨y, hy⟩ +
        HigherDimLQGMetric.sphereAvg h ε.1 z := by
      change mollify ρ ε h x = mollify ρ ⟨1, zero_lt_one⟩ (F h) y + _
      dsimp only [F]
      rw [mollify_addConst, ← he]
      ring
    have hnorm := (compactMollifiedField ρ ⟨1, zero_lt_one⟩ K (F h)).norm_coe_le_norm ⟨y, hy⟩
    rw [Real.norm_eq_abs] at hnorm
    rw [hm] at hlarge
    linarith [abs_add_le (compactMollifiedField ρ ⟨1, zero_lt_one⟩ K (F h) ⟨y, hy⟩)
      (HigherDimLQGMetric.sphereAvg h ε.1 z)]
  have hmain := (measure_mono hsub).trans ((measure_union_le B S).trans (add_le_add hB hS))
  refine hmain.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp (-c * (A * t) ^ 2) ≤ Real.exp (-(min c (1 / 4)) * A ^ 2 * t) := by
    apply Real.exp_le_exp.mpr
    have h1 := min_le_left c (1 / 4)
    have hb : min c (1 / 4) * A ^ 2 * t ≤ c * (A * t) ^ 2 := by
      calc min c (1 / 4) * A ^ 2 * t ≤ c * A ^ 2 * t := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg A)) ht0.le
        _ ≤ c * A ^ 2 * (t * t) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = c * (A * t) ^ 2 := by ring
    linarith
  have he2 : Real.exp (-(A ^ 2 * t / 4)) ≤ Real.exp (-(min c (1 / 4)) * A ^ 2 * t) := by
    apply Real.exp_le_exp.mpr
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right c (1 / 4)) (sq_nonneg A)) ht0.le
    linarith
  nlinarith

/-- Elementary logarithmic supremum bound for the paper's arbitrary compact smoothing.
This is the Gaussian input needed for finiteness of (2.9); it uses no distance exponent. -/
theorem exists_mollifiedSup_log_tail (d : Dimension) (ρ : Mollifier d.1) :
    ∃ A T : ℝ, 0 < A ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      wholeSpaceLaw d {h | ∃ x ∈ HigherDimLFPP.cube d.1,
        A * t ≤ |mollify ρ ⟨Real.exp (-t), Real.exp_pos _⟩ h x|} ≤ (4 : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨c, C, T, hc, hC, hT, hlocal⟩ := exists_localMollifiedSup_tail d ρ
    (Real.sqrt d.1 * 2) (by positivity)
  let A := Real.sqrt (((d.1 : ℝ) + 1) / c)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA2 : c * A ^ 2 = (d.1 : ℝ) + 1 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ ((d.1 : ℝ) + 1) / c)]
    field_simp
  let N : ℝ := 5 ^ d.1 * C
  have hN : 0 < N := by positivity
  refine ⟨2 * A, max T (Real.log (4 * N)), by positivity,
    hT.trans (le_max_left _ _), fun t ht => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := hT.trans htT
  have ht0 : 0 ≤ t := by linarith
  let ε : Scale := ⟨Real.exp (-t), Real.exp_pos _⟩
  let G := HigherDimLFPP.Osc.grid (0 : Space d.1) 2 ε.1
  let B : Space d.1 → Set (Distribution d.1) := fun z => {h | ∃ x : Space d.1,
    ‖x - z‖ ≤ Real.sqrt d.1 * ε.1 ∧ 2 * A * t ≤ |mollify ρ ε h x|}
  have hpt : ∀ z ∈ G, wholeSpaceLaw d (B z) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 2 * t)) := by
    intro z hz
    apply hlocal t htT A hA.le z
    have hb := HigherDimLFPP.Osc.grid_subset_box (0 : Space d.1) (by norm_num : (0 : ℝ) ≤ 2) ε.2 hz
    simpa only [sub_zero] using HigherDimLFPP.Osc.norm_sub_le_of_mem_box (by norm_num : (0 : ℝ) ≤ 2) hb
  have hsub : {h : Distribution d.1 | ∃ x ∈ HigherDimLFPP.cube d.1,
      (2 * A) * t ≤ |mollify ρ ε h x|} ⊆ ⋃ z ∈ G, B z := by
    rintro h ⟨x, hx, hlarge⟩
    have hxB := HigherDimLFPP.Osc.closure_cube_subset_box (subset_closure hx)
    refine mem_biUnion (HigherDimLFPP.Osc.gridOf_mem_grid (0 : Space d.1) ε.2 hxB) ?_
    exact ⟨x, HigherDimLFPP.Osc.norm_sub_gridOf_le (0 : Space d.1) ε.2 hxB, hlarge⟩
  have hsum := (measure_mono hsub).trans ((measure_biUnion_finset_le G B).trans (Finset.sum_le_sum hpt))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg G.card)] at hsum
  have hcard : (G.card : ℝ) ≤ 5 ^ d.1 * Real.exp ((d.1 : ℝ) * t) := by
    have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht0
    have hb : 2 * 2 / ε.1 + 1 ≤ 5 * Real.exp t := by
      change 2 * 2 / Real.exp (-t) + 1 ≤ _
      rw [Real.exp_neg, div_inv_eq_mul]
      linarith
    calc (G.card : ℝ) ≤ (2 * 2 / ε.1 + 1) ^ d.1 :=
          HigherDimLFPP.Osc.card_grid_le _ (by norm_num) ε.2
      _ ≤ (5 * Real.exp t) ^ d.1 := pow_le_pow_left₀ (by positivity) hb _
      _ = 5 ^ d.1 * Real.exp ((d.1 : ℝ) * t) := by rw [mul_pow, Real.exp_nat_mul]
  have he : (G.card : ℝ) * (C * Real.exp (-c * A ^ 2 * t)) ≤ N * Real.exp (-t) := by
    calc (G.card : ℝ) * (C * Real.exp (-c * A ^ 2 * t))
        ≤ (5 ^ d.1 * Real.exp ((d.1 : ℝ) * t)) * (C * Real.exp (-c * A ^ 2 * t)) := by gcongr
      _ = N * Real.exp (-t) := by
        rw [show -c * A ^ 2 * t = -(c * A ^ 2) * t by ring, hA2]
        dsimp [N]
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
  have hsmall : N * Real.exp (-t) ≤ 1 / 4 := by
    calc N * Real.exp (-t) ≤ N * Real.exp (-Real.log (4 * N)) := by
          gcongr
          exact (le_max_right T (Real.log (4 * N))).trans ht
      _ = 1 / 4 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  have hq : ENNReal.ofReal ((1 : ℝ) / 4) = (4 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  exact hsum.trans ((ENNReal.ofReal_le_ofReal (he.trans hsmall)).trans hq.le)

/-- Two-sided logarithmic bounds for the paper's true cube-internal lower median. -/
theorem exists_internalPointMedian_log_bounds (d : Dimension) (ρ : Mollifier d.1) :
    ∃ A ε₀ : ℝ, 0 < A ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ξ : ℝ, ∀ ε : Scale, ε.1 ≤ ε₀ →
      |Real.log (internalPointMedian d ξ ρ ε)| ≤ |ξ| * A * Real.log (1 / ε.1) := by
  obtain ⟨A, T, hA, hT, htail⟩ := exists_mollifiedSup_log_tail d ρ
  refine ⟨A, Real.exp (-T), hA, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith),
    fun ξ ε hε => ?_⟩
  have ht : T ≤ -Real.log ε.1 := by
    have hh := Real.log_le_log ε.2 hε
    rw [Real.log_exp] at hh
    linarith
  have he : (⟨Real.exp (-(-Real.log ε.1)), Real.exp_pos _⟩ : Scale) = ε := by
    apply Subtype.ext
    simp only [neg_neg, Real.exp_log ε.2]
  have h := htail (-Real.log ε.1) ht
  rw [he] at h
  have hlog : -Real.log ε.1 = Real.log (1 / ε.1) := by rw [one_div, Real.log_inv]
  rw [hlog] at h
  simpa only [mul_assoc] using abs_log_internalPointMedian_le d ξ ρ ε (A * Real.log (1 / ε.1)) h

/-- The median is trapped between genuine powers of the positive approximation scale.
This gives the claimed finiteness without assuming that any exponent limit exists. -/
theorem exists_internalPointMedian_polynomial_bounds (d : Dimension) (ρ : Mollifier d.1) :
    ∃ A ε₀ : ℝ, 0 < A ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ξ : ℝ, ∀ ε : Scale, ε.1 ≤ ε₀ →
      ε.1 ^ (|ξ| * A) ≤ internalPointMedian d ξ ρ ε ∧
        internalPointMedian d ξ ρ ε ≤ ε.1 ^ (-(|ξ| * A)) := by
  obtain ⟨A, ε₀, hA, hε₀, hε₀1, hb⟩ := exists_internalPointMedian_log_bounds d ρ
  refine ⟨A, ε₀, hA, hε₀, hε₀1, fun ξ ε hε => ?_⟩
  have h := abs_le.mp (hb ξ ε hε)
  rw [one_div, Real.log_inv] at h
  have hp := internalPointMedian_pos d ξ ρ ε
  constructor
  · rw [Real.rpow_def_of_pos ε.2]
    rw [← Real.exp_log hp]
    apply Real.exp_le_exp.mpr
    nlinarith [h.1]
  · rw [Real.rpow_def_of_pos ε.2]
    rw [← Real.exp_log hp]
    apply Real.exp_le_exp.mpr
    nlinarith [h.2]

end PositiveQMetric
