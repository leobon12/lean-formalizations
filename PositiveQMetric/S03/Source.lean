import PositiveQMetric.S03.SourceBridge
import PositiveQMetric.S03.DecompositionSymmetry
import PositiveQMetric.S03.SourceProbability
import PositiveQMetric.S03.RawBound
import PositiveQMetric.S03.SharedExponent

/-!
# §3 for the actual field of §2

Paper §3, text lines 662–853 (PDF pp. 13–16): (3.1), (3.2), (3.3), (3.4) and
Proposition 3.3 / (3.5), stated for the actual F-0 fields on the given white-noise
space: the fine random distribution `Fd` (`IsFineVersion` at cutoff one), the
continuous sharp versions `H_k` (`IsSharpVersion`), the stationary convolution field
`X_t = Fd * ρ_{2^{-t}}` and the fine convolution remainder `X^f_{k,t}`
(see `PositiveQMetric/S03/SourceBridge.lean`).

The three field inputs of SV-03.1 (`ConvolutionDecompositionInput`,
`ConvolutionSymmetryInput`, `FineRestrictionInput`) are discharged here by
`SourceBridge`; the hypotheses below are only the defining properties of the
white noise, the kernel and mollifier supports, and the field versions.
The exponent identification (3.2) keeps exactly one input, Lemma 2.7's buffered
comparison `BufferedPointComparisonInput` (SV-02.12).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped NNReal ENNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {Fd : Ω → Distribution d}
  {Hs : ℝ≥0 → Space d → Ω → ℝ}

omit [NeZero d] [MeasurableSpace Ω] in
/-- SV-03.1, (3.1): the integer split `X_n = H_m * ρ_{r_n} + X^f_{m,n}` holds for every
outcome, every `m ≤ n` and every point. -/
theorem fine_convolution_split_source (ρ : Mollifier d)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (ω : Ω) (m n : ℕ) (hmn : m ≤ n)
    (x : Space d) :
    sourceStationary ρ Fd n ω x =
      coarseConvolution ρ (fun t => sourceSharp Hs hc t ω) m n x +
        sourceFine ρ Fd Hs hc (natCutoffs m n hmn) ω x :=
  stationaryField_split ρ n (Fd ω) (sourceSharp Hs hc m ω) x

/-- SV-03.1, (3.1): the whole fine process at `z + r_m ·` has the law of `X_{n-m}`. -/
theorem fine_convolution_scaling_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {m n : ℕ} (hmn : m ≤ n) (z : Space d) :
    IdentDistrib (fun ω => fieldPullback (rscale m) z
        (sourceFine ρ Fd Hs (fun k => (hH k).continuous) (natCutoffs m n hmn) ω))
      (sourceStationary ρ Fd ((n - m : ℕ) : ℝ≥0)) P P :=
  fine_convolution_scaling (convolutionDecompositionInput_source hW K hF ρ hH) hmn z

/-- SV-03.1, (3.1): the coarse and fine summands are independent. -/
theorem fine_convolution_independent_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {m n : ℕ} (hmn : m ≤ n) :
    IndepFun (fun ω => coarseConvolution ρ
        (fun t => sourceSharp Hs (fun k => (hH k).continuous) t ω) m n)
      (sourceFine ρ Fd Hs (fun k => (hH k).continuous) (natCutoffs m n hmn)) P :=
  fine_convolution_independent (convolutionDecompositionInput_source hW K hF ρ hH) hmn

/-- SV-03.1: the fine field is stationary and invariant under every orthogonal map,
in particular under signed coordinate permutations. -/
theorem fine_convolution_stationary_isometry_source (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {m n : ℕ} (hmn : m ≤ n)
    (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IdentDistrib (fun ω => (sourceFine ρ Fd Hs (fun k => (hH k).continuous)
        (natCutoffs m n hmn) ω).comp ⟨fun x => z + O x, continuous_const.add O.continuous⟩)
      (sourceFine ρ Fd Hs (fun k => (hH k).continuous) (natCutoffs m n hmn)) P P :=
  fine_convolution_stationary_isometry (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ) hmn z O

/-- SV-03.2: the reference quantile `b_n(q)` of the actual field is positive. -/
theorem point_quantile_pos_source (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) (ξ q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n := by
  have := hW.isProbabilityMeasure
  exact point_quantile_pos hd P _ (fun k => measurable_sourceStationary ρ hF.measurable k)
    ξ q hq0 hq1 n

/-- SV-03.2: the probability guarantee `P[D_n(0,e₁;B₂) ≤ b_n(q)] ≥ q`, atoms allowed. -/
theorem point_quantile_cdf_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) (ξ q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ENNReal.ofReal q ≤ P {ω | pointDistance ξ (fun k => sourceStationary ρ Fd k) n ω ≤
      pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n} := by
  have := hW.isProbabilityMeasure
  exact point_quantile_cdf P _ (fun k => measurable_sourceStationary ρ hF.measurable k)
    ξ q hq0 hq1 n

/-- SV-03.2, (3.2) for the actual field: `(1 + limsup log₂ b_n(q)/n)/ξ = Q(ξ)`, with the
shared internal point median and upper exponent (2.8)–(2.9). The only remaining input
is Lemma 2.7's buffered comparison (SV-02.12). -/
theorem point_exponent_eq_source (dd : Dimension) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Fd : Ω → Distribution dd.1) (ρ : Mollifier dd.1) (ξ q : ℝ)
    (hcomp : BufferedPointComparisonInput
      (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q) (internalPointMedian dd ξ ρ)) :
    (1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ =
      upperDistanceExponent dd ξ ρ :=
  point_exponent_eq_shared dd ξ ρ P _ q hcomp

/-- SV-03.6, (3.3) for the actual fine field: one level-`m` site is bad with probability
at most `2d(1-q)`. -/
theorem meshGood_failure_source (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ξ q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {m n : ℕ} (hmn : m ≤ n) (Wplus : Set (Space d)) (v : HigherDimLFPP.Perc.Zd d) :
    P (fineGoodLabel P (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
      ξ q Wplus m n hmn v)ᶜ ≤ 2 * d * (1 - ENNReal.ofReal q) := by
  have := hW.isProbabilityMeasure
  exact meshGood_failure hd P (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (fun t => measurable_sourceStationary ρ hF.measurable t) ξ q hq0 hq1 hmn Wplus v

/-- SV-03.6: the good label uses only the noise in its `R_g = 2+R_K+Rρ` footprint. -/
theorem meshGood_noise_local_source (K : NoiseKernel d) (hW : IsWhiteNoise P W)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {m n : ℕ} (hmn : m ≤ n)
    (ξ q : ℝ) (Wplus : Set (Space d)) (v : HigherDimLFPP.Perc.Zd d) :
    MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (rscale m) v) ((2 + R_K + Rρ) * rscale m)) (rscale m)]
      (fineGoodLabel P (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
        ξ q Wplus m n hmn v) :=
  meshGood_noise_local P W (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hmn ξ _ Wplus v

/-- SV-03.8, (3.4) for the actual field: one measurable event per terminal cutoff,
with uniform constants and the summable tail. -/
theorem good_mesh_event_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (z : Space d) (R : ℝ) :
    ∃ q₀ c C : ℝ, ∃ B : ℕ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n) ∧
        (P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n,
          ω ∈ regularSplitEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
            (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) ∧
          ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P (sourceStationary ρ Fd)
              (sourceFine ρ Fd Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P (sourceStationary ρ Fd)
              (sourceFine ρ Fd Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  have := hW.isProbabilityMeasure
  exact good_mesh_event hd P hW (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (fun t => measurable_sourceStationary ρ hF.measurable t)
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) z R

/-- **Proposition 3.3** for the actual field: (3.4) and, on the same event, the raw
successive-mesh bound (3.5) simultaneously for every `r ∈ [M,n]`, every bounded nonempty
`S`, open `U`, working set `W' ⊆ W⁺` whose tubes fit, and every endpoint pair, together
with the cube-boundary diameter clause. The constants `A = 17+Rρ`,
`C = 2·47^d+30√d+1` and the boundary constant depend only on `d`, `Rρ` and `C₀`. -/
theorem proposition_3_3_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (z : Space d) (R : ℝ) :
    ∃ q₀ c C : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ ξ q : ℝ, 0 < ξ → q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n) ∧
        (P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n,
          (∀ r : ℕ, M ≤ r → r ≤ n → ∀ S U W' : Set (Space d), IsOpen U → S.Nonempty →
            Bornology.IsBounded S → W' ⊆ cbox z R →
            (∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j S ⊆ U ∩ W') →
            ∀ x ∈ S, ∀ y ∈ S, maxDistance x y ≤ rscale r →
              weightedDistanceIn ξ (sourceStationary ρ Fd n ω) U x y ≤ ENNReal.ofReal
                (rawChainConstant d * rawChainBudget ξ
                  (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                  (fun j => sourceStationary ρ Fd j ω)
                  (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q)
                  (rawTubeConstant Rρ) S r n)) ∧
          (∀ r : ℕ, M ≤ r → r ≤ n → ∀ (c' : Space d) (a C₀ : ℝ), 0 ≤ a → 0 < C₀ →
            2 * a ≤ C₀ * rscale r → ∀ U W' : Set (Space d), IsOpen U → W' ⊆ cbox z R →
            (∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j (lsph c' a) ⊆ U ∩ W') →
              (⨆ x : lsph c' a, ⨆ y : lsph c' a,
                weightedDistanceIn ξ (sourceStationary ρ Fd n ω) U x y) ≤
              ENNReal.ofReal (rawBoundaryConstant d C₀ * rawChainBudget ξ
                (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                (fun j => sourceStationary ρ Fd j ω)
                (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q)
                (rawTubeConstant Rρ) (lsph c' a) r n)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨q₀, c, C, B, hq₀, hq₀1, hc, hC, _hB, hev⟩ :=
    good_mesh_event_source hd hW K hF ρ hH hK hRρ hρ z R
  refine ⟨q₀, c, C, hq₀, hq₀1, hc, hC, ?_⟩
  intro ξ q hξ hq hq1 M n hMn
  obtain ⟨hmeas, hprob, _⟩ := hev ξ q hq hq1 M n hMn
  have hq0 : 0 < q := hq₀.trans hq
  have hX := fun t => measurable_sourceStationary ρ hF.measurable t
  refine ⟨hmeas, hprob, fun ω hω => ⟨?_, ?_⟩⟩
  · intro r hMr hrn S U W' hU hSn hSb hW' hfit x hx y hy hxy
    exact raw_successive_mesh_bound hd P ρ _ _ _ hX ξ q hξ hq0 hq1 hRρ hρ
      (subset_refl (cbox z R)) hMn hω hMr hrn hU hSn hSb hW' hfit hx hy hxy
  · intro r hMr hrn c' a C₀ ha hC₀ hsize U W' hU hW' hfit
    exact raw_cube_boundary_bound hd P ρ _ _ _ hX ξ q hξ hq0 hq1 hRρ hρ
      (subset_refl (cbox z R)) hMn hω hMr hrn ha hC₀ hsize hU hW' hfit

end PositiveQMetric

#print axioms PositiveQMetric.fine_convolution_split_source
#print axioms PositiveQMetric.fine_convolution_scaling_source
#print axioms PositiveQMetric.fine_convolution_independent_source
#print axioms PositiveQMetric.fine_convolution_stationary_isometry_source
#print axioms PositiveQMetric.point_quantile_pos_source
#print axioms PositiveQMetric.point_quantile_cdf_source
#print axioms PositiveQMetric.point_exponent_eq_source
#print axioms PositiveQMetric.meshGood_failure_source
#print axioms PositiveQMetric.meshGood_noise_local_source
#print axioms PositiveQMetric.good_mesh_event_source
#print axioms PositiveQMetric.proposition_3_3_source
