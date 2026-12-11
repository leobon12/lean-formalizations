import PositiveQMetric.Field.ScalePairing
import PositiveQMetric.Field.CoordinateRealization
import HigherDimLQGMetric.LGF.GramLaw
import HigherDimLQGMetric.Sphere.Conv

/-! # A joint arbitrary-kernel realization, with intermediate smooth-test anchoring -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace PositiveQMetric

theorem inner_testNoiseVector_gramVec {d : ℕ} [NeZero d] (K : NoiseKernel d) (φ ψ : Test d) :
    ⟪testNoiseVector K (smoothPinnedTest φ), testNoiseVector K (smoothPinnedTest ψ)⟫ =
      ⟪HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ),
        HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta ψ)⟫ := by
  obtain ⟨M, D, hφ⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta φ
  obtain ⟨M', D', hψ⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta ψ
  rw [inner_testNoiseVector,
    HigherDimLQGMetric.inner_gramVec hφ (HigherDimLQGMetric.integral_subTheta φ)
      hψ (HigherDimLQGMetric.integral_subTheta ψ)]
  exact HigherDimLQGMetric.logCovRd_eq_logCovF hφ hψ

/-- Every white noise with every admissible kernel carries an actual random distribution
whose pairings are its all-scale integrals, anchored by the fixed smooth unit-mass test.
The anchoring is removed later by the source's point correction and sphere pinning. -/
theorem exists_smoothPinned_realization {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ H : Ω → Distribution d, Measurable H ∧
      ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)) := by
  obtain ⟨W₀, H₀, hW₀, hH₀, hp₀⟩ := HigherDimLQGMetric.exists_wn_realization
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  let Z : Ω → Test d → ℝ := fun ω φ => W (testNoiseVector K (smoothPinnedTest φ)) ω
  have hZ : Measurable Z := measurable_pi_iff.mpr fun φ => hW.measurable _
  have hgram := HigherDimLQGMetric.wnMap_eq_of_inner_eq hW hW₀
    (fun φ : Test d => testNoiseVector K (smoothPinnedTest φ))
    (fun φ : Test d => HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ))
    (inner_testNoiseVector_gramVec K)
  have hmodel : LQGDimension.ExistAsm.stdP.map
      (fun ω φ => W₀ (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ)) ω) =
      LQGDimension.ExistAsm.stdP.map (fun ω (φ : Test d) => H₀ ω φ) := by
    apply LQGMetric.WhiteNoise.map_eq_of_forall_finset'
      (measurable_pi_iff.mpr fun φ => hW₀.measurable _).aemeasurable
      (measurable_pi_iff.mpr fun φ =>
        (HigherDimLQGMetric.measurable_distOn_apply φ).comp hH₀.measurable).aemeasurable
    intro I
    apply Measure.map_congr
    have hp : ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, ∀ φ : I,
        W₀ (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ)) ω = H₀ ω φ :=
      ae_all_iff.mpr fun φ => (hp₀ φ).symm
    filter_upwards [hp] with ω hω
    funext φ
    exact hω φ
  exact exists_distribution_of_coordinate_law Z hZ H₀ hH₀.measurable (hgram.trans hmodel)

theorem smoothPinnedTest_of_integral_zero {d : ℕ} (φ : ZeroMeanTest d) :
    smoothPinnedTest φ.1 = φ := by
  apply Subtype.ext
  ext x
  simp [smoothPinnedTest_apply, HigherDimLQGMetric.subTheta, φ.2]

/-- The arbitrary-kernel realization has exactly the source's logarithmic covariance. -/
theorem isWholeSpaceLGF_of_smoothPinned_realization {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {H : Ω → Distribution d}
    (hH : Measurable H)
    (hp : ∀ φ : Test d,
      (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) :
    HigherDimLQGMetric.IsWholeSpaceLGF H P := by
  have he : ∀ φ : ZeroMeanTest d, (fun ω => H ω φ.1) =ᵐ[P] W (testNoiseVector K φ) :=
    fun φ => by simpa only [smoothPinnedTest_of_integral_zero] using hp φ.1
  refine ⟨hH, ?_, ?_, ?_⟩
  · exact (hW.isGaussianProcess_comp (testNoiseVector K)).congr fun φ => (he φ).symm
  · intro φ
    rw [integral_congr_ae (he φ), hW.integral_eq_zero]
  · intro φ ψ
    rw [HigherDimLFPP.covariance_congr_ae (he φ) (he ψ), hW.cov_eq,
      inner_testNoiseVector]

/-- The unit-sphere pinning of the joint arbitrary-kernel field is a normalized LGF. -/
theorem exists_joint_spherePinned_realization {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ H : Ω → Distribution d, Measurable H ∧
      (∀ φ : Test d,
        (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) ∧
      HigherDimLQGMetric.IsNormalizedLGF
        (fun ω => HigherDimLQGMetric.addConst (H ω)
          (-HigherDimLQGMetric.sphereAvg (H ω) 1 0)) P := by
  obtain ⟨H, hH, hp⟩ := exists_smoothPinned_realization hW K
  have hG := isWholeSpaceLGF_of_smoothPinned_realization hW K hH hp
  exact ⟨H, hH, hp, hG.isNormalizedLGF_normalize (by omega)
    (hG.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)⟩

end PositiveQMetric
