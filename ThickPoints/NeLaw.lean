import ThickPoints.StatementDefs
import PositiveQMetric.Field.CoordinateRealization
import HigherDimLQGMetric.LGF.Exists

/-! # Step F9a, part 3: a log field on `ℝ^j` from vectors in the white noise of `ℝ^d` with the right inner products -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (subTheta gramVec logCovF logCovRd)
open scoped RealInnerProductSpace

namespace ThickPoints.Ne

variable {d j : ℕ}

/-- Two white noises, of dimensions `d` and `j`: families of vectors with the same inner products have the same law. -/
theorem map_eq_of_inner_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {W : WhiteNoiseIndex d → Ω → ℝ} {W' : WhiteNoiseIndex j → Ω' → ℝ}
    (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {T : Type*} (F : T → WhiteNoiseIndex d) (F' : T → WhiteNoiseIndex j) (hF : ∀ s t, ⟪F s, F t⟫ = ⟪F' s, F' t⟫) :
    P.map (fun ω t => W (F t) ω) = P'.map (fun ω t => W' (F' t) ω) := by
  have := hW.isProbabilityMeasure
  have := hW'.isProbabilityMeasure
  refine LQGMetric.WhiteNoise.map_eq_of_forall_finset' (measurable_pi_iff.2 fun t => hW.measurable (F t)).aemeasurable (measurable_pi_iff.2 fun t => hW'.measurable (F' t)).aemeasurable fun I => ?_
  exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec (ι := I) (U := fun i => W (F i)) (V := fun i => W' (F' i)) (hW.hasGaussianLaw_fintype fun i : I => F i)
    (hW'.hasGaussianLaw_fintype fun i : I => F' i) (fun i => hW.measurable _) (fun i => hW'.measurable _) (fun i => hW.memLp _ 2 ENNReal.ofNat_ne_top)
    (fun i => hW'.memLp _ 2 ENNReal.ofNat_ne_top) (fun i => hW.integral_eq_zero _) (fun i => hW'.integral_eq_zero _) fun i k => by rw [hW.cov_eq, hW'.cov_eq, hF]

/-- **A log field with prescribed vectors.** -/
theorem exists_logField (hj : 1 ≤ j) (V : Test j → WhiteNoiseIndex d) (hV : ∀ φ ψ, ⟪V φ, V ψ⟫ = logCovF (subTheta φ) (subTheta ψ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ φ : Test j, (fun ω => h ω φ) =ᵐ[P] W (V φ) := by
  have : NeZero j := ⟨by omega⟩
  have := hW.isProbabilityMeasure
  obtain ⟨W', h', hW', hh', hhW⟩ := HigherDimLQGMetric.exists_wn_realization hj
  have := hW'.isProbabilityMeasure
  have hG : ∀ φ ψ : Test j, ⟪V φ, V ψ⟫ = ⟪gramVec (subTheta φ), gramVec (subTheta ψ)⟫ := fun φ ψ => by
    obtain ⟨M₁, D₁, h₁⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta φ
    obtain ⟨M₂, D₂, h₂⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta ψ
    rw [hV, HigherDimLQGMetric.inner_gramVec h₁ (HigherDimLQGMetric.integral_subTheta φ) h₂ (HigherDimLQGMetric.integral_subTheta ψ)]
  have hE : Measurable fun ω (φ : Test j) => h' ω φ := measurable_pi_iff.2 fun φ => (HigherDimLQGMetric.measurable_distOn_apply φ).comp hh'.measurable
  have hM' : Measurable fun ω (φ : Test j) => W' (gramVec (subTheta φ)) ω := measurable_pi_iff.2 fun φ => hW'.measurable _
  have hlaw : P.map (fun ω (φ : Test j) => W (V φ) ω) = (LQGDimension.ExistAsm.stdP).map fun ω (φ : Test j) => h' ω φ := by
    rw [map_eq_of_inner_eq hW hW' V (fun φ => gramVec (subTheta φ)) hG]
    refine LQGMetric.WhiteNoise.map_eq_of_forall_finset' (X := fun φ : Test j => W' (gramVec (subTheta φ))) (X' := fun (φ : Test j) ω => h' ω φ) hM'.aemeasurable hE.aemeasurable fun I => ?_
    refine Measure.map_congr ?_
    have h1 : ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, ∀ i : I, h' ω i.1 = W' (gramVec (subTheta i.1)) ω := ae_all_iff.2 fun i => hhW i.1
    filter_upwards [h1] with ω hω
    funext i
    exact (hω i).symm
  obtain ⟨h, hm, hae⟩ := exists_distribution_of_coordinate_law (fun ω (φ : Test j) => W (V φ) ω) (measurable_pi_iff.2 fun φ => hW.measurable _) h' hh'.measurable hlaw
  have hae' : ∀ φ : Test j, (fun ω => h ω φ) =ᵐ[P] W (V φ) := hae
  refine ⟨h, ?_, hae'⟩
  have hmean : ∀ φ : HigherDimLQGMetric.TestRd0 j, ∫ ω, h ω φ.1 ∂P = 0 := fun φ => by rw [integral_congr_ae (hae' φ.1), hW.integral_eq_zero]
  refine ⟨hm, (hW.isGaussianProcess_comp fun φ : HigherDimLQGMetric.TestRd0 j => V φ.1).congr fun φ => (hae' φ.1).symm, hmean, fun φ ψ => ?_⟩
  obtain ⟨M₁, D₁, h₁⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ.1
  obtain ⟨M₂, D₂, h₂⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn ψ.1
  have hm1 := (hW.memLp (V φ.1) 2 (by norm_num)).ae_eq (hae' φ.1).symm
  have hm2 := (hW.memLp (V ψ.1) 2 (by norm_num)).ae_eq (hae' ψ.1).symm
  rw [covariance_eq_sub hm1 hm2, hmean φ, zero_mul, sub_zero, integral_congr_ae ((hae' φ.1).mul (hae' ψ.1))]
  simp only [Pi.mul_apply]
  rw [HigherDimLQGMetric.wn_integral_mul hW, hV, HigherDimLQGMetric.subTheta_of_integral_eq_zero φ.2, HigherDimLQGMetric.subTheta_of_integral_eq_zero ψ.2]
  exact (HigherDimLQGMetric.logCovRd_eq_logCovF h₁ h₂).symm

end ThickPoints.Ne
