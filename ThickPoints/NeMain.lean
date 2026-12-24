import ThickPoints.NeTrace
import ThickPoints.NeLaw

/-! # Step F9a: the log field on `ℝ^j` from the white noise on `ℝ^d` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (subTheta theta logCovF logCovRd)
open scoped RealInnerProductSpace

namespace ThickPoints.Ne

variable {d j : ℕ} {K : Space d → ℝ}

theorem memLp_traceFun_test [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (φ : Test j) : MemLp (RT1.traceFun K ι φ) 2 volume := by
  obtain ⟨M, D, h⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ
  exact memLp_traceFun hK ι h

theorem traceFun_subTheta [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (φ : Test j) :
    RT1.traceFun K ι (subTheta φ) =ᵐ[volume] fun p => RT1.traceFun K ι φ p - (∫ x, φ x) * RT1.traceFun K ι (theta j) p := by
  obtain ⟨M, D, h⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ
  obtain ⟨M', D', h'⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn (theta j)
  filter_upwards [ae_integrable_ker hK ι h, ae_integrable_ker hK ι h'] with p h1 h2
  rw [traceFun_eq, traceFun_eq, traceFun_eq, ← integral_const_mul, ← integral_sub h1 (h2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [subTheta]
  ring

/-- The vector `V_φ - (∫ φ) V_θ`. -/
def pinVec [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (φ : Test j) : WhiteNoiseIndex d :=
  (memLp_traceFun_test hK ι φ).toLp - (∫ x, φ x) • (memLp_traceFun_test hK ι (theta j)).toLp

theorem coeFn_pinVec [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (φ : Test j) : pinVec hK ι φ =ᵐ[volume] RT1.traceFun K ι (subTheta φ) := by
  have h1 := (memLp_traceFun_test hK ι φ).coeFn_toLp
  have h2 := (memLp_traceFun_test hK ι (theta j)).coeFn_toLp
  have h3 := Lp.coeFn_smul (∫ x, φ x) (memLp_traceFun_test hK ι (theta j)).toLp
  have h4 := Lp.coeFn_sub (memLp_traceFun_test hK ι φ).toLp ((∫ x, φ x) • (memLp_traceFun_test hK ι (theta j)).toLp)
  filter_upwards [h1, h2, h3, h4, traceFun_subTheta hK ι φ] with p h1 h2 h3 h4 h5
  rw [pinVec, h4, Pi.sub_apply, h3, Pi.smul_apply, h1, h2, h5, smul_eq_mul]

theorem inner_pinVec [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (φ ψ : Test j) : ⟪pinVec hK ι φ, pinVec hK ι ψ⟫ = logCovF (subTheta φ) (subTheta ψ) := by
  obtain ⟨M, D, h⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta φ
  obtain ⟨M', D', h'⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta ψ
  rw [← integral_traceFun_mul hK ι h h' (HigherDimLQGMetric.integral_subTheta φ) (HigherDimLQGMetric.integral_subTheta ψ), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_pinVec hK ι φ, coeFn_pinVec hK ι ψ] with p h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
  simp only [conj_trivial, mul_comm, RCLike.re_to_real]

/-- **The field, for probability spaces in every universe**, with the test `θ = theta j` of the library. -/
theorem exists_traceField (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (hj : 1 ≤ j) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ (φ : Test j) (v v' : WhiteNoiseIndex d), v =ᵐ[volume] RT1.traceFun K ι φ → v' =ᵐ[volume] RT1.traceFun K ι (theta j) →
      ∀ᵐ ω ∂P, h ω φ = W v ω - (∫ x, φ x) * W v' ω := by
  have : NeZero j := ⟨by omega⟩
  obtain ⟨h, hh, hae⟩ := exists_logField hj (pinVec hK ι) (inner_pinVec hK ι) hW
  refine ⟨h, hh, fun φ v v' hv hv' => ?_⟩
  have e1 : v = (memLp_traceFun_test hK ι φ).toLp := Lp.ext (hv.trans (MemLp.coeFn_toLp _).symm)
  have e2 : v' = (memLp_traceFun_test hK ι (theta j)).toLp := Lp.ext (hv'.trans (MemLp.coeFn_toLp _).symm)
  have e3 : pinVec hK ι φ = v - (∫ x, φ x) • v' := by rw [e1, e2, pinVec]
  filter_upwards [hae φ, hW.sub_ae v ((∫ x, φ x) • v'), hW.smul_ae (∫ x, φ x) v'] with ω h1 h2 h3
  rw [h1, e3, h2, h3]

/-- **Step F9a.** -/
theorem main_F9a : RT1.StF9a := by
  intro d j K ι hK hj
  have : NeZero j := ⟨by omega⟩
  refine ⟨memLp_traceFun_test hK ι, fun φ ψ hφ hψ => ?_, theta j, HigherDimLQGMetric.integral_theta, fun P W hW => exists_traceField hK ι hj hW⟩
  obtain ⟨M, D, h⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ
  obtain ⟨M', D', h'⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn ψ
  rw [integral_traceFun_mul hK ι h h' hφ hψ]
  exact (HigherDimLQGMetric.logCovRd_eq_logCovF h h').symm

end ThickPoints.Ne
