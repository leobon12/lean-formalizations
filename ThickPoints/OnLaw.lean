import ThickPoints.StatementCheckKernel
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The law of a band at finitely many points (step G11) -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open HigherDimLFPP (bandVec)
open scoped RealInnerProductSpace

namespace ThickPoints.On

variable {d : ℕ} {K : Space d → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem sum_bandCov (hK : IsBandKernel K) (s t : ℝ) {ι : Type*} [Fintype ι] (z : ι → Space d) (a : ι → ℝ) :
    ∑ i, ∑ j, a i * a j * bandCov K s t (z i) (z j) = ‖∑ i, a i • bandVec K (2 ^ (-t)) (2 ^ (-s)) (z i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, ST.inner_bandVec hK (Real.rpow_pos_of_pos two_pos _), bandCov, mul_assoc]

theorem bandCov_comm (hK : IsBandKernel K) (s t : ℝ) (x y : Space d) : bandCov K s t x y = bandCov K s t y x := by
  unfold bandCov
  rw [← ST.inner_bandVec hK (Real.rpow_pos_of_pos two_pos _), ← ST.inner_bandVec hK (Real.rpow_pos_of_pos two_pos _), real_inner_comm]

theorem posSemidef_bandCov (hK : IsBandKernel K) (s t : ℝ) {ι : Type*} [Fintype ι] (z : ι → Space d) :
    (Matrix.of fun i j => bandCov K s t (z i) (z j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_) fun a => ?_
  · simp [bandCov_comm hK s t (z i) (z j)]
  · have h : star a ⬝ᵥ (Matrix.of fun i j => bandCov K s t (z i) (z j)).mulVec a = ∑ i, ∑ j, a i * a j * bandCov K s t (z i) (z j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply, Pi.star_apply, star_trivial]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h, sum_bandCov hK]; positivity

/-- **The finite-dimensional laws of a band**: `(H_{s,t}(z_i))_i` is the centered Gaussian vector with covariance `C_{s,t}(z_i,z_j)`. -/
theorem map_isBand (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {s t : ℝ} {H : Space d → Ω → ℝ} (hH : IsBand P W K s t H) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → Space d) : P.map (fun ω => WithLp.toLp 2 fun i => H (z i) ω) = multivariateGaussian 0 (Matrix.of fun i j => bandCov K s t (z i) (z j)) := by
  have := hW.isProbabilityMeasure
  have hm : Measurable fun ω => (WithLp.toLp 2 fun i => H (z i) ω : EuclideanSpace ℝ ι) := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => hH.measurable (z i))
  have : IsProbabilityMeasure (P.map (fun ω => (WithLp.toLp 2 fun i => H (z i) ω : EuclideanSpace ℝ ι))) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_multivariateGaussian (posSemidef_bandCov hK s t z), charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hlaw := hW.hasLaw_fintype (fun i => bandVec K (2 ^ (-t)) (2 ^ (-s)) (z i)) (fun i => ξ i)
  have hae : ∀ᵐ ω ∂P, ∀ i, H (z i) ω = W (bandVec K (2 ^ (-t)) (2 ^ (-s)) (z i)) ω := ae_all_iff.2 fun i => hH.ae_eq (z i)
  have h1 : ∫ ω, Complex.exp ((inner ℝ (WithLp.toLp 2 fun i => H (z i) ω : EuclideanSpace ℝ ι) ξ : ℝ) * Complex.I) ∂P =
      ∫ ω, Complex.exp (((1 : ℝ) : ℂ) * ((∑ i, ξ i * W (bandVec K (2 ^ (-t)) (2 ^ (-s)) (z i)) ω : ℝ) : ℂ) * Complex.I) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    simp only [PiLp.inner_apply, hω, RCLike.inner_apply, conj_trivial, Complex.ofReal_one, one_mul]
  have h2 := charFun_gaussianReal (μ := 0) (v := (‖∑ i, ξ i • bandVec K (2 ^ (-t)) (2 ^ (-s)) (z i)‖ ^ 2).toNNReal) 1
  rw [← hlaw.map_eq, charFun_apply_real, integral_map hlaw.aemeasurable (by fun_prop)] at h2
  rw [h1, h2, Real.coe_toNNReal _ (sq_nonneg _), ← sum_bandCov hK s t z]
  have h3 : (ξ : ι → ℝ) ⬝ᵥ (Matrix.of fun i j => bandCov K s t (z i) (z j)).mulVec ξ = ∑ i, ∑ j, ξ i * ξ j * bandCov K s t (z i) (z j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3]; simp

end ThickPoints.On
