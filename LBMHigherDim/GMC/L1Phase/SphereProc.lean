import LBMHigherDim.GMC.L1Phase.SphereCov
import LQGMetric.Field.CircleAvgIndep

/-!
# The joint Gaussian process of spherical averages and test-function pairings (packet LBM-GMC1)

For a normalized LGF `h` (`d ≥ 2`), the family `Z(inl (r,x)) = h_r(x)` (`r > 0`), `Z(inr φ) = (h, φ)` is a centred
Gaussian process (`isGaussianProcess_jointProc`, from GMCTilings' `IsCovField` and the a.s. convergence of the mollified
spheres, LQGMetric's `isGaussianProcess_of_ae_tendsto`). Its covariances (GMCTilings' `covariance_sphereAvg`,
`covariance_sphereAvg_apply`) are recorded in `cov_jointProc_*`. This is the process on which the good-points engine
compares the spherical averages with the mollifier.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The index set: spheres `(r, x)`, `r > 0`, and test functions. -/
abbrev SphIdx (d : ℕ) : Type := ({r : ℝ // 0 < r} × Rd d) ⊕ TestRd d

/-- The joint process `Z(inl (r,x)) = h_r(x)`, `Z(inr φ) = (h, φ)`. -/
noncomputable def jointProc {Ω : Type*} (h : Ω → DistRd d) : SphIdx d → Ω → ℝ
  | .inl q => fun ω => sphereAvg (h ω) q.1.1 q.2
  | .inr φ => fun ω => h ω φ

theorem jointProc_inl {Ω : Type*} (h : Ω → DistRd d) (q : {r : ℝ // 0 < r} × Rd d) :
    jointProc h (.inl q) = fun ω => sphereAvg (h ω) q.1.1 q.2 := rfl

theorem jointProc_inr {Ω : Type*} (h : Ω → DistRd d) (φ : TestRd d) :
    jointProc h (.inr φ) = fun ω => h ω φ := rfl

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

theorem measurable_jointProc (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (i : SphIdx d) :
    Measurable (jointProc h i) := by
  rcases i with q | φ
  · exact IsNormalizedLGF.measurable_sphereAvg hH hd q.1.1 q.2
  · exact (IsNormalizedLGF.isCovField hd hH).measurable_apply φ

theorem integral_jointProc (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (i : SphIdx d) :
    ∫ ω, jointProc h i ω ∂P = 0 := by
  rcases i with q | φ
  · have h0 := (hH.1.hasGaussianLaw_sphereAvg_sub hd q.1.2 one_pos q.2 0).2
    refine Eq.trans (integral_congr_ae ?_) h0
    filter_upwards [hH.2] with ω hω
    simp only [jointProc_inl, hω, sub_zero]
  · exact (IsNormalizedLGF.isCovField hd hH).centered φ

/-- **The joint process is a centred Gaussian process.** -/
theorem isGaussianProcess_jointProc (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) :
    IsGaussianProcess (jointProc h) P := by
  have hC := IsNormalizedLGF.isCovField hd hH
  let τ : ℕ → SphIdx d → TestRd d := fun n i => match i with
    | .inl q => sphMol (covEps n) q.2 q.1.1
    | .inr φ => φ
  refine LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := fun n i ω => h ω (τ n i))
    (fun n => hC.gaussian.comp_right (τ n)) (fun n i => hC.centered _) (measurable_jointProc hH hd) ?_
  intro i
  rcases i with q | φ
  · exact IsNormalizedLGF.ae_tendsto_sphMol hH hd q.1.2 q.2
  · exact ae_of_all _ fun ω => tendsto_const_nhds

theorem cov_jointProc_inr_inr (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (φ ψ : TestRd d) :
    cov[jointProc h (.inr φ), jointProc h (.inr ψ); P] = covBil φ ψ :=
  (IsNormalizedLGF.isCovField hd hH).cov φ ψ

theorem cov_jointProc_inr_inl (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {m : TestRd d} (hm : ∫ y, m y = 1)
    (q : {r : ℝ // 0 < r} × Rd d) :
    cov[jointProc h (.inr m), jointProc h (.inl q); P] =
      potS m q.1.1 q.2 - lrS q.1.1 q.2 - sphA m + kappaSphere d := by
  rw [covariance_comm]
  exact IsNormalizedLGF.covariance_sphereAvg_apply hH hd q.1.2 q.2 hm

theorem cov_jointProc_inl_inr (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {m : TestRd d} (hm : ∫ y, m y = 1)
    (q : {r : ℝ // 0 < r} × Rd d) :
    cov[jointProc h (.inl q), jointProc h (.inr m); P] =
      potS m q.1.1 q.2 - lrS q.1.1 q.2 - sphA m + kappaSphere d :=
  IsNormalizedLGF.covariance_sphereAvg_apply hH hd q.1.2 q.2 hm

theorem cov_jointProc_inl_inl (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (q q' : {r : ℝ // 0 < r} × Rd d) :
    cov[jointProc h (.inl q), jointProc h (.inl q'); P] =
      logEnergy (sphMeas q.1.1 q.2) (sphMeas q'.1.1 q'.2) - lrS q.1.1 q.2 - lrS q'.1.1 q'.2 + kappaSphere d :=
  IsNormalizedLGF.covariance_sphereAvg hH hd q.1.2 q'.1.2 q.2 q'.2

theorem cov_jointProc_inl_self (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (q : {r : ℝ // 0 < r} × Rd d) :
    cov[jointProc h (.inl q), jointProc h (.inl q); P] = -Real.log q.1.1 + 2 * kappaSphere d - 2 * lrS q.1.1 q.2 := by
  rw [covariance_self (measurable_jointProc hH hd _).aemeasurable]
  exact IsNormalizedLGF.variance_sphereAvg hH hd q.1.2 q.2

end Normalized

end LBMHigherDim
