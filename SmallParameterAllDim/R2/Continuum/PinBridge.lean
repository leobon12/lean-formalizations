import HigherDimLQGMetric.Sphere.Conv
import HigherDimLQGMetric.Field.SphereBump
import HigherDimLQGMetric.Frozen.SphereAvgSpec
import ConformalDimension.Planar.GFF
import LQGMetric.Field.CircleAvgRate
import LQGMetric.Field.CircleAvgIndep
import LQGMetric.Field.CircleAvgPairing
import LQGMetric.Field.GFFInvariance
import LQGMetric.Papers.GM.S1.FieldAux
import LQGMetric.Field.MeasurableAvg
import GaussianLQG.Probability.Gaussian

/-!
# The circle-average pin versus the sphere-average pin in the plane (packet RB-FAT2, part 1)

`normLGFLaw 2` (HigherDimLQGMetric) is the law of the whole-space LGF on `ℝ²` normalized by its unit *sphere* average
(`sphereAvg g 1 0 = 0`, mollifier `HigherDimLQGMetric.bumpTest`), while `LQGMetric.normGFFLaw` (GaussianLQG's moment bounds)
is the law of the whole-plane GFF on `ℂ` normalized by its unit *circle* average (`circleAvg h 1 0 = 0`, mollifier
`LQGMetric.bumpTest`). The two pins are different `limUnder`s. We do not identify them; it suffices that

* `pinX g = circleAvg (ofR2 g) 1 0` is a **centred Gaussian** under `normLGFLaw 2` (`hasGaussianLaw_pinX`): it is the a.s.
  limit of `⟨g, φₙ⟩ - ⟨g, ψₙ⟩` with `∫ φₙ = ∫ ψₙ = 1` (the circle mollifier minus the sphere mollifier, the latter tending to
  `sphereAvg g 1 0 = 0`), and a.s. limits of centred Gaussians are centred Gaussians (`LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto`);
* `pinG g = ofR2 g - pinX g` (constant shift) has law `normGFFLaw` under `normLGFLaw 2` (`map_pinG`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SmallParameterAllDim.R2.Continuum

open HigherDimLFPP (Rd)
open HigherDimLQGMetric (DistRd normLGFLaw sphereAvg)
open ConformalDimension.Planar (ofR2 toR2 pushTest)

/-- The unit circle average at `0` of the transported field: `pinX g = (T⁻¹ g)_1(0)`. -/
def pinX (g : DistRd 2) : ℝ := LQGMetric.circleAvg (ofR2 g) 1 0

/-- The transported field re-pinned by its circle average: `pinG g = T⁻¹ g - (T⁻¹ g)_1(0)`. -/
def pinG (g : DistRd 2) : LQGMetric.DistC := LQGMetric.addConst (ofR2 g) (-pinX g)

theorem measurable_pinX : Measurable pinX :=
  (LQGMetric.measurable_circleAvg_left 1 0).comp ConformalDimension.Planar.measurable_ofR2

instance isProbabilityMeasure_normLGFLaw_two : IsProbabilityMeasure (normLGFLaw 2) :=
  (HigherDimLQGMetric.normLGFLaw_spec_holds 2 le_rfl).1

/-- Under `normLGFLaw 2` the transported field is a whole-plane GFF. -/
theorem isWholePlaneGFF_ofR2 : LQGMetric.IsWholePlaneGFF (fun g : DistRd 2 => ofR2 g) (normLGFLaw 2) :=
  ConformalDimension.Planar.isWholeSpaceLGF_iff_ofR2.1 (HigherDimLQGMetric.normLGFLaw_spec_holds 2 le_rfl).2.1.1

theorem measurable_pinG : Measurable pinG :=
  (isWholePlaneGFF_ofR2.addConst measurable_pinX.neg).measurable

/-- `pinG` is a normalized whole-plane GFF under `normLGFLaw 2`. -/
theorem isNormalizedWPGFF_pinG : LQGMetric.IsNormalizedWPGFF pinG (normLGFLaw 2) := by
  refine ⟨isWholePlaneGFF_ofR2.addConst measurable_pinX.neg, ?_⟩
  filter_upwards [LQGMetric.CircleAvg.ae_circleAvg_addConst_one_zero isWholePlaneGFF_ofR2] with g hg
  rw [pinG, hg, pinX, add_neg_cancel]

/-- **The law of `pinG` is `normGFFLaw`.** -/
theorem map_pinG : (normLGFLaw 2).map pinG = LQGMetric.normGFFLaw :=
  (LQGMetric.GM.normGFFLaw_eq isNormalizedWPGFF_pinG).symm

/-- Integrals of functionals of `pinG` are `normGFFLaw` integrals. -/
theorem lintegral_comp_pinG {F : LQGMetric.DistC → ENNReal} (hF : Measurable F) :
    ∫⁻ g, F (pinG g) ∂(normLGFLaw 2) = ∫⁻ h, F h ∂LQGMetric.normGFFLaw := by
  rw [← map_pinG, lintegral_map hF measurable_pinG]

/-- The approximating differences: circle mollifier of `T⁻¹ g` minus the sphere mollifier of `g`. -/
def pinApprox (n : ℕ) (g : DistRd 2) : ℝ :=
  g (pushTest (LQGMetric.CircleAvg.circBump n 0 1)) - g (HigherDimLQGMetric.sphBump n 0 1)

theorem pinApprox_eq (n : ℕ) (g : DistRd 2) :
    pinApprox n g = LQGMetric.CircleAvg.mollAvg (ofR2 g) n 0 1 -
      HigherDimLQGMetric.sphereAvgSeq g 1 0 n := by
  rw [pinApprox, HigherDimLQGMetric.sphereAvgSeq_eq_apply_sphBump, LQGMetric.CircleAvg.mollAvg,
    LQGMetric.CircleAvg.circleAverage_pairing, ConformalDimension.Planar.ofR2_apply]

theorem integral_pushTest_circBump (n : ℕ) :
    ∫ x, pushTest (LQGMetric.CircleAvg.circBump n 0 1) x =
      ∫ x, (HigherDimLQGMetric.sphBump n (0 : Rd 2) 1) x := by
  rw [ConformalDimension.Planar.integral_pushTest, LQGMetric.CircleAvg.integral_circBump,
    HigherDimLQGMetric.integral_sphBump (by norm_num)]

/-- **`pinX` is a centred Gaussian under `normLGFLaw 2`.** -/
theorem hasGaussianLaw_pinX :
    HasGaussianLaw pinX (normLGFLaw 2) ∧ ∫ g, pinX g ∂(normLGFLaw 2) = 0 := by
  have hN := (HigherDimLQGMetric.normLGFLaw_spec_holds 2 le_rfl).2.1
  have hlgf : HigherDimLQGMetric.IsWholeSpaceLGF (fun g : DistRd 2 => g) (normLGFLaw 2) := hN.1
  have hY : ∀ n, HasGaussianLaw (pinApprox n) (normLGFLaw 2) := fun n =>
    hlgf.hasGaussianLaw_sub (integral_pushTest_circBump n)
  have hc : ∀ n, (normLGFLaw 2)[pinApprox n] = 0 := fun n =>
    hlgf.integral_sub_eq_zero (integral_pushTest_circBump n)
  have hlim : ∀ᵐ g ∂(normLGFLaw 2), Tendsto (fun n => pinApprox n g) atTop (𝓝 (pinX g)) := by
    filter_upwards [LQGMetric.CircleAvg.ae_tendsto_mollAvg isWholePlaneGFF_ofR2 0 one_pos,
      HigherDimLQGMetric.sphereAvg_spec 2 le_rfl (normLGFLaw 2) (fun g => g) hlgf.isLGFPlusCont 1 one_pos 0,
      hN.2] with g ⟨a, ha⟩ hs h0
    have hX : pinX g = a := by
      rw [pinX, LQGMetric.CircleAvg.circleAvg_eq_limUnder]
      exact ha.limUnder_eq
    have hs' : Tendsto (fun n => HigherDimLQGMetric.sphereAvgSeq g 1 0 n) atTop (𝓝 0) := by
      have : sphereAvg g 1 0 = 0 := h0
      rw [← this]
      exact hs
    simp_rw [pinApprox_eq]
    rw [hX, ← sub_zero a]
    exact ha.sub hs'
  obtain ⟨hG, hc0, -⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hY hc
    measurable_pinX.aemeasurable hlim
  exact ⟨hG, hc0⟩

/-- Exponential moments of `pinX`: `E e^{t X} = e^{t² Var X / 2}`. -/
theorem integral_exp_mul_pinX (t : ℝ) :
    Integrable (fun g => Real.exp (t * pinX g)) (normLGFLaw 2) ∧
    ∫ g, Real.exp (t * pinX g) ∂(normLGFLaw 2) =
      Real.exp (Var[pinX; normLGFLaw 2] * t ^ 2 / 2) := by
  obtain ⟨hG, h0⟩ := hasGaussianLaw_pinX
  have hlaw : HasLaw pinX (gaussianReal 0 (Var[pinX; normLGFLaw 2]).toNNReal) (normLGFLaw 2) :=
    GaussianLQG.hasLaw_of_hasGaussianLaw hG h0
  refine ⟨GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hlaw t, ?_⟩
  rw [GaussianLQG.integral_exp_mul_of_hasLaw_gaussianReal hlaw t]
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]

end SmallParameterAllDim.R2.Continuum
