import ChargeContinuity.D9Loc
import ChargeContinuity.P3
import ChargeContinuity.SkelQSim

/-!
# `StQ2b`, part 3: the metric of `g` in a rotated ball

`ae_sim`: almost surely `D_u^g(O(o+rx), O(o+ry)) = s_u · D_u^{g'}(x,y)` for all `x`, `y`, where `g'` is the field `g(O·)` pinned at `(o,r)` and `s_u` its unit: the similarity clause of Definition 1.1 at `(0,1,O)`, then `P3.ae_co` for the whole-space field `g(O·)` at `(o,r)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsWholeSpaceField)
open NonposCharge (Setup)
open HigherDimLQGMetric (affineComp)
open ChargeContinuity.Skel
open scoped Distributions ENNReal

namespace ChargeContinuity.Q2b
variable {d : ℕ}

theorem affineComp_one_zero (g : Distr d) : affineComp 1 0 g = g := by
  ext ψ
  simp [affineComp]
  rfl

variable [NeZero d] {K : NoiseKernel d}

theorem similarO_one (O : Space d ≃ₗᵢ[ℝ] Space d) (g : Distr d) : similarO one_pos O 0 g = rotF O g := by
  rw [similarO, Can.similar_eq (NeZero.pos d), affineComp_one_zero, rotF]

theorem ae_sim {u : ℝ} {X : ℝ → ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K u (X u) D) (η : PinDensity (Space d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d}
    (hg : IsWholeSpaceField g P) (O : Space d ≃ₗᵢ[ℝ] Space d) (o : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ x y : Space d, (D (g ω)).toExtMetric (O (o + r • x), O (o + r • y)) = ENNReal.ofReal (unitS η X u (rotF O (g ω)) o r) * (D (pinF η (rotF O (g ω)) o r)).toExtMetric (x, y) := by
  have h1 := hD.similarity P g (ST.isAdmissible_of_field hg) 0 1 one_pos O
  have h2 := P3.ae_co hD η P (ST.isAdmissible_of_field (D9.field_rotF hg O)) o hr
  filter_upwards [h1, h2] with ω h1 h2 x y
  have e1 := h1 (o + r • x) (o + r • y)
  simp only [zero_add, one_smul, Real.one_rpow, ENNReal.ofReal_one, one_mul, similarO_one] at e1
  have hu := unitS_pos η X u (rotF O (g ω)) o hr
  rw [h2]
  exact Eq.trans e1 (ofReal_inv_mul hu _).symm

end ChargeContinuity.Q2b
