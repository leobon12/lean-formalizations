import ChargeContinuity.StatementModification
import StrongConfluence.PlaneTransport

/-!
# The canonical metrics of the finished libraries, for all `d ≥ 2` (the paper, Section 9.2)

| dimension, charge | canonical metric at the parameter `ψ` | charge |
|---|---|---|
| `d = 2`, every `ψ > 0` | strong Liouville quantum gravity metric of Ding and Gwynne (Definition 1.7), `IsStrongLQGMetric` | the exponent `Q(ψ)` of the left-right crossings, `IsLFPPExponent` |
| `d ≥ 3`, every `ψ > 0`, charge of any sign or zero | strong metric with parameters `(ψ, q)`, `AllChargeCovariance.IsStrongMetric`: Definition 1.1 of the paper on positive charge, and Definition 1.1 of the paper on nonpositive charge | the set-to-set charge `setCharge K ψ` |

At each `ψ > 0` such a metric exists, and it is unique up to a deterministic factor, which (N) fixes. So "the canonical metrics normalized by (N)" is: any family with `IsCanonicalMetric` and `IsNormalized`.
The planar library lives on `ℂ`. Its metric is carried to `ℝ²` by the isometry `x + iy ↦ (x,y)`; then one theorem covers all `d ≥ 2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositiveQMetric AllChargeCovariance StrongConfluence

namespace ChargeContinuity

/-- `x + iy ↦ (x, y)`, the isometry `ℂ ≃ ℝ²`. -/
def planeIso : ℂ ≃ₗᵢ[ℝ] Space 2 := Complex.orthonormalBasisOneI.repr

/-- **A metric assignment on `ℂ` as one on `ℝ²`**: with `A : ℂ → ℝ²` the isometry, `D_g(x,y) = D⁰_{g∘A}(A⁻¹x, A⁻¹y)` (`Plane.carry_apply`). -/
def ofPlane (D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric) : Distr 2 → LSCMetric (Space 2) := Plane.carry planeIso fun g => LSCMetric.ofPlanar (D g)

/-- **`D` is a canonical metric at the parameter `ψ > 0` in dimension `d`, with charge `q`.** There is no hypothesis on the sign of `q`. The kernel `K` only serves to define `setCharge K ψ`, which does not depend on it (`AllChargeCovariance.ST.setCharge_kernel`). -/
inductive IsCanonicalMetric (ψ : ℝ) : (d : ℕ) → (q : ℝ) → (Distr d → LSCMetric (Space d)) → Prop
  /-- `d = 2` -/
  | plane (hψ : ψ ∈ Set.Ioi (0 : ℝ)) {Q : ℝ} (hQ : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ Q) {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric}
      (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ⟨ψ, hψ⟩ Q D) : IsCanonicalMetric ψ 2 Q (ofPlane D)
  /-- `d ≥ 3` -/
  | higher (hψ : 0 < ψ) {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {D : Distr d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D) : IsCanonicalMetric ψ d (setCharge K ψ) D

end ChargeContinuity
