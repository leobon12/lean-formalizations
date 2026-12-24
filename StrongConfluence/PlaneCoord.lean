import StrongConfluence.PlaneCanonical
import StrongConfluence.PlaneTransport
import StrongConfluence.StatementCheckPin

/-!
# The coordinates `ℂ ≃ ℝ²`

The linear isometry `z ↦ (Re z, Im z)` and its inverse preserve Lebesgue measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory PositiveQMetric

namespace StrongConfluence.Plane

/-- `z ↦ (Re z, Im z)`, `ℂ ≃ ℝ²`. -/
def toSpace : ℂ ≃ₗᵢ[ℝ] Space 2 := Complex.orthonormalBasisOneI.repr

theorem measurePreserving_toSpace : MeasurePreserving toSpace := Complex.orthonormalBasisOneI.measurePreserving_repr

theorem measurePreserving_toSpace_symm : MeasurePreserving toSpace.symm := Complex.orthonormalBasisOneI.measurePreserving_repr_symm

end StrongConfluence.Plane
