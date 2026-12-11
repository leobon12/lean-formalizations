import PositiveQMetric.Field.WholeSpace
import HigherDimLFPP.Exist.Discretize
import HigherDimLQGMetric.Sphere.Law

/-! # The geometric notation fixed at the start of §2 -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
namespace PositiveQMetric

instance dimension_neZero (d : Dimension) : NeZero d.1 := ⟨by have := d.2; omega⟩

/-- The source's `B_r(z) = z + (-r,r)^d`, with the library's coordinate box verbatim. -/
abbrev openCube {d : ℕ} (r : ℝ) (z : Space d) : Set (Space d) := HigherDimLFPP.DGZ.obox z r

theorem openCube_two_zero (d : ℕ) : openCube 2 (0 : Space d) = HigherDimLFPP.cube d :=
  (HigherDimLFPP.DGZ.cube_eq_obox d).symm

theorem isOpen_openCube {d : ℕ} (r : ℝ) (z : Space d) : IsOpen (openCube r z) :=
  HigherDimLFPP.DGZ.isOpen_obox z r

/-- The source's first coordinate vector on its dimension domain. -/
abbrev firstPoint (d : Dimension) : Space d.1 := HigherDimLFPP.e₁ d.1

theorem firstPoint_ne_zero (d : Dimension) : firstPoint d ≠ 0 :=
  HigherDimLFPP.e₁_ne_zero (by have := d.2; omega)

/-- Normalized Euclidean unit-sphere measure `σ`. -/
abbrev unitSphereMeasure (d : Dimension) : Measure (Space d.1) :=
  HigherDimLQGMetric.unitSphereProb d.1

instance unitSphereMeasure_probability (d : Dimension) : IsProbabilityMeasure (unitSphereMeasure d) :=
  HigherDimLQGMetric.isProbabilityMeasure_unitSphereProb (by have := d.2; omega)

/-- The source's translated radius-`r` Euclidean sphere probability measure `σ_{r,z}`. -/
abbrev sphereMeasure (d : Dimension) (r : Scale) (z : Space d.1) : Measure (Space d.1) :=
  HigherDimLQGMetric.sphMeas r.1 z

instance sphereMeasure_probability (d : Dimension) (r : Scale) (z : Space d.1) :
    IsProbabilityMeasure (sphereMeasure d r z) :=
  HigherDimLQGMetric.isProbabilityMeasure_sphMeas (by have := d.2; omega) r.1 z

end PositiveQMetric
