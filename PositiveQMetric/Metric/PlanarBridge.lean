import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.Metric.Internal
import SLUMetricAPI2
import SupercriticalLQGUniqueness.Frozen.LSCMetricInternalSetDist

/-! # Exact bridge to the planar vocabulary

The planar `LSCMetric` subtype is preserved literally. Curve continuity,
length and actual internal metrics specialize without changing any topology.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric.LSCMetric

@[simp] theorem ofPlanar_apply (D : SupercriticalLQGUniqueness.LSCMetric) (p : ℂ × ℂ) :
    ofPlanar D p = D p := rfl

@[simp] theorem ofPlanar_isCurve (D : SupercriticalLQGUniqueness.LSCMetric)
    (P : ℝ → ℂ) (a b : ℝ) :
    (ofPlanar D).toExtMetric.IsCurve P a b ↔ D.IsCurve P a b := Iff.rfl

@[simp] theorem ofPlanar_len (D : SupercriticalLQGUniqueness.LSCMetric)
    (P : ℝ → ℂ) (a b : ℝ) :
    (ofPlanar D).toExtMetric.len P a b = D.len P a b := rfl

@[simp] theorem ofPlanar_internal (D : SupercriticalLQGUniqueness.LSCMetric)
    (U : Set ℂ) (p : U × U) :
    (ofPlanar D).toExtMetric.internal U p = D.internal U p :=
  (SupercriticalLQGUniqueness.LSCMetric.internal_eq_internalEDist D U p).symm

@[simp] theorem ofPlanar_internalSetDist (D : SupercriticalLQGUniqueness.LSCMetric)
    (U : Set ℂ) (K₁ K₂ : Set U) :
    (ofPlanar D).toExtMetric.internalSetDist U K₁ K₂ = D.internalSetDist U K₁ K₂ := by
  simp only [ExtMetric.internalSetDist,
    SupercriticalLQGUniqueness.LSCMetric.internalSetDist, ofPlanar_internal]

/-- The generic length predicate is exactly the planar library's repaired
finite-component predicate, not its stronger all-pairs path-existence predicate. -/
@[simp] theorem ofPlanar_isLength (D : SupercriticalLQGUniqueness.LSCMetric) :
    (ofPlanar D).toExtMetric.IsLength ↔ D.IsLengthSpace := by
  rw [SupercriticalLQGUniqueness.LSCMetric.isLengthSpace_iff_internal_univ]
  constructor
  · intro h x y
    exact ((ofPlanar D).toExtMetric.internal_univ h x y).symm.trans
      (ofPlanar_internal D univ _)
  · intro h x y
    have hi : (ofPlanar D).toExtMetric.pt '' univ = univ :=
      image_univ_of_surjective (fun z => ⟨z, rfl⟩)
    have hx := (ofPlanar_internal D univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩)).trans (h x y).symm
    unfold ExtMetric.internal at hx
    rw [hi] at hx
    exact hx

end PositiveQMetric.LSCMetric
