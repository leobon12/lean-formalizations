import SupercriticalLQGUniqueness.Frozen.IsExtMetric
import Mathlib.Topology.MetricSpace.Basic

/-! # Extended metrics, without an ambient topology

The distance axioms are reused verbatim from the planar library: that predicate
was already polymorphic. `Space` keeps the distance topology distinct from any
ambient topology on the same points. All definitions apply in particular to ℝ^d.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- A separating extended metric (§1, p. 3). -/
structure ExtMetric (α : Type*) where
  dist : α × α → ℝ≥0∞
  isExtMetric : SupercriticalLQGUniqueness.IsExtMetric dist

namespace ExtMetric
variable {α : Type*}

instance : CoeFun (ExtMetric α) (fun _ => α × α → ℝ≥0∞) := ⟨ExtMetric.dist⟩

@[ext] theorem ext {D E : ExtMetric α} (h : ∀ p, D p = E p) : D = E := by
  cases D; cases E
  congr 1
  exact funext h

@[simp] theorem self (D : ExtMetric α) (x : α) : D (x, x) = 0 := D.isExtMetric.1 x

@[simp] theorem eq_zero_iff (D : ExtMetric α) (x y : α) : D (x, y) = 0 ↔ x = y :=
  ⟨D.isExtMetric.2.1 x y, fun h => h ▸ D.self x⟩

theorem comm (D : ExtMetric α) (x y : α) : D (x, y) = D (y, x) :=
  D.isExtMetric.2.2.1 x y

theorem triangle (D : ExtMetric α) (x y z : α) : D (x, z) ≤ D (x, y) + D (y, z) :=
  D.isExtMetric.2.2.2 x y z

/-- The same points, carrying precisely the extended metric topology of `D`. -/
def Space (_D : ExtMetric α) : Type _ := α

/-- Identity from ambient points to metric points. This need not be continuous. -/
def pt (D : ExtMetric α) : α → D.Space := id

/-- Identity from metric points to ambient points. -/
def val (D : ExtMetric α) : D.Space → α := id

instance (D : ExtMetric α) : EMetricSpace D.Space where
  edist x y := D (x, y)
  edist_self := D.self
  edist_comm := D.comm
  edist_triangle := D.triangle
  eq_of_edist_eq_zero := fun h => (D.eq_zero_iff _ _).mp h

@[simp] theorem val_pt (D : ExtMetric α) (x : α) : D.val (D.pt x) = x := rfl
@[simp] theorem pt_val (D : ExtMetric α) (x : D.Space) : D.pt (D.val x) = x := rfl
@[simp] theorem edist_pt (D : ExtMetric α) (x y : α) : edist (D.pt x) (D.pt y) = D (x, y) := rfl

/-- Two points belong to the same finite-distance component. -/
def FiniteDist (D : ExtMetric α) (x y : α) : Prop := D (x, y) < ∞

theorem finiteDist_equivalence (D : ExtMetric α) : Equivalence D.FiniteDist := by
  refine ⟨fun x => by simp [FiniteDist], ?_, ?_⟩
  · intro x y h
    simpa only [FiniteDist, D.comm y x] using h
  · intro x y z hxy hyz
    exact (D.triangle x y z).trans_lt (ENNReal.add_lt_top.mpr ⟨hxy, hyz⟩)

/-- The finite-distance component of a base point, in the metric topology. -/
abbrev Component (D : ExtMetric α) (x : α) : Type _ :=
  {y : D.Space // D.FiniteDist x (D.val y)}

theorem component_edist_ne_top (D : ExtMetric α) (x : α) (y z : D.Component x) :
    edist y z ≠ ⊤ := by
  exact ne_of_lt (D.finiteDist_equivalence.trans
    (D.finiteDist_equivalence.symm y.2) z.2)

/-- Ordinary metric on a finite-distance component. Finiteness is proved before
`ENNReal.toReal` is used by the library construction. -/
@[instance_reducible] def componentMetricSpace (D : ExtMetric α) (x : α) : MetricSpace (D.Component x) :=
  EMetricSpace.toMetricSpace (D.component_edist_ne_top x)

/-- A nonsingular point has finite distance to a distinct point (§1). -/
def Nonsingular (D : ExtMetric α) (x : α) : Prop :=
  ∃ y, y ≠ x ∧ D.FiniteDist x y

/-- Restrict the distance to a subset; this is not the internal length metric. -/
def restrict (D : ExtMetric α) (U : Set α) : ExtMetric U where
  dist p := D (p.1, p.2)
  isExtMetric := ⟨fun x => D.self x, fun _ _ h => Subtype.ext ((D.eq_zero_iff _ _).mp h),
    fun x y => D.comm x y, fun x y z => D.triangle x y z⟩

@[simp] theorem restrict_apply (D : ExtMetric α) (U : Set α) (p : U × U) :
    D.restrict U p = D (p.1, p.2) := rfl

end ExtMetric
end PositiveQMetric
