import PositiveQMetric.S17.Comparison
import Mathlib.MeasureTheory.Measure.Basic

/-!
# SV-18.25: the scalar squeeze and its simultaneous Weyl extension

Proposition 13.31, paper text lines 4388–4512. These are the final algebraic
steps after equality of the optimal constants. They include infinite distances
and preserve one event for every continuous perturbation and all point pairs.
Equality of the optimal constants is the separate obligation SV-18.24.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PositiveQMetric

/-- Equal deterministic comparison bounds squeeze every extended distance,
including infinity, without an additional exceptional event. -/
theorem scalar_identity_of_matching_bounds {X : Type*} (D E : ExtMetric X)
    {c C : ℝ} (h : MetricComparable D E c C) (heq : c = C) :
    ∀ x y, E (x, y) = ENNReal.ofReal C * D (x, y) := by
  intro x y
  exact le_antisymm (h.upper x y) (heq ▸ h.lower x y)

/-- A fixed positive metric multiplier commutes with actual weighted path
infima in every constraint. Both curve classes and weighted lengths are
transported by the already proved comparison calculus. -/
theorem scalar_identity_weighted {X : Type*} (D E : ExtMetric X)
    {c : ℝ} (hc : 0 < c)
    (heq : ∀ x y, E (x, y) = ENNReal.ofReal c * D (x, y))
    (w : X → ℝ) (K : Set X) (x y : X) :
    E.weightedDistOn w K (x, y) = ENNReal.ofReal c * D.weightedDistOn w K (x, y) := by
  have hcomp : MetricComparable D E c c :=
    ⟨hc, le_rfl, fun x y => (heq x y).ge, fun x y => (heq x y).le⟩
  exact le_antisymm (hcomp.weightedDistOn_compare w K x y).2
    (hcomp.weightedDistOn_compare w K x y).1

/-- The same-event continuous-Weyl implication in SV-18.25. This lemma only
consumes a scalar identity already proved on the base field and the literal
simultaneous Weyl identities; it does not assert the missing rigidity proof. -/
theorem scalar_identity_under_simultaneous_weyl
    {Ω H X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (P : Measure Ω) (h : Ω → H) (D E : H → ExtMetric X)
    (add : H → C(X, ℝ) → H) (ξ : ℝ) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ᵐ ω ∂P, ∀ x y, E (h ω) (x, y) = ENNReal.ofReal c * D (h ω) (x, y))
    (hD : ∀ᵐ ω ∂P, ∀ (f : C(X, ℝ)) (x y : X),
      D (add (h ω) f) (x, y) =
        (D (h ω)).weightedDistOn (fun z => Real.exp (ξ * f z)) univ (x, y))
    (hE : ∀ᵐ ω ∂P, ∀ (f : C(X, ℝ)) (x y : X),
      E (add (h ω) f) (x, y) =
        (E (h ω)).weightedDistOn (fun z => Real.exp (ξ * f z)) univ (x, y)) :
    ∀ᵐ ω ∂P, ∀ (f : C(X, ℝ)) (x y : X),
      E (add (h ω) f) (x, y) = ENNReal.ofReal c * D (add (h ω) f) (x, y) := by
  filter_upwards [hbase, hD, hE] with ω hb hd he
  intro f x y
  rw [he f x y, hd f x y]
  exact scalar_identity_weighted (D (h ω)) (E (h ω)) hc hb _ univ x y

end PositiveQMetric

#print axioms PositiveQMetric.scalar_identity_of_matching_bounds
#print axioms PositiveQMetric.scalar_identity_weighted
#print axioms PositiveQMetric.scalar_identity_under_simultaneous_weyl
