/- Paper p.3, lines 118–136, and p.4, lines 141–142, Definition 1.1,
displays (1.3)–(1.5): the five strong-assignment axioms. -/
import PositiveQMetric.Assembly.Vocab

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology

namespace PositiveQMetric.STMTREC

/-- Definition 1.1 at arbitrary positive real parameters ξ and q.
`PreStrong` is the literal Borel, length, locality, Weyl and set-infimum
clauses; the second conjunct is exactly the remaining covariance axiom.
Random continuous perturbations may depend on the base field. -/
def IsStrongAssignment (p : Assembly.Parameters) (q : Scale) (D : Assembly.Rule p) : Prop :=
  Assembly.PreStrong p D ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ (r : Scale) (z : Space p.d), ∀ᵐ ω ∂P, ∀ x y,
        D (g ω) (r.1 • x + z, r.1 • y + z) =
          D (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z (g ω))
            (q.1 * Real.log r.1)) (x, y)

end PositiveQMetric.STMTREC
