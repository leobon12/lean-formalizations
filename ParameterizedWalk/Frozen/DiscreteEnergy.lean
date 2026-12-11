import ParameterizedWalk.Frozen.CellsMeeting
import ParameterizedWalk.Frozen.TouchingEdge
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `discreteEnergy`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.21): PDF p. 6, txt l. 310; blueprint W1 (1.21), Lemma 1.5.A.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The energy of (1.21): `∑_{e ∈ \overline{E[U]}} a(e) ∇u(e)² + ∑_{v ∈ V[U]} μ(P_v) u(v)²`, in `ℝ≥0∞`
(ordered pairs count each edge twice, hence the factor `1/2`). -/
noncomputable def discreteEnergy {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) (μ : Measure (Euc d))
    (u : T.V → ℝ) : ℝ≥0∞ :=
  (∑' p : T.V × T.V, Set.indicator {p | touchingEdge T (cellsMeeting T U) p.1 p.2}
      (fun p => ENNReal.ofReal (T.conductanceReal p.1 p.2 * (u p.2 - u p.1) ^ 2)) p) / 2 +
    ∑' v, Set.indicator (cellsMeeting T U) (fun v => μ (T.cell v).carrier * ENNReal.ofReal (u v ^ 2)) v

end ParameterizedWalk
