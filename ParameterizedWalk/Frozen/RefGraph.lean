import ParameterizedWalk.Frozen.ClosedCellsMeeting
import ParameterizedWalk.Frozen.GraphLocallyFinite
import ReflectedWalk.Basic

/-!
# Frozen definition: `refGraph`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.11) on the graph `(V̄_n[U], Ē_n[U])`: blueprint W1 Setup 1.4(b), minimal choice (W1#02); rulings W10, W15.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- The minimal reference graph `H = (\overline{V[U]}, \overline{E[U]})` (blueprint Setup 1.4(b)): vertices
`\overline{V[U]}`, and the conductance `a(v,w)` on the edges with an endpoint in `V[U]` (edges between two
vertices of `∂V[U]` are absent). -/
noncomputable def refGraph {d : ℕ} (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    (U : Set (Euc d)) : ConductanceGraph (closedCellsMeeting T U) where
  c v w := by
    classical
    exact if (v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U then T.conductanceReal v w else 0
  c_symm v w := by
    classical
    simp only [T.conductanceReal_symm (v : T.V) w, or_comm]
  c_nonneg v w := by
    classical
    split_ifs
    · exact T.conductanceReal_nonneg _ _
    · exact le_rfl
  c_self v := by simp
  summable_c v := by
    classical
    refine summable_of_hasFiniteSupport
      (((hfin v).preimage Subtype.val_injective.injOn).subset fun w hw => ?_)
    by_contra hvw
    apply hw
    have hnot : ¬ T.adj (v : T.V) w := hvw
    simp [OrthogonalTiling.conductanceReal, hnot]

end ParameterizedWalk
