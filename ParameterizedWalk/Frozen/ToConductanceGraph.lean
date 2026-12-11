import ParameterizedWalk.Frozen.GraphLocallyFinite
import ReflectedWalk.Basic

/-!
# Frozen definition: `toConductanceGraph`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.11): PDF p. 3, txt l. 142; blueprint W1 (1.11). Not used by the statements (the frozen walk uses
`refGraph`; this is for the optional `G_n` corollary, ruling W15).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.11) The weighted graph of the tiling, as a Gwynne–Sung conductance graph. -/
noncomputable def toConductanceGraph {d : ℕ} (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) :
    ReflectedWalk.ConductanceGraph T.V where
  c := T.conductanceReal
  c_symm := T.conductanceReal_symm
  c_nonneg := T.conductanceReal_nonneg
  c_self := T.conductanceReal_self
  summable_c v := by
    refine summable_of_hasFiniteSupport ((hfin v).subset fun w hw => ?_)
    by_contra hvw
    exact hw (by simp [OrthogonalTiling.conductanceReal, show ¬ T.adj v w from hvw])

end ParameterizedWalk
