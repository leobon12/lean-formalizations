import ParameterizedWalk.Frozen.IsC1HolderOn
import ParameterizedWalk.Frozen.IsWeakSolution
import ParameterizedWalk.Frozen.HasBoundedDensity
import ParameterizedWalk.Frozen.HasBoundedSignedDensity
import ParameterizedWalk.Frozen.DiscreteLaplacian
import ParameterizedWalk.Frozen.SolvesDiscretePDE
import ParameterizedWalk.Frozen.DiscreteEnergy
import ParameterizedWalk.Frozen.IsDiscreteEnergyMinimizer
import ParameterizedWalk.Prototype.Tiling

/-!
# Thin module: `Prototype/PDE`

The declarations of this former prototype (PW-ARCH) are now frozen anchors, one per file in
`ParameterizedWalk/Frozen/`, under the same names (packet PW-S0). This module only re-exports them, together with
the prototype modules it used to import, so that imports of it keep compiling. New code should import the
anchors directly.
-/
