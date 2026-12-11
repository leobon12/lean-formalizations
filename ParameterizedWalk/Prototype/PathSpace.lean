import ParameterizedWalk.Frozen.PathSpace
import ParameterizedWalk.Frozen.PathSpaceWindowDist
import ParameterizedWalk.Frozen.PathSpaceInstPseudoEMetricSpace
import ParameterizedWalk.Frozen.PathSpaceInstMeasurableSpace
import ParameterizedWalk.Frozen.PathSpaceInstBorelSpace
import ParameterizedWalk.Frozen.PathSpaceProkhorovDist
import ParameterizedWalk.Frozen.StopAt
import ParameterizedWalk.Frozen.PathExitTime
import ParameterizedWalk.Frozen.StoppedPath
import ParameterizedWalk.Prototype.PathSpaceLemmas

/-!
# Thin module: `Prototype/PathSpace`

The declarations of this former prototype (PW-ARCH) are now frozen anchors, one per file in
`ParameterizedWalk/Frozen/`, under the same names (packet PW-S0). This module only re-exports them, together with
the prototype modules it used to import, so that imports of it keep compiling. New code should import the
anchors directly.
-/
