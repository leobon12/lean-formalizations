import ParameterizedWalk.Frozen.RefGraph
import ParameterizedWalk.Frozen.RefRate
import ParameterizedWalk.Frozen.IsParamWalk
import ParameterizedWalk.Frozen.IsHoldingInterval
import ParameterizedWalk.Frozen.AffinePiece
import ParameterizedWalk.Frozen.InterpolatesOn
import ParameterizedWalk.Frozen.InterpolatedPosition
import ParameterizedWalk.Frozen.InterpolatedExitTime
import ParameterizedWalk.Frozen.IsInterpolatedWalkVersion
import ParameterizedWalk.Frozen.WalkPath
import ParameterizedWalk.Frozen.WalkLaw
import ParameterizedWalk.Prototype.Tiling
import ParameterizedWalk.Prototype.PathSpace

/-!
# Thin module: `Prototype/Walk`

The declarations of this former prototype (PW-ARCH) are now frozen anchors, one per file in
`ParameterizedWalk/Frozen/`, under the same names (packet PW-S0). This module only re-exports them, together with
the prototype modules it used to import, so that imports of it keep compiling. New code should import the
anchors directly.
-/
