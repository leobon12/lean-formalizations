import ParameterizedWalk.Frozen.StandingDomains
import ParameterizedWalk.Frozen.StopTime
import ParameterizedWalk.Frozen.UniformWalkConvergence
import ParameterizedWalk.Frozen.Theorem18Statement
import ParameterizedWalk.Frozen.Theorem19Statement
import ParameterizedWalk.Frozen.Theorem110Statement
import ParameterizedWalk.Frozen.Theorem113Statement
import ParameterizedWalk.Frozen.Theorem114Statement
import ParameterizedWalk.Prototype.Walk
import ParameterizedWalk.Prototype.Revuz
import ParameterizedWalk.Prototype.PDE

/-!
# Thin module: `Prototype/Statements`

The declarations of this former prototype (PW-ARCH) are now frozen anchors, one per file in
`ParameterizedWalk/Frozen/`, under the same names (packet PW-S0). This module only re-exports them, together with
the prototype modules it used to import, so that imports of it keep compiling. New code should import the
anchors directly.
-/
