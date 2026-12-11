import ParameterizedWalk.Frozen.SingularSet
import ParameterizedWalk.Frozen.CellsMeeting
import ParameterizedWalk.Frozen.ClosedCellsMeeting
import ParameterizedWalk.Frozen.BoundaryCellsMeeting
import ParameterizedWalk.Frozen.StarCell
import ParameterizedWalk.Frozen.StarRegion
import ParameterizedWalk.Frozen.TildeRegion
import ParameterizedWalk.Frozen.HatRegion
import ParameterizedWalk.Frozen.InnerEdge
import ParameterizedWalk.Frozen.TouchingEdge
import ParameterizedWalk.Frozen.ZeroPerimeterAtInfinity
import ParameterizedWalk.Frozen.CoversWithZeroPerimeter
import ParameterizedWalk.Frozen.GraphLocallyFinite
import ParameterizedWalk.Frozen.ToConductanceGraph
import ParameterizedWalk.Frozen.CellMass
import ParameterizedWalk.Frozen.ParamRate
import ParameterizedWalk.Frozen.MeshTendsToZero
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.IsStartSelection

/-!
# Thin module: `Prototype/Tiling`

The declarations of this former prototype (PW-ARCH) are now frozen anchors, one per file in
`ParameterizedWalk/Frozen/`, under the same names (packet PW-S0). This module only re-exports them, together with
the prototype modules it used to import, so that imports of it keep compiling. New code should import the
anchors directly.
-/
