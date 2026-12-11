import GMCTilings.Cone.Discharged
import GMCTilings.Field.RadialLaw
import LBMHigherDim.Field.SphPath
import LBMHigherDim.Cone.TheoremC
import LBMHigherDim.Cone.TheoremD
import Mathlib.Util.AssertNoSorry

/-! The results of the odd-dimensional manuscript that have Lean proofs (see the guide). Every `#print axioms` report
must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/

assert_no_sorry GMCTilings.map_twoSidedWienerLaw_maPath
#print axioms GMCTilings.map_twoSidedWienerLaw_maPath
assert_no_sorry LBMHigherDim.map_sphPath
#print axioms LBMHigherDim.map_sphPath
assert_no_sorry LBMHigherDim.isFirstPassageLimit_coneRadialLaw
#print axioms LBMHigherDim.isFirstPassageLimit_coneRadialLaw
assert_no_sorry GMCTilings.Cone.exists_isAlphaQuantumCone_final
#print axioms GMCTilings.Cone.exists_isAlphaQuantumCone_final
assert_no_sorry LBMHigherDim.tendsto_tvDist_zoom
#print axioms LBMHigherDim.tendsto_tvDist_zoom
