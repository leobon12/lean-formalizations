import ThickPoints.PfMain
import ThickPoints.PaErrors
import ThickPoints.PbConcat
import ThickPoints.PbGlue
import ThickPoints.PeMain
import ThickPoints.PdCore

/-! # Step P5 (Proposition 7.2), from step P2a alone -/

set_option autoImplicit false
noncomputable section
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Pf
open ThickPoints.RT4

/-- P4b from P2a. -/
theorem P4b_of (h2a : StP2a) : StP4b := Pe.main_P4b_of Pa.main_P1 (Pd.main_P4a_of Pa.main_P1 h2a)

/-- **Step P5, Proposition 7.2**, from step P2a. -/
theorem main_P5_of_P2a (h2a : StP2a) : RT4.StP5 := main_P5_of Pa.main_P1 Pb.main_P2b Pb.main_P2c (P4b_of h2a)

end ThickPoints.Pf
