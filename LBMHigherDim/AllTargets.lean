import LBMHigherDim.Audit.Statements
import LBMHigherDim.LBM.Final
import LBMHigherDim.Sphere.Holder
import LBMHigherDim.Sphere.TwoDim
import LBMHigherDim.Spectral.Estimates2.TheoremB
import LBMHigherDim.Spectral.Past.Main
import LBMHigherDim.Cone.TheoremC
import LBMHigherDim.Cone.TheoremD
import LBMHigherDim.ConeLBM.ConeClockFinal
import LBMHigherDim.ConeLBM.CovPalm.TheoremE
import LBMHigherDim.DMS.Lateral.TheoremF

/-!
# Every target of the formalization, proved

This module imports the final theorem of every target of blueprint L0 (rulings L45–L62). Each is proved with no input, and each has exactly
the type of its approved statement prototype in `LBMHigherDim/Prototype/` (checked where it is declared). A kernel replay of this module
re-checks all of them, with their whole import closure.

* LBM existence for every subcritical γ in every dimension d ≥ 2, targets (a1)–(a10) with the instances of (a3) and the canonical-space
  form of (a7): `LBMHigherDim.lbm_exists_all_subcritical_proved`, `LBMHigherDim.lbm_a1_proved` … `LBMHigherDim.lbm_a10_proved`
  (`LBM/Final.lean`).
* Theorem A (the spherical average process): `LBMHigherDim.theoremA'`; the two-dimensional law lemmas `lgfRadialLaw_two'`,
  `sphPath_law_two'`.
* Theorem B (the spectral dimension): `LBMHigherDim.theoremB_unconditional`, and its heat-kernel clause `LBMHigherDim.theoremB_kernel_all`.
* Theorems C and D (the α-quantum cone as a limit): `LBMHigherDim.theoremC'`, `LBMHigherDim.theoremD'`, and the existence of the cone
  `LBMHigherDim.exists_isAlphaQuantumCone_even'`.
* Proposition L6.8 (the LBM clock on the cone): `LBMHigherDim.coneClock_proved`.
* Theorem E (the LBM on the cone seen from a typical time): `LBMHigherDim.theoremE_proved`.
* Theorem LBM-F (the two-dimensional quantum cone of [DMS21] is the cone of Definition 2.11): `LBMHigherDim.theoremF'`.
-/
