import LBMHigherDim.Prototype.Params
import LBMHigherDim.Prototype.Defs
import LBMHigherDim.Prototype.GMC
import LBMHigherDim.Prototype.Brownian
import LBMHigherDim.Prototype.PCAF
import LBMHigherDim.Prototype.LBM
import LBMHigherDim.Prototype.Spectral
import LBMHigherDim.Prototype.Sphere
import LBMHigherDim.Prototype.Cone
import LBMHigherDim.Prototype.ConeLBM
import LBMHigherDim.Prototype.TierA
import LBMHigherDim.Prototype.TierB
import LBMHigherDim.Prototype.TierC
import LBMHigherDim.Prototype.DMS
import Mathlib

/-!
# Pending prototype lemmas (quarantined) — none left

The `sorry` lemmas of the approved prototypes that are NOT frozen anchors (ruling L29) were quarantined here, verbatim, by
`planning/tools/gen_frozen.py` at the switch (ruling L64). Only the root imports this module and no project file may name a
lemma that is still pending (`check_frozen_anchors.py`, manifest field `pending`); a pending lemma is deleted here (manifest
regenerated) once it is proved.

All 15 are proved (packet LBM-TIDY), with their approved statements verbatim and their full names, in
`LBMHigherDim/Tidy/Bridges.lean`: `Subcritical.sqrt_lt_coupling`, `Subcritical.alpha_mem`, `Subcritical.alpha_mul_coupling`,
`Subcritical.alpha_eq_of_two`, `alpha_surj`, `canonGMC_addConst`, `isGaussMartApprox_gs`, `bm_eq_map_pathFrom`,
`bridge_eq_withDensity`, `clock_eq_pcafClock`, `isStrictPCAF_pcafClock`, `hasStrongMarkovTC_of_integrated`,
`isStrongMarkovFamily_of_tc`, `measurable_xiFlat`, `sphereAvg_zoomField` (all in namespace `LBMHigherDim`). This module now
declares nothing; it is kept so that the manifest's `pending` section stays well defined (empty).
-/
