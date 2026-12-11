import LBMHigherDim.Frozen.PsiKernel
import LBMHigherDim.Frozen.PsiChi
import LBMHigherDim.Frozen.SpecMoment
import LBMHigherDim.Frozen.HasSpecDim
import LBMHigherDim.Prototype.LBM
import Mathlib

/-!
# Thin module: `Prototype/Spectral`

The statement-level declarations of this former prototype (LBM-ARCH; approved by rulings L28, L29) are now frozen anchors,
one per file in `LBMHigherDim/Frozen/`, under the same names (packet LBM-FROZEN; manifest `LBMHigherDim/Frozen/frozen-anchors.json`).
This module re-exports the frozen definitions and support lemmas, with the prototype modules and upstream modules it used
to import, so that imports of it keep compiling, and keeps the prototype's proved non-anchor declarations verbatim below.

Frozen definitions and support lemmas re-exported here: `psiKernel`, `psiChi`, `specMoment`, `HasSpecDim`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `LBMHigherDim.lean` imports them): `HasSpecDim.unique`.
Its `sorry` lemmas (proof-phase lemmas, bridges moved out of `Frozen/` by L29) are in the quarantined `LBMHigherDim.Prototype.Pending`.
Use the library proofs or the providers (`Implementation/`, `…_impl`) instead.
-/

