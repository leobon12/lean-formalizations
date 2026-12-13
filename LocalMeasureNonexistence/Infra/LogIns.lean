import LocalMeasureNonexistence.Infra.Affine

/-!
# DIST (second file): dilation of the logarithmic insertion (packet P-LM-DIST, ruling LM10)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (`.txt` l. 315, the exact identity (13)
`Φ(e^{-1}x) + Q log e^{-1} = Φ_T(x)`, whose deterministic part is `log(1/|rx|) = log(1/|x|) − log r`).
Off-frontier infrastructure (no graph node; plan `planning/PACKETS-LM.md` §5.3).

`affineComp_logIns` is the probe headline as repaired by ruling LM10 (hypothesis `hd : 2 ≤ d` added; the unrepaired
statement is false for `d = 0`, see `planning/drafts/P-LM-DIST/Scratch.lean`). It is the `d ≥ 1` theorem
`LocalMeasureNonexistence.Infra.affineComp_logIns_of_one_le` of the landed `Infra/Affine.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Infra

variable {d : ℕ}

/-- DIST (B0.5; LM l. 315, (13)): dilation of the logarithmic insertion, `log(1/|rx|) = log(1/|x|) − log r`
(ruling LM10). -/
theorem affineComp_logIns (hd : 2 ≤ d) (Q : ℝ) {r : ℝ} (hr : 0 < r) :
    affineComp r 0 (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))) =
      addConst (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))) (-(Q * Real.log r)) := by
  exact affineComp_logIns_of_one_le (by omega) Q hr

end LocalMeasureNonexistence.Infra
