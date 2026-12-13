import CriticalCase.CD.Rooting.Shift
import CriticalCase.Chaos.RootingPlug
import HigherDimLQGMetric.Frozen.DistRd
import CriticalCase.CD.Assembly.Main

/-!
# The rooted field (PLAN-CD-ENDGAME (a)–(b))

Definitions only, verbatim from `planning/drafts/PLAN-CD-ENDGAME/Probe.lean` (l. 189–201): the rooted metric is `D` applied
to the rooted *distribution* `h̄ + ψ_ζ` (no rooted cut-off limit, so no completion premise is needed for the identification).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω]

/-- The shift path of the rooting at `x`: `ζ_s = γ_c s + X_s − H_s(x)` (`X` the inward path, `H` the band field). -/
def rootPath (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) (s : ℝ) : ℝ :=
  Real.sqrt (2 * d) * s + q.2 s.toNNReal - ConformalDimension.Chaos.bandField P W s x q.1

/-- The field rooted at `x`: `h̄ + ψ_ζ`, `ψ_ζ = rootFieldDens x ζ` (RDEF), `ζ = rootPath`. -/
def rootedField (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) : DistRd d :=
  ConformalDimension.Chaos.hbar P W q.1 +
    GMCTilings.distOfFun (CriticalCase.CD.Rooting.rootFieldDens x (rootPath P W x q))

/-- The band field rooted at `x` (the rooted side of `CriticalCase.Chaos.lintegral_rooting_crit`). -/
def rootedBand (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) : ℝ × Rd d → ℝ :=
  fun p => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x (CriticalCase.Chaos.bandPathFun P W q.1)
    (fun u => q.2 u.toNNReal) p.1 p.2

end CriticalCase.CD.Rooting
