import SmallParameterAllDim.Conformal.Improve
import SmallParameterAllDim.Conformal.Main
import SmallParameterAllDim.G.Assembly.Lower

/-!
# Discharge batch 2: the conformal identity (1.3) of G in every dimension (orchestrator, 12-12)

C14 (`Mob.mobCovLE_holds_of_three`, `Conformal/Improve.lean`: the one-sided comparison, [C] Prop 4.6) and C15
(`Mob.mobCov_holds`, `Conformal/Main.lean`: the reversal of the website note's §5) give the conformal identity for every
`d ≥ 3`, i.e. PG-A5's named hypothesis `G.Assembly.MobCovHighStmt`. C14's conclusion `MobCovLE` and C15's hypothesis
`MobCovOneSided` have the same body (definitional unfolding). With `Mob.mobCov_all` (d = 2 via `mobCovRd_two`), the identity
holds for every `d ≥ 2`.
-/

namespace SmallParameterAllDim.Discharge

open HigherDimLQGMetric

/-- **The conformal identity (1.3) for every `d ≥ 3`** — PG-A5's named hypothesis, discharged. -/
theorem mobCovHigh_holds : G.Assembly.MobCovHighStmt :=
  fun _d hd _ξ hξ _D hD => Mob.mobCov_holds hd hξ.1 hξ.2 hD (Mob.mobCovLE_holds_of_three hd hξ.1 hξ.2 hD)

/-- **The conformal identity (1.3) for every `d ≥ 2`**, every subcritical `ξ` and every strong assignment. -/
theorem mobCovRd_holds {d : ℕ} (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    Mob.MobCovRd d ξ (distExp d ξ) D :=
  Mob.mobCov_all hd hξ.1 hξ.2 hD (fun h3 => Mob.mobCovLE_holds_of_three h3 hξ.1 hξ.2 hD)

end SmallParameterAllDim.Discharge
