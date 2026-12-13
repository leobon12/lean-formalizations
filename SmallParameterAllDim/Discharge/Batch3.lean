import SmallParameterAllDim.G.Chain.Lemma61
import SmallParameterAllDim.G.Height.Prop72
import SmallParameterAllDim.G.Height.Prop75
import SmallParameterAllDim.G.Height.TheoremB
import SmallParameterAllDim.G.Height.UpperTail

/-!
# Discharge batch 3: G's Lemma 6.1 → Proposition 7.2 → (with Lemma 7.4) Theorem B and Proposition 7.5 (orchestrator, 12-12)

G2-P6c proved Lemma 6.1 unconditionally (`G.lemma61_endpointChains`, plain form = G2-P7c's `Prop72.Lemma61Input`; and
`G.lemma61_endpointChains_tracked_corr`, the corrected tracked form = G2-P7g's `P75.Lemma61TrackedStmt`). So Proposition 7.2
(`G.Prop72Stmt`, the hypothesis of the Theorem-B assemblies) holds outright, and Proposition 7.5 (`G.Prop75Stmt`, the hypothesis
of PG-A3's assemblies) holds given Lemma 7.4 (`G.Lemma74Stmt`, G2-P7e).
-/

namespace SmallParameterAllDim.Discharge

open SmallParameterAllDim.G

/-- G2-P7c's input, discharged by G2-P6c's Lemma 6.1. -/
theorem lemma61Input_holds {d : ℕ} (hd : 2 ≤ d) : G.Prop72.Lemma61Input d :=
  G.lemma61_endpointChains hd

/-- **G Proposition 7.2** in the form the Theorem-B assemblies use (`G.Prop72Stmt`), unconditional. -/
theorem prop72_holds {d : ℕ} (hd : 2 ≤ d) : G.Prop72Stmt d := by
  intro p hp
  obtain ⟨ξ₃, C, hξ₃, -, H⟩ := G.prop72_firstHeightBound_mpNorm hd (lemma61Input_holds hd) p hp
  exact ⟨ξ₃, C, hξ₃, H⟩

/-- G2-P7g's corrected tracked Lemma 6.1, discharged by G2-P6c. -/
theorem lemma61Tracked_holds {d : ℕ} (hd : 2 ≤ d) : G.P75.Lemma61TrackedStmt d :=
  fun _ε hε _q₀ hq₀ hq₀d => G.lemma61_endpointChains_tracked_corr hd hε hq₀ hq₀d

/-- **G Proposition 7.5** in PG-A3's form (`G.Prop75Stmt`), given Lemma 7.4. -/
theorem prop75_of_lemma74 {d : ℕ} (hd : 2 ≤ d) (h74 : G.Lemma74Stmt d) : G.Prop75Stmt d := by
  obtain ⟨C, -, H⟩ :=
    G.prop75_momentGrowth hd (G.theoremB hd (prop72_holds hd) h74).1 (lemma61Tracked_holds hd)
  exact ⟨C, H⟩

end SmallParameterAllDim.Discharge
