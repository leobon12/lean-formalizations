import SmallParameterAllDim.G.Height.Lemma74
import SmallParameterAllDim.Discharge.Batch3
import SmallParameterAllDim.G.Assembly.TheoremB
import SmallParameterAllDim.G.Assembly.UpperTail
import SmallParameterAllDim.G.Assembly.TheoremC

/-!
# Discharge batch 4: Lemma 7.4 → Theorem B, Proposition 7.5 and the upper tail of G (orchestrator, 12-12)

G2-P7e proved G Lemma 7.4 unconditionally (`G.Midpoint.lemma74_midpoint`, statement = TheoremB's `Lemma74Stmt`). With batch 3
(Proposition 7.2 from Lemma 6.1; Proposition 7.5 from Theorem B and the corrected tracked Lemma 6.1) this discharges the
hypotheses of PG-A1's Theorem-B assemblies (`h72`, `h74`), of PG-A3's upper-tail assemblies (`h75`) and of PG-A4's
`path_limit_laws_upper` (`hUT`, the body of the frozen `upper_tail_limsup`).
-/

namespace SmallParameterAllDim.Discharge

open SmallParameterAllDim.G

/-- **G Lemma 7.4**, every `d ≥ 2`. -/
theorem lemma74_all : ∀ d : ℕ, 2 ≤ d → G.Lemma74Stmt d := fun _ hd => G.Midpoint.lemma74_midpoint hd

/-- **G Proposition 7.2**, every `d ≥ 2`. -/
theorem prop72_all : ∀ d : ℕ, 2 ≤ d → G.Prop72Stmt d := fun _ hd => prop72_holds hd

/-- **G Proposition 7.5** (PG-A3's form), every `d ≥ 2`. -/
theorem prop75_all : ∀ d : ℕ, 2 ≤ d → G.Prop75Stmt d := fun d hd => prop75_of_lemma74 hd (lemma74_all d hd)

/-- **G's upper tail (1.8), limsup form** (PG-A4's `UpperTailStmt`), every `d ≥ 2`. -/
theorem upperTail_all : ∀ d : ℕ, 2 ≤ d → G.Assembly.UpperTailStmt d :=
  fun d hd => G.Assembly.upper_tail_limsup prop75_all d hd

end SmallParameterAllDim.Discharge
