import SmallParameterAllDim.G.Path.Lemma81
import SmallParameterAllDim.G.Path.Tightness
import SmallParameterAllDim.Discharge.Batch4
import SmallParameterAllDim.R2.Routing.Lead1
import SmallParameterAllDim.F.Spatial.FirstOrderSup
import SmallParameterAllDim.F.SegPairing.SupMoment
import SmallParameterAllDim.F.Param.Increment
import SmallParameterAllDim.F.Param.Prop61
import SmallParameterAllDim.F.Spatial.Exponent
import SmallParameterAllDim.F.Assembly.Thm11AS
import SmallParameterAllDim.F.Assembly.Thm12AS
import SmallParameterAllDim.F.Assembly.Cor82AS

/-!
# Discharge batch 5: the last inputs — G's Lemma 8.1 and F's planar leads (orchestrator, 12-12)

G2-P8b proved G Lemma 8.1 (`G.lemma81_threePoint_of`, from Prop 7.2 and Lemma 7.4, both discharged in batch 4); G2-P8e's
bridge `G.lemma81Stmt_of_threePoint` turns it into the form `G.path_tightness_of` consumes. LEAD-EF proved `LeadsInput 2`
(`R2.Routing.exists_leads_two`, ruling D35). With PF-510, PF-SUPM and PF-INC this discharges every hypothesis of F's three
almost-sure assemblies.
-/

namespace SmallParameterAllDim.Discharge

open SmallParameterAllDim.G

/-- **G Lemma 8.1** in G2-P8e's form, every `d ≥ 2`. -/
theorem lemma81_all : ∀ d : ℕ, 2 ≤ d → G.Lemma81Stmt d :=
  fun d hd => G.lemma81Stmt_of_threePoint (by omega) (G.lemma81_threePoint_of hd (prop72_all d hd) (lemma74_all d hd))

/-- **F's planar leads input** (`LeadsInput 2`). -/
theorem leads_two : SmallParameterAllDim.R2.Gen.LeadsInput 2 := SmallParameterAllDim.R2.Routing.exists_leads_two

/-- PF-510's first-order bound in PF-INC's form, every `d ≥ 2`. -/
theorem firstOrder_all : ∀ d : ℕ, 2 ≤ d → SmallParameterAllDim.F.FirstOrderSupLpInput d :=
  fun _ hd => SmallParameterAllDim.F.firstOrder_sup_Lp hd

/-- PF-SUPM's pair-sup moments, every `d ≥ 2`. -/
theorem pairSup_all : ∀ d : ℕ, 2 ≤ d → SmallParameterAllDim.F.PairSupMomentsInput d :=
  fun d hd => SmallParameterAllDim.F.pairSup_moment d hd

/-- PF-INC's increment bound, every `d ≥ 2`. -/
theorem rhoInc_all : ∀ d : ℕ, 2 ≤ d → SmallParameterAllDim.F.RhoIncrementSupLpStmt d :=
  fun d hd => SmallParameterAllDim.F.rho_increment_sup_Lp hd (firstOrder_all d hd) (pairSup_all d hd)

end SmallParameterAllDim.Discharge
