import ParameterizedWalk.Coupling.BallCorollaries
import ParameterizedWalk.Coupling.ExitFunctionalBridge
import ParameterizedWalk.Coupling.LInftyBridge
import ParameterizedWalk.Joint.Prop62

/-!
# The named inputs of the assembly of Paper Theorems 1.8–1.10, from committed results

* `cor912Input_holds`, `cor913Input_holds`: blueprint (C4), (C5), Paper Cors 9.12, 9.13 (PW-WP9B's `cor912Input`, `cor913Input`, from PW-WP6B);
* `ballExitInputs_holds`: blueprint (C1)–(C3), Paper Lemma 9.10 on balls, Lemma 9.14, Lemmas 9.3, 9.9 (`Coupling/ExitFunctionalBridge.lean`, from PW-WP6B).

* `prop62Input_holds`: **Paper Prop 6.2**, with no remaining hypothesis, with PW-BRIDGE1's `lInftyInput_holds` (`Coupling/LInftyBridge.lean`).

`lemma222Input_holds` is in `Coupling/ReferenceBridge.lean`, which cannot be imported next to `Joint/` (name clashes).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalk

/-- **Blueprint (C4), Paper Cor 9.12**: the law of `(B_{T_B}, A_{T_B})` is weakly continuous on the closed ball. -/
theorem cor912Input_holds : Cor912Input := cor912Input

/-- **Blueprint (C5), Paper Cor 9.13**: for compact `K` in the ball, `lim_{r → 0} sup_{z ∈ K} P_z[A_{T_B} ≤ r] = 0`. -/
theorem cor913Input_holds : Cor913Input := cor913Input

/-- **Blueprint (C1)–(C3), global form** (Paper Lemma 9.10 on balls, Lemma 9.14, Lemmas 9.3, 9.9), from PW-WP6B. Full support of `A` is not used. -/
theorem ballExitInputs_holds : BallExitInputs := by
  intro d D μ A hd hD hDb hadm hA _ δd Cd hδd hdec
  have hμ : μ Dᶜ = 0 := hadm.1
  have hδ1 : δd < 1 := hdec.2.1
  have hcoe : (((1 - δd).toNNReal : ℝ≥0) : ℝ) = 1 - δd := Real.coe_toNNReal _ (by linarith)
  refine ⟨feynmanKacOnBalls_of_isRevuzPCAF hd hD hDb hμ hdec hA (Real.toNNReal_pos.2 (by linarith)) ?_ hcoe.le,
    exitLaplaceStability_of_isRevuzPCAF hd hD hDb hμ hdec hA, exitClockBounded_of_isRevuzPCAF hd hDb hdec hA⟩
  rw [← NNReal.coe_lt_coe, hcoe, NNReal.coe_one]
  linarith

/-- **Paper Prop 6.2** ((6.1) and (6.2′)), with no remaining hypothesis. -/
theorem prop62Input_holds : Prop62Input :=
  prop62Input_of_inputs lInftyInput_holds ballExitInputs_holds cor912Input_holds

end ParameterizedWalk
