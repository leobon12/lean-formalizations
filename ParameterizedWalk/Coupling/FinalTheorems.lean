import ParameterizedWalk.Coupling.MainTheorems
import ParameterizedWalk.Coupling.BallCorollaries
import ParameterizedWalk.Coupling.ReferenceProof
import ParameterizedWalk.Joint.Prop62

/-!
# Paper Theorems 1.8, 1.9, 1.10, from the named inputs

Blueprint W4, Theorem 7.D, with Theorem 7.1 proved. The hypotheses are:

* `Prop62Input`: Paper Prop 6.2, (6.1) and (6.2′) (PW-WP8B);
* `Lemma222Input`: Paper Lemma 2.22, which is proved: `lemma222Input` in `ReferenceProof.lean`, from PW-WP3C.

`Prop62Input` follows from PW-WP8B's `prop62Input_of_inputs` (`Joint/Prop62.lean`) and the two inputs `LInftyInput`, `BallExitInputs`,
so the `…_of_sixInputs` forms at the end take only those two.

Blueprint (C4), (C5) (Paper Cors 9.12, 9.13) are proved in `BallCorollaries.lean`, from PW-WP6B. Everything else in the proofs is in `ParameterizedWalk/Coupling/`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ParameterizedWalk

/-- **Paper Theorem 7.1**, from Paper Prop 6.2. -/
theorem theorem71_of_prop62 (h62 : Prop62Input) : Theorem71Statement :=
  theorem71_of_inputs h62 cor912Input cor913Input

/-- **Paper Theorem 1.8** (finite tilings), from the named inputs. -/
theorem walkConvergence_finiteTilings_of_inputs (h62 : Prop62Input) (h222 : Lemma222Input) : Theorem18Statement :=
  theorem18_of_inputs (theorem71_of_prop62 h62) h222

/-- **Paper Theorem 1.9** (infinite tilings, `μ = λ`), from the named inputs. -/
theorem walkConvergence_infiniteTilings_of_inputs (h62 : Prop62Input) (h222 : Lemma222Input) : Theorem19Statement :=
  theorem19_of_inputs (theorem71_of_prop62 h62) h222

/-- **Paper Theorem 1.10** (singular set not totally disconnected, `μ = λ`, shape condition), from the named inputs. -/
theorem walkCoupling_shapeCondition_of_inputs (h62 : Prop62Input) (h222 : Lemma222Input) : Theorem110Statement :=
  theorem110_of_inputs (theorem71_of_prop62 h62) h222

/-- **Paper Theorem 1.8**, from the two remaining inputs of §6 (`Lemma222Input` and Cor 9.12 are proved). -/
theorem walkConvergence_finiteTilings_of_sixInputs (hL : LInftyInput) (hFK : BallExitInputs) : Theorem18Statement :=
  walkConvergence_finiteTilings_of_inputs (prop62Input_of_inputs hL hFK cor912Input) lemma222Input

/-- **Paper Theorem 1.9**, from the two remaining inputs of §6. -/
theorem walkConvergence_infiniteTilings_of_sixInputs (hL : LInftyInput) (hFK : BallExitInputs) : Theorem19Statement :=
  walkConvergence_infiniteTilings_of_inputs (prop62Input_of_inputs hL hFK cor912Input) lemma222Input

/-- **Paper Theorem 1.10**, from the two remaining inputs of §6. -/
theorem walkCoupling_shapeCondition_of_sixInputs (hL : LInftyInput) (hFK : BallExitInputs) : Theorem110Statement :=
  walkCoupling_shapeCondition_of_inputs (prop62Input_of_inputs hL hFK cor912Input) lemma222Input

end ParameterizedWalk
