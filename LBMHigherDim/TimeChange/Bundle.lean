import LBMHigherDim.TimeChange.Resolvent

/-!
# Block TC (part a), assembled (ARCHITECTURE §4, `TimeChangeInput d` without Proposition 2.5)

For every `ν` satisfying Hypothesis L2A.1 (`IsTCMeasure ν`), `d ≥ 2`, from the three named inputs of `Inputs.lean`
(weak continuity in the start, symmetry, strong Feller): the a.e.-measurability of the LBM path (SV#01), target (a7)(i)
with `X_0 = x`, the conditional strong Markov property (a7)(ii), the canonical strong Markov family (a7)(ii′), the Feller
property (a7)(iii), symmetry (a7)(iv) and the strong Feller resolvent (a7)(v). Only the last three use named inputs; the
first four are proved here (`Law.lean`, `Conditional.lean`, `Canonical.lean`, `Semigroup.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- Target (a7)(i) with the start: `P_x`-a.s., `X_0 = x`, `C_t < ∞` and `X_t = B_{C_t}` for all `t`. -/
theorem ae_lbmPath_start_and_invClock (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) (x : Euc d) :
    ∀ᵐ b ∂(bm x), (GMCTilings.lbmPath ν b).path 0 = x ∧ ∀ t, invClock (pcafClock ν) b t ≠ ⊤ ∧
      (GMCTilings.lbmPath ν b).path t = b (invClock (pcafClock ν) b t).toNNReal := by
  have := hν.1.1
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x, ae_bm_eval_zero x] with b hb h0
  refine ⟨?_, fun t => ⟨invClock_ne_top_of_mem hb t, lbmPath_path_eq_of_mem hb t⟩⟩
  rw [lbmPath_eq_tcPath_of_mem hb, tcPath_path_zero, h0]

/-- **Block TC (part a), assembled.** -/
theorem timeChange_partA (hd : 2 ≤ d) (hcont : LBMStartContinuityInput d) (hsym : LBMSymmetryInput d)
    (hsf : LBMStrongFellerInput d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) :
    (∀ x, AEMeasurable (GMCTilings.lbmPath ν) (bm x)) ∧
    (∀ x, ∀ᵐ b ∂(bm x), (GMCTilings.lbmPath ν b).path 0 = x ∧ ∀ t, invClock (pcafClock ν) b t ≠ ⊤ ∧
      (GMCTilings.lbmPath ν b).path t = b (invClock (pcafClock ν) b t).toNNReal) ∧
    HasStrongMarkovTC ν ∧ IsStrongMarkovFamily (lbmLawFrom ν) ∧ IsFellerFamily (lbmLawFrom ν) ∧
    IsSymmetricFamily (lbmLawFrom ν) ν ∧ HasStrongFellerResolvent (lbmLawFrom ν) := by
  have := hν.1.1
  have hSM := hasStrongMarkovTC' hd hν.1 hν.2
  exact ⟨aemeasurable_lbmPath hd hν.1 hν.2, ae_lbmPath_start_and_invClock hd hν, hSM,
    isStrongMarkovFamily_of_tc' hd hν.1 hν.2 hSM, isFellerFamily_lbmLawFrom hd hcont hν, hsym ν hν, hsf ν hν⟩

end LBMHigherDim
