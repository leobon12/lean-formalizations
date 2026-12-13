import CriticalCase.Chaos.Killed
import CriticalCase.Chaos.Martingale

/-!
# CH-NU unconditional headline (orchestration step PLUG-1)

Plugs the landed predecessors into the conditional headline `exists_barrierLimit_of` (`CriticalCase/Chaos/Killed.lean`):
* `hDEF := exp_mul_stepVar_eq_barDens` (CH-DEF, `CriticalCase/Chaos/Defs.lean`);
* `hL101 := exists_isHarmLimCrit` (CH-L101, `CriticalCase/Chaos/Martingale.lean`);
* `hMean := forall_integral_isHarmLimCrit_eq` (CH-L101's unconditional mean identity, same file).

The statement of `exists_barrierLimit` is the CH-NU block of `planning/PACKETS-MK.md` verbatim.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ}

/-- **CH-NU headline** (Lemma 10.1 limit measures, (10.3), (10.6) with `b_γ = 1`). -/
theorem exists_barrierLimit [NeZero d] (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a) :
    ∃ ν : Ω → Measure (Rd d), (∀ B : Set (Rd d), MeasurableSet B → Measurable fun ω => ν ω B) ∧
      (∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) ∧
      ∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, ν ω B ∂P = ENNReal.ofReal a * volume B :=
  exists_barrierLimit_of
    (fun P W _ hβ' a _ ht x ω => exp_mul_stepVar_eq_barDens P W hβ' a ht x ω)
    (fun hd' _ hβ' hβd' _ _ _ _ hW' _ ha' => exists_isHarmLimCrit hd' hβ' hβd' hW' ha')
    hd hβ hβd hW ha (forall_integral_isHarmLimCrit_eq hβ hβd hW ha)

end CriticalCase.Chaos
