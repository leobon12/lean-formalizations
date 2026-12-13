import CriticalCase.Chaos.Barrier
import CriticalCase.MK.Crit.GreenPlug

/-!
# BAR unconditional headline (orchestration step PLUG-2)

Plugs GS's unconditional headline `CriticalCase.MK.Crit.tsum_lintegral_killed_le` (`CriticalCase/MK/Crit/GreenPlug.lean`)
into BAR's conditional theorems (`CriticalCase/Chaos/Barrier.lean`):
* `prob_barrier_compl_le` from `prob_barrier_compl_le_of` — the BAR block of `planning/PACKETS-MK.md` verbatim;
* the corollaries `ae_iUnion_barrier` ((10.4), SigsA statement) from `ae_iUnion_barrier_of`, and CHAOS's
  `ae_forall_compact_barrier` (for CD) from `ae_forall_compact_barrier_of`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ}

/-- **BAR headline** (sharp (6.4), Y-units, strict barrier, constants before the space; = CHAOS CH-BAR). -/
theorem prob_barrier_compl_le {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))) :=
  prob_barrier_compl_le_of CriticalCase.MK.Crit.tsum_lintegral_killed_le hγ hγd hK

/-- BAR corollary (10.4) (MK-A `CubeChaosFacts.barrier_ae`). -/
theorem ae_iUnion_barrier {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K) :
    P (⋃ a : ℕ, MinkowskiContent.Chaos.barrier P W γ a K)ᶜ = 0 :=
  ae_iUnion_barrier_of CriticalCase.MK.Crit.tsum_lintegral_killed_le hγ hγd hW hK

/-- **All compacts at once** (CHAOS's `ae_forall_compact_barrier`, for CD): a.s., every compact `K` lies under some
integer barrier. -/
theorem ae_forall_compact_barrier {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∃ a : ℕ, ω ∈ MinkowskiContent.Chaos.barrier P W γ a K :=
  ae_forall_compact_barrier_of CriticalCase.MK.Crit.tsum_lintegral_killed_le hγ hγd hW

end CriticalCase.Chaos
