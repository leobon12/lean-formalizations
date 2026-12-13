import CriticalCase.Chaos.Grid
import CriticalCase.Chaos.BarrierPlug

/-!
# CH-GRID, unconditional

The CH-GRID results of `CriticalCase/Chaos/Grid.lean` (P-CD-CH-GRID) with BAR's landed headline `prob_barrier_compl_le`
(PLUG-2) supplied. The white-noise space ranges over `Ω : Type`, the universe of BAR's uniform-constant statement and of
both frozen anchors (ruling CR17).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- CH-GRID headline: almost surely, on every compact set, the deficit `γt − X_t` eventually exceeds `a₀ log t` for every
`a₀ < 1/(2γ)` (replaces the Ding–Roy–Zeitouni maximum bound, CD (6.3)). -/
theorem ae_eventually_deficit_ge [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ a₀ : ℝ, a₀ < 1 / (2 * γ) →
      ∀ᶠ t in atTop, ∀ x ∈ K, a₀ * Real.log t ≤ γ * t - ConformalDimension.Chaos.bandField P W t x ω :=
  ae_eventually_deficit_ge_of prob_barrier_compl_le hW hγ hγd

/-- CH-GRID second deliverable: the barrier event is open in the compact set. -/
theorem ae_barrier_open [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ a : ℝ, ω ∈ MinkowskiContent.Chaos.barrier P W γ a K →
      ∃ ε > 0, ω ∈ MinkowskiContent.Chaos.barrier P W γ a (Metric.cthickening ε K) :=
  ae_barrier_open_of prob_barrier_compl_le hW hγ hγd

/-- Node `cd.lem.6.1#grid-barrier`: almost surely, eventually at every point of the scale-`n` grid,
`V_n(z) ≥ a₀ log n` and `|H_n(z)| ≤ M n`, for every `M` with `M² > 2d`. -/
theorem grid_barrier [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a₀ : ℝ} (ha₀ : a₀ < 1 / (2 * γ)) {M : ℝ} (hM0 : 0 ≤ M) (hM : 2 * d < M ^ 2) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ ConformalDimension.Chaos.gridN d R n,
      a₀ * Real.log n ≤ γ * n - ConformalDimension.Chaos.bandField P W n z ω ∧
        |ConformalDimension.Chaos.bandField P W n z ω| ≤ M * n :=
  grid_barrier_of prob_barrier_compl_le hW hγ hγd ha₀ hM0 hM hR

end CriticalCase.Chaos
