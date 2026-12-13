import CriticalCase.MK.Crit.Green
import CriticalCase.MK.Gauss.Comparison
import CriticalCase.MK.Killed.Potential

/-!
# GS unconditional headline (orchestration step PLUG-2)

Plugs the landed predecessors into the conditional headline `tsum_lintegral_killed_le_of` (`CriticalCase/MK/Crit/Green.lean`):
* `hOT := CriticalCase.MK.Gauss.lintegral_exp_sup_killed_le` (OT, `CriticalCase/MK/Gauss/Comparison.lean`);
* `hKC := CriticalCase.MK.Killed.lintegral_potential_eq_crit` (KC-A, `CriticalCase/MK/Killed/Potential.lean`).

The statement of `tsum_lintegral_killed_le` is the GS block of `planning/PACKETS-MK.md` verbatim.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent
open MinkowskiContent.Filtration (height alive)

variable {d : ℕ}

/-- GS: (6.3♯), the sampled killed Green sum along `t_n = n h` with one base point per time. -/
theorem tsum_lintegral_killed_le {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
    (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
        (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
        ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
            ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
              f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
          ENNReal.ofReal (C * Real.exp (-(γ * b))) *
            ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z) :=
  tsum_lintegral_killed_le_of CriticalCase.MK.Gauss.lintegral_exp_sup_killed_le
    CriticalCase.MK.Killed.lintegral_potential_eq_crit hγ hγd hV₀ hl hc hh

end CriticalCase.MK.Crit
