import CriticalCase.CD.Radial.FreshStart
import CriticalCase.CD.Radial.StationaryPlug

/-!
# R4, unconditional (PLUG-9)

The two conditional theorems of `CriticalCase/CD/Radial/FreshStart.lean` (P-CD-R4) with R2d's headline
`CriticalCase.CD.Radial.map_uShift_critLaw` (`CriticalCase/CD/Radial/StationaryPlug.lean`) supplied for the binder
`hR2d`. The binder carries `[NeZero d]`; R2d's theorem does not need it, so it is bound by `_` in the plug-in term.
Context `[NeZero d]` as in FreshStart.lean and the ProbeR context of the R4 card.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **Node `cd.prop.3.3`** (contract `cd.prop.3.3@crit-1`, display (3.10); CD Proposition 3.3, l. 445–454,
proof l. 456–468), unconditional: for `p > 0` and pairwise disjoint intervals `[b_i, c_i]`,
`E_* exp(−p Σ_i [t(c_i) − t(b_i)]) ≤ exp(−√(2p) Σ_i |I_i|)`. -/
theorem lintegral_exp_neg_sum_tClock_le_crit
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) {p : ℝ} (hp : 0 < p)
    (S : Finset ℕ) (b c : ℕ → ℝ) (hbc : ∀ i ∈ S, b i ≤ c i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
        ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * p) * ∑ i ∈ S, (c i - b i)))) :=
  lintegral_exp_neg_sum_tClock_le_crit_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
    hξ hG hp S b c hbc hdisj

/-- **R4 headline** (PACKETS-CD.md, card R4, verbatim), unconditional: for `0 < p' < p` there is `C ≥ 0`
with `E_* exp(−p Σ_i [t(c_i) − t(b_i)]) ≤ ∏_i C e^{−√(2p') (c_i − b_i)}` for disjoint intervals of length `≥ 1`. -/
theorem decay_product_crit
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) {p p' : ℝ}
    (hp' : 0 < p') (hpp : p' < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
          ∂(critLaw d ξ μG) ≤
        ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i - b i)))) :=
  decay_product_crit_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u) hξ hG hp' hpp

end CriticalCase.CD.Radial
