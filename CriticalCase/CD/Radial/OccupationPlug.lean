import CriticalCase.CD.Radial.Occupation
import CriticalCase.CD.Radial.StationaryPlug
import CriticalCase.CD.Radial.FreshStartPlug

/-!
# R7, unconditional (PLUG-9)

The conditional headline of `CriticalCase/CD/Radial/Occupation.lean` (P-CD-R7) with the landed headlines of the start
predecessors supplied (plug-in from `planning/reports/P-CD-R7.md`): `hR2b` ← R2b `CriticalCase.Prob.fwdY_reversible`
(`CriticalCase/Prob/ReversiblePlug.lean`), `hR2d` ← R2d `CriticalCase.CD.Radial.map_uShift_critLaw`
(`CriticalCase/CD/Radial/StationaryPlug.lean`; the binder's `[NeZero d]` is bound by `_`), `hR4` ← R4
`CriticalCase.CD.Radial.decay_product_crit` (`CriticalCase/CD/Radial/FreshStartPlug.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal Interval

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

/-- **R7 headline** (PACKETS-CD.md, card R7, verbatim; CD Lemma 4.5, (4.10), in the form (4.10′) of CD-R
Proposition R7.2, contract GCR-C3), unconditional. Node `cd.lem.4.5` (contract `cd.lem.4.5@crit-1`, modified by GCR-C3):
there is `α(r) ≤ C r (1 + log(1/r))` such that for `0 < r ≤ 1`, `v > 0` with `θ = v α(r) < 1` and disjoint intervals
`[b_i, c_i]`, `E_* exp(v Σ_i ∫_{b_i}^{c_i} 1{Y_u ≤ r} du) ≤ (1 − θ)^{−Σ_i ⌈c_i − b_i⌉}`. -/
theorem lintegral_exp_occupation_le_crit
    {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    ∃ α : ℝ → ℝ, (∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, α r ≤ C * r * (1 + Real.log (1 / r))) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v → v * α r < 1 →
        ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
              ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ μG) ≤
            ENNReal.ofReal ((1 - v * α r)⁻¹ ^ (∑ i ∈ S, ⌈c i - b i⌉₊)) :=
  lintegral_exp_occupation_le_crit_of @CriticalCase.Prob.fwdY_reversible
    (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u) @decay_product_crit hξ hG

end CriticalCase.CD.Radial
