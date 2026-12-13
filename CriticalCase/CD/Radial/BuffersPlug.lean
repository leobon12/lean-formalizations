import CriticalCase.CD.Radial.Buffers
import CriticalCase.CD.Radial.Durations
import CriticalCase.CD.Radial.StationaryPlug
import CriticalCase.CD.Radial.FreshStartPlug

/-!
# R6, unconditional (PLUG-9)

The three conditional theorems of `CriticalCase/CD/Radial/Buffers.lean` (P-CD-R6) with the landed headlines of the
start predecessors supplied (plug-in from `planning/reports/P-CD-R6.md`):
* `hR2b` ← R2b `CriticalCase.Prob.fwdY_reversible` (`CriticalCase/Prob/ReversiblePlug.lean`);
* `hR2d` ← R2d `CriticalCase.CD.Radial.map_uShift_critLaw` (`CriticalCase/CD/Radial/StationaryPlug.lean`; the binder's
  `[NeZero d]` is bound by `_`);
* `hR4` ← R4 `CriticalCase.CD.Radial.decay_product_crit` (`CriticalCase/CD/Radial/FreshStartPlug.lean`).
`cd_lem41_crit_of` also takes R5's plan headline `hR5`. R5 has not been plugged as a module of its own, so its
conditional theorem `lintegral_prod_duration_rpow_le_crit_of` (`CriticalCase/CD/Radial/Durations.lean`, sole hypothesis
the R2d headline) is applied to R2d's headline inline. No R5 name is declared here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ}

/-- **R6 headline** (PACKETS-CD.md, card R6, verbatim; CD Lemma 4.1 (4.2) in the form (4.2′) of CD-R R6.1,
contract GCR-C2), unconditional: for `D ≥ 1`, `c₁ > 0`, `B' > 0` there are `A₀ > 0`, `C₁ ≥ 0` with
`P_*(t(c_i + c₁ A_i) − t(c_i) < D ∀ i ∈ S) ≤ C₁ e^{−B' Σ_i A_i}` for disjoint intervals with `A_i ≥ A₀`. -/
theorem measure_short_buffers_le_crit
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {D c₁ B' : ℝ} (hD : 1 ≤ D) (hc₁ : 0 < c₁) (hB' : 0 < B') :
    ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) :=
  measure_short_buffers_le_crit_of
    @CriticalCase.Prob.fwdY_reversible
    (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
    @decay_product_crit hξ hG hD hc₁ hB'

/-- **Node `cd.lem.4.1#eq4.2`** (contract `cd.lem.4.1#eq4.2@crit-1` under GCR-C2; CD Lemma 4.1 (4.2),
statement l. 484–490, proof l. 516–524), unconditional. -/
theorem cd_lem41_eq42_crit
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
    ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) :=
  cd_lem41_eq42_crit_of
    @CriticalCase.Prob.fwdY_reversible
    (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
    @decay_product_crit hξ hG

/-- **Node `cd.lem.4.1`** (contract `cd.lem.4.1@crit-1`; CD Lemma 4.1, statement l. 476–490, proof l. 494–524;
contracts GCR-C2/C2′), unconditional: (4.1) in R5's form (4.1′) and (4.2) in the form (4.2′) of R6. -/
theorem cd_lem41_crit
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    (∀ {b g₀ : ℝ}, 0 < b → b < 1 / 2 → 0 < g₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
        (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
        ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b))) ∧
    (∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i)))) :=
  cd_lem41_crit_of
    @CriticalCase.Prob.fwdY_reversible
    (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
    @decay_product_crit (@fun _ _ _ _ hξ' _ hG' _ _ hb hb2 hg₀ =>
      lintegral_prod_duration_rpow_le_crit_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
        hξ' hG' hb hb2 hg₀) hξ hG

end CriticalCase.CD.Radial
