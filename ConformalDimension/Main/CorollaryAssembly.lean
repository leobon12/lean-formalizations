import ConformalDimension.Main.WeakStrong
import ConformalDimension.Planar.Corollary14
import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Frozen.IsQuasisymmetric
import HigherDimLQGMetric.Frozen.IsWeakExpMetric
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.Frozen.ContMetricInstMetricSpace

/-!
# Providers of the corollaries from the statement of Theorem 1.2 (packet ASM-pre, item 3)

Each theorem takes as hypothesis `H` the statement of the frozen `ConformalDimension.theorem12` (written out verbatim,
so that this module does not import the DRAFT_SORRY anchor) and proves the statement of a frozen corollary verbatim:

* `corollary13_of_theorem12` → `corollary13` (`d ≥ 3`, weak subcritical metrics): PD1's `weak_strong_ge_three`
  (`γ := gammaOfQ d (distExp d ξ)`; the weak metric is strong at `(ξ, d/γ + γ/2)`), then part (a) of Theorem 1.2;
* `corollary14_planar_of_theorem12` → `corollary14_planar` (planar γ-LQG metric, `0 < γ < 2`): PD4's transport of the
  planar metric to `ℝ²` (`Planar.corollary14_planar_of_theorem12`);
* `corollary13_planar_of_theorem12` → `corollary13_planar` (weak γ-LQG metrics, `0 < γ < 2`): PD1's planar
  weak ⇒ strong and PD4 (`Planar.corollary13_planar_of_theorem12`).

Seals (after `theorem12` is sealed with provider `theorem12_impl`): `corollary13_impl := corollary13_of_theorem12
theorem12_impl`, and the same for the two planar corollaries.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- **Corollary 1.3 (`d ≥ 3`) from Theorem 1.2**: the statement of the frozen `theorem12` implies that of the frozen
`corollary13` (every weak subcritical exponential metric has conformal dimension `d` almost surely). -/
theorem corollary13_of_theorem12
    (H : ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
        ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
          IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) :
    ∀ (d : ℕ) (ξ : ℝ), 3 ≤ d → 0 < ξ → Real.sqrt (2 * d) < distExp d ξ →
    ∀ (D : DistRd d → ContMetric d) (c : ℝ → ℝ), IsWeakExpMetric d ξ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = d := by
  intro d ξ hd hξ hsub D c hD Ω _ P _ h hh
  obtain ⟨γ, hγ, hγc, -, hS⟩ := weak_strong_ge_three hd hξ hsub hD
  exact (H d γ ξ (by omega) hγ hγc hξ D hS P h hh).1

/-- **Corollary 1.4 (planar) from Theorem 1.2**: the statement of the frozen `theorem12` implies that of the frozen
`corollary14_planar` (the γ-LQG metric, `0 < γ < 2`, has conformal dimension `2` almost surely). -/
theorem corollary14_planar_of_theorem12
    (H : ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
        ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
          IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ D : LQGMetric.DistC → LQGMetric.ContMetric, LQGMetric.IsStrongLQGMetric γ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 :=
  Planar.corollary14_planar_of_theorem12 H

/-- **Corollary 1.3 (`d = 2`) from Theorem 1.2**: the statement of the frozen `theorem12` implies that of the frozen
`corollary13_planar` (every weak γ-LQG metric, `0 < γ < 2`, has conformal dimension `2` almost surely). -/
theorem corollary13_planar_of_theorem12
    (H : ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
        ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
          IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ (D : LQGMetric.DistC → LQGMetric.ContMetric) (c : ℝ → ℝ), LQGMetric.IsWeakLQGMetric γ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 :=
  Planar.corollary13_planar_of_theorem12 H

end ConformalDimension
