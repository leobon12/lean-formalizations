import PositiveQMetric.S04.CompactSetsConv

/-!
# Beside step L1: almost sure exponents for the white-noise bands of a smooth kernel, `d ≥ 3`, the statements

The step L1 itself (`RT6.StL1`, for the smoothed field) is proved in `LaMain.lean`, without this file.

`Y n` is the band of depth `n` (cutoff `2^{-n}`), `t_n = n log 2`, `Q = annularQ K ξ`; the weight of a path is `e^{+ξ Y_n}` (sign of the libraries).

* (a) for every fixed centre `z` and radius `r > 0`, almost surely `log acrossDist ξ (Y_n) z (2r) r / t_n → -(1 - ξQ)`;
* (b) for fixed disjoint compact sets `A`, `B` with nonempty interiors there is a bounded open convex `V ⊇ A ∪ B`, chosen before the probability space, such that almost surely the distance of `A` and `B` in `V` is at most `exp((-(1-ξQ)+ε) t_n)`, for every `ε > 0` and all large `n`.

Default values: at `n = 0` the quotient in (a) is `0`, only large `n` matter. The distance in (a) is positive, so the logarithm is a true one; in (b) `V` is convex and contains `A` and `B`, so the infimum over paths is one over a nonempty set (`La.setDist_pos`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open HigherDimLQGMetric.DGZ
open PositiveQMetric

namespace ThickPoints.La

universe u

/-- (a): the crossing of one cube annulus. -/
def StBandShell : Prop :=
  ∀ {d : ℕ} (K : NoiseKernel d) (ξ : ℝ), 3 ≤ d → 0 < ξ → ∀ (z : Space d) (r : ℝ), 0 < r →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (Y : ℕ → Space d → Ω → ℝ), IsDyadicRealization K.1 P W Y →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun x => Y n x ω) z (2 * r) r) / (n * Real.log 2)) atTop (𝓝 (-(1 - ξ * annularQ K ξ)))

/-- (b): the distance of two sets inside a bounded convex domain, upper bound. -/
def StBandSets : Prop :=
  ∀ {d : ℕ} (K : NoiseKernel d) (ξ : ℝ), 3 ≤ d → 0 < ξ → ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
    ∃ V : Set (Space d), IsOpen V ∧ Convex ℝ V ∧ Bornology.IsBounded V ∧ A ∪ B ⊆ V ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (Y : ℕ → Space d → Ω → ℝ), IsDyadicRealization K.1 P W Y →
        ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, lfppSetDist ξ (fun x => Y n x ω) V A B ≤ Real.exp ((-(1 - ξ * annularQ K ξ) + ε) * (n * Real.log 2))

end ThickPoints.La
