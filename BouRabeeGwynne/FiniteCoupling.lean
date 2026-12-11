import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite coupling-failure union bound

This is the probability bookkeeping behind the factor `K` in the corrected
proof of Theorem 4.1.
-/

open scoped ENNReal

namespace BouRabeeGwynne

open MeasureTheory

/-- A union of `K` bad coupling events, each of mass at most `p`, has mass at most `K p`. -/
theorem measure_iUnion_fin_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : ℕ) (bad : Fin K → Set Ω) (p : ℝ≥0∞)
    (hbad : ∀ i, μ (bad i) ≤ p) :
    μ (⋃ i, bad i) ≤ (K : ℝ≥0∞) * p := by
  calc
    μ (⋃ i, bad i) ≤ ∑' i : Fin K, μ (bad i) := measure_iUnion_le bad
    _ ≤ ∑' _i : Fin K, p := ENNReal.tsum_le_tsum hbad
    _ = (K : ℝ≥0∞) * p := by simp

end BouRabeeGwynne
