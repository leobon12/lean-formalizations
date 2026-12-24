import ChargeContinuity.SkelS

/-!
# What Sections 8, 9 need from the statements `StA4` (units) and `StB7`, word by word

These two sentences are parts of `StA4u` (`SkelA.lean`) and `StB7` (`SkelB2.lean`); the derivation is in `SkelSNdCheck.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-- **needed from `StB7`**: (a) the exponent is Lipschitz, (b) one `β` serves all of `I` -/
def NdB7 (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D →
  (∀ s t : ℝ, 0 < s → 0 < t → |χ t - χ s| ≤ √(2 * d) * |t - s|) ∧
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ β : ℝ, 0 < β ∧ β < √(2 * d) ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Icc a b, κ ≤ chg χ t + β

/-- **needed from `StA4`**: Definition 1.1 is closed under deterministic factors; the units (2.1) exist -/
def NdA4 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d,
  (∀ (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), IsMetricAssignment K t χ D → ∀ (c : ℝ) (hc : 0 < c), IsMetricAssignment K t χ fun g => ST.smul c hc (D g)) ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ p₀ : ℝ, 0 < p₀ → p₀ < 1 → ∃ (κ : ℝ → ℝ) (hκ : ∀ t, 0 < κ t),
    IsFam K χ (fun t g => ST.smul (κ t) (hκ t) (D t g)) ∧ IsUnit2 K (fun t g => ST.smul (κ t) (hκ t) (D t g)) (Ioi 0) p₀

end ChargeContinuity.Skel
