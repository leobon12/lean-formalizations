import PositiveQMetric.S05.Inputs

/-!
# Inputs of the second prover (PR-SV-05-B)

Only one input is declared here: the `X_n` clause of `CoarseInfimumTailInput`
(`S05/Inputs.lean`), split off so that the coarse clause, which is proved for both models
(`coarseInfimumTail_sharp`, `convCoarse_infimum_tail`), is no longer assumed. The wording is
identical to that clause.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PositiveQMetric

/-- Producing steps SV-02.1–.6 (Lemma 2.4 applied to the infimum, with the mean bound of
Lemma 2.5(1)), as used at paper text lines 1245–1250 (the `ℓ > n` case of (5.5)): on the
fixed set `V` the infimum of the full cutoff field `X_n` has mean at least `-K(n+1)` and a
Gaussian lower tail with variance parameter `K(n+1)` (this includes `n = 0`). For the
convolution field this is E-21's open item (kernel bounds P1–P2). It is the second clause of
`CoarseInfimumTailInput`, word for word. -/
def FullInfimumTailInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (V : Set (Space d)) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ V, X n ω x < -K * ((n : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * K * ((n : ℝ) + 1)))

end PositiveQMetric
