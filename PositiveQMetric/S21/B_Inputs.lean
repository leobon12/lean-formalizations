import PositiveQMetric.Metric.Length

/-!
# Inputs of the backward SV-21 prover (PR-SV-21-B)

Earlier SV-21 steps that the forward prover (PR-SV-21) has claimed but not yet delivered in the
form needed here are stated as exact named hypotheses. Each docstring quotes the producing step of
`blueprint/SV-21.md`. These are not literature inputs and not assumptions of Theorem 13.46; the
orchestrator bridges them when the producing step lands.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-21.11 conclusion** (blueprint `SV-21.11`; Theorem 13.46, paper pp. 96–97, text lines
5094–5100), at one inactive target label with working region `W` and positive support `supp`,
for a current hybrid path `P` on `[0,T]` whose earlier replacements lie in other working regions:
"For an inactive target label `i` whose support is still visited, there exist two surviving
actual original contacts bracketing every current visit to its positive support, with original
canonical connection cost `<ε_0 s_i` inside its working region. Their current hybrid interval can
be deleted at that cost."

Formal reading: if some time of `[0,T]` visits `supp`, there are contact times `0 ≤ a < b ≤ T`
(attachment-band contacts, off the support, so every visit lies in the open interval `(a,b)`) and
an actual canonical curve `γ` on `[a,b]` (Euclidean and `E`-continuous) from `P a` to `P b`
inside `W`, with `E`-length `< ε₀ s`. -/
def S21_11FreshContactsInput {X : Type*} [TopologicalSpace X] (E : ExtMetric X) (P : ℝ → X)
    (T ε₀ s : ℝ) (W supp : Set X) : Prop :=
  (∃ t ∈ Icc (0 : ℝ) T, P t ∈ supp) →
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧
      (∀ t ∈ Icc (0 : ℝ) T, P t ∈ supp → t ∈ Ioo a b) ∧
      ∃ γ : ℝ → X, ContinuousOn γ (Icc a b) ∧ E.IsCurve γ a b ∧ γ a = P a ∧ γ b = P b ∧
        MapsTo γ (Icc a b) W ∧ E.len γ a b < ENNReal.ofReal (ε₀ * s)

end PositiveQMetric
