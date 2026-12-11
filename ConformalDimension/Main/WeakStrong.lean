import HigherDimLQGMetric.Main.Inputs
import HigherDimLQGMetric.Sec10.Cor102
import HigherDimLQGMetric.Frozen.Theorem14Sharp
import HigherDimLQGMetric.Frozen.IsWeakExpMetric
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.DistExp
import ConformalDimension.ConfDimAPI.Parameters

/-!
# Weak ⇒ strong for `d ≥ 3` (blueprint D §4.2, the route of Corollary 1.3 for `d ≥ 3`)

For `d ≥ 3`, `ξ > 0` subcritical (`√(2d) < Q(ξ) = distExp d ξ`) and a weak assignment `IsWeakExpMetric d ξ D c`
(the Contreras Hip–Zhuang class, arbitrary normalizers `c`):

* `isStrongExpMetric_of_isWeakExpMetric`: `D` is strong at `(ξ, Q(ξ))`. *Proof:* `theorem16Shape'` (HDM
  `Main/Inputs.lean`, [CHZ, Thm 1.6]) makes `D` sharp weak at `Q(ξ)`; `cor102Sharp_of theorem14Sharp` (HDM
  `Sec10/Cor102.lean`: a sharp weak assignment is strong, via uniqueness) makes it strong.
* `weak_strong_ge_three`: with `γ := Q − √(Q² − 2d)` (`gammaOfQ`, Lemma 0.1), `γ ∈ (0, √(2d))`,
  `Q(ξ) = d/γ + γ/2`, and `IsStrongExpMetric d ξ (d/γ + γ/2) D` — the hypotheses of the frozen `theorem12`.

Propositions 10.1 and 10.2 of the paper are bypassed (ruling C7, blueprint D §4.2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- **Weak ⇒ strong, `d ≥ 3`.** Every weak subcritical exponential metric is strong at `(ξ, Q(ξ))`. -/
theorem isStrongExpMetric_of_isWeakExpMetric {d : ℕ} (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hsub : Real.sqrt (2 * d) < distExp d ξ) {D : DistRd d → ContMetric d} {c : ℝ → ℝ}
    (hD : IsWeakExpMetric d ξ D c) : IsStrongExpMetric d ξ (distExp d ξ) D :=
  cor102Sharp_of theorem14Sharp d hd hξ hsub (theorem16Shape' d hd hξ hsub hD).2

/-- **Weak ⇒ strong, `d ≥ 3`, in the parameters of `theorem12`.** A weak subcritical exponential metric is strong at
`(ξ, d/γ + γ/2)` for `γ = gammaOfQ d (distExp d ξ) ∈ (0, √(2d))`, and `Q(ξ) = d/γ + γ/2`. -/
theorem weak_strong_ge_three {d : ℕ} (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hsub : Real.sqrt (2 * d) < distExp d ξ) {D : DistRd d → ContMetric d} {c : ℝ → ℝ}
    (hD : IsWeakExpMetric d ξ D c) :
    ∃ γ : ℝ, 0 < γ ∧ γ < Real.sqrt (2 * d) ∧ distExp d ξ = (d : ℝ) / γ + γ / 2 ∧
      IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨gammaOfQ d (distExp d ξ), gammaOfQ_pos hd0 hsub, gammaOfQ_lt_sqrt hd0 hsub,
    (div_add_half_gammaOfQ hd0 hsub).symm, ?_⟩
  rw [div_add_half_gammaOfQ hd0 hsub]
  exact isStrongExpMetric_of_isWeakExpMetric hd hξ hsub hD

end ConformalDimension
