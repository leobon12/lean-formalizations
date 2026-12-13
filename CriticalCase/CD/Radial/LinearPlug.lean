import CriticalCase.CD.Radial.Linear
import CriticalCase.CD.Radial.PathMeasurePlug

/-!
# R3c, unconditional (PLUG-15)

Every conditional `_of` theorem of `CriticalCase/CD/Radial/Linear.lean` (P-CD-R3c), with R3b's landed headline
`CriticalCase.CD.Radial.lintegral_envFlow_critN` (`CriticalCase/CD/Radial/PathMeasurePlug.lean`) supplied for the binder
`hR3b` (plug-in term of `planning/reports/P-CD-R3c.md`). Each theorem is named as its `_of` original minus `_of`, with
the same statement minus `hR3b`.

The R3c headline `exists_critN_sup_lt_eq` is the card's statement verbatim (PACKETS-CD.md, card R3c). The card text has
no `[NeZero d]` and no `d` at all, so nothing is added.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

section Headline

open Linear

variable {ξ : ℝ}

/-- `G(L) = G(1) L` for `L > 0` (linearity), unconditional. -/
theorem Linear.critG_eq_mul (hξ : 0 < ξ) {L : ℝ} (hL : 0 < L) : critG ξ L = critG ξ 1 * ENNReal.ofReal L :=
  Linear.critG_eq_mul_of (@fun _ _ _ _ hξ' _ hG' s _ hf => lintegral_envFlow_critN hξ' hG' s hf) hξ hL

/-- `0 < G(1) < ∞`, unconditional. -/
theorem Linear.critG_one_pos (hξ : 0 < ξ) : 0 < (critG ξ 1).toReal :=
  Linear.critG_one_pos_of (@fun _ _ _ _ hξ' _ hG' s _ hf => lintegral_envFlow_critN hξ' hG' s hf) hξ

/-- **R3c headline** (PACKETS-CD.md, card R3c, verbatim), unconditional: CD-R Proposition R3.2, Lemma 7.1's identity
`N(M < L) = κ L` with `κ > 0` (`J = ∫_0^∞ e^{ξ X_s} ds`, `κ = (Linear.critG ξ 1).toReal`). -/
theorem exists_critN_sup_lt_eq (hξ : 0 < ξ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ L : ℝ, 0 ≤ L →
      ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
          {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
        ENNReal.ofReal (κ * L) :=
  exists_critN_sup_lt_eq_of (@fun _ _ _ _ hξ' _ hG' s _ hf => lintegral_envFlow_critN hξ' hG' s hf) hξ

/-- **CD-R Lemma R3.5 (prefix densities)**, unconditional, with the same `κ` as the headline:
`N(M < L) = κ L` and `N(F(X|_T) 1{M < L}) = κ E_W[F(B|_T) 1{max_{[0,T]} B < L} (L − B_T)]`. -/
theorem exists_critN_prefix (hξ : 0 < ξ) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ L : ℝ, 0 ≤ L →
        ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
            {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
          ENNReal.ofReal (κ * L)) ∧
      ∀ (T : ℝ≥0) (L : ℝ) {F : C(ℝ≥0, ℝ) → ℝ≥0∞}, Measurable F →
        ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
            (F (stopAt T X) *
              {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X) ∂(critPastLaw ξ) =
          ENNReal.ofReal κ * ∫⁻ B, F (stopAt T B) *
            ({X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) (stopAt T B) *
              ENNReal.ofReal (L - B T)) ∂BouRabeeGwynne.realWienerLaw :=
  exists_critN_prefix_of (@fun _ _ _ _ hξ' _ hG' s _ hf => lintegral_envFlow_critN hξ' hG' s hf) hξ

end Headline

end CriticalCase.CD.Radial
