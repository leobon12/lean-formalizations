import LBMHigherDim.Spectral.Past.Main

/-!
# Provider of the frozen theorem `theoremB_kernel`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/TheoremBKernel.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.theoremB_kernel_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierB.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.theoremB_kernel_all` (`LBMHigherDim.Spectral.Past.Main`, LBM-SPEC4 (L55)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.theoremB_kernel_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {γ : ℝ}

/-- **LBM-B (Biv), (Bv)**: the justification of Definition 2.7 (B–G Lemma 5.16, (2.12)): `∫ ψ(t) P̄_t f(x) dt =
∫ f(y) k_ψ(x,y) µ̄(dy)` with `k_ψ` Borel; and every Borel heat kernel `p̄` of the LBM of `µ̄` satisfies, for each `x`,
`∫₀^∞ t^χ e^{−t} p̄_t(x,y) dt = m_χ(x,y)` for `µ̄`-a.e. `y` and all `χ ≥ 0`; and such a `p̄` exists (SA#01). -/
theorem theoremB_kernel_impl (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      -- SA#01: such a heat kernel `p̄` exists (Thm L2A.11(b) for `µ̄`); SV#01: the LBM path is `P_x`-a.e. measurable, so
      -- `lbmLawFrom µ̄ x` is a genuine push-forward (a non-a.e.-measurable `map` would be a Dirac junk law, L25)
      ((∀ x, AEMeasurable (GMCTilings.lbmPath (specGMC d γ β (h ω))) (bm x)) ∧
        HasHeatKernel (lbmLawFrom (specGMC d γ β (h ω))) (specGMC d γ β (h ω))) ∧
      (∀ (x : Euc d) (ψ : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞), Measurable ψ → Measurable f →
        Measurable (Function.uncurry (psiKernel (specGMC d γ β (h ω)) ψ)) ∧
        ∫⁻ t in Set.Ioi (0 : ℝ), ψ t * lbmSemigroup (specGMC d γ β (h ω)) t.toNNReal f x =
          ∫⁻ y, f y * psiKernel (specGMC d γ β (h ω)) ψ x y ∂(specGMC d γ β (h ω))) ∧
      ∀ p : ℝ × Euc d × Euc d → ℝ≥0, Measurable p →
        (∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom (specGMC d γ β (h ω)) x).map (fun q => q.path t) =
          (specGMC d γ β (h ω)).withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞)) →
        ∀ x, ∀ᵐ y ∂(specGMC d γ β (h ω)), ∀ χ : ℝ, 0 ≤ χ →
          ∫⁻ t in Set.Ioi (0 : ℝ), psiChi χ t * (p (t, x, y) : ℝ≥0∞) = specMoment (specGMC d γ β (h ω)) χ x y :=
  by exact LBMHigherDim.theoremB_kernel_all hγ hβ hh

end LBMHigherDim
