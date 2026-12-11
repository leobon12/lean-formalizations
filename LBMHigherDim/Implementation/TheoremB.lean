import LBMHigherDim.Spectral.Estimates2.TheoremB

/-!
# Provider of the frozen theorem `theoremB`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/TheoremB.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.theoremB_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierB.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.theoremB_unconditional` (`LBMHigherDim.Spectral.Estimates2.TheoremB`, LBM-SPEC3 (L54)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.theoremB_impl` applied to the explicit binder names.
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

/-- **Theorem B** (LBM-B (Bi)–(Biii) and the spectral dimension): `P`-a.s., `µ̄ ∈ 𝒦_pb` with strictly increasing divergent
clock from every start; `m_χ(0) = ∞` for `χ ∈ [0, χ̄)` and `m_0(x) = ∞` for every `x`; `m_χ(0) < ∞` for `χ > χ̄`; hence
`d_{h̄,α}(0) = D` (one null set for all `χ`). -/
theorem theoremB_impl (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      (IsKatoPB (specGMC d γ β (h ω)) ∧ ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β (h ω)) b) ∧
        Tendsto (pcafClock (specGMC d γ β (h ω)) b) atTop (𝓝 ⊤)) ∧
      (∀ χ ∈ Set.Ico 0 (((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β)),
        specMoment (specGMC d γ β (h ω)) χ 0 0 = ⊤) ∧
      (∀ x, specMoment (specGMC d γ β (h ω)) 0 x x = ⊤) ∧
      (∀ χ, ((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β) < χ →
        specMoment (specGMC d γ β (h ω)) χ 0 0 < ⊤) ∧
      HasSpecDim (specGMC d γ β (h ω)) 0 (specDim d γ β) :=
  by exact LBMHigherDim.theoremB_unconditional hγ hβ hh

end LBMHigherDim
