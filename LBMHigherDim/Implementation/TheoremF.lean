import LBMHigherDim.DMS.Lateral.TheoremF

/-!
# Provider of the frozen theorem `theoremF`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/TheoremF.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.theoremF_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by the tactic proof below (`LBMHigherDim.DMS.Lateral.TheoremF`, LBM-DMS, LBM-DMS2 (L59, L61; the proof of `theoremF_of_radial dmsRadialFacts`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.theoremF_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Theorem LBM-F** (slice L5B; rulings L20, L24, L27): `d = 2`, `γ ∈ (0,2)`, `Q = 2/γ + γ/2`, `β < Q`, `κ = Q − β`.
(F1) [DMS21, Remark 4.4]: the conditioning event has positive probability; the last zero is a.s. finite and the last-zero map is
a.e. measurable; [DMS21]'s last-zero construction satisfies (C1)–(C3), and it is the only law that does.
(F2) `𝐐_κ = coneRadialLaw 2 κ`.
(F3) a field is a `β`-quantum cone of [DMS21, Def 4.10] iff it is one of Definition 2.11 (`IsAlphaQuantumCone 2 β κ`); a [DMS21]
cone exists; and every one has the law `(𝖵^β[·] + ·)_#(P⋆_{2,κ} ⊗ Sph₂)`. -/
theorem theoremF_impl {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) -- `γ ∈ (0,2)` explicitly; equivalent to `Subcritical 2 γ` (SA#08)
    {β : ℝ} (hβ : β < GMCTilings.coupling 2 γ) :
    -- (F1)
    ((∀ ε : ℝ, 0 < ε → 0 < driftBMLaw (GMCTilings.coupling 2 γ - β) ε posPaths) ∧
      (∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, BddAbove {t : ℝ≥0 | w t + (GMCTilings.coupling 2 γ - β) * t = 0}) ∧
      AEMeasurable (postLastZero (GMCTilings.coupling 2 γ - β)) BouRabeeGwynne.realWienerLaw ∧
      IsDMSConditionedLaw (GMCTilings.coupling 2 γ - β) (dmsCondLaw (GMCTilings.coupling 2 γ - β)) ∧
      ∀ μ : Measure C(ℝ≥0, ℝ), IsDMSConditionedLaw (GMCTilings.coupling 2 γ - β) μ →
        μ = dmsCondLaw (GMCTilings.coupling 2 γ - β)) ∧
    -- (F2)
    dmsRadialLaw (GMCTilings.coupling 2 γ - β) = GMCTilings.coneRadialLaw 2 (GMCTilings.coupling 2 γ - β) ∧
    -- (F3)
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2),
      IsDMSQuantumCone β (GMCTilings.coupling 2 γ - β) h P ↔
        GMCTilings.IsAlphaQuantumCone 2 β (GMCTilings.coupling 2 γ - β) h P) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd 2),
      IsDMSQuantumCone β (GMCTilings.coupling 2 γ - β) h P) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2),
      IsDMSQuantumCone β (GMCTilings.coupling 2 γ - β) h P →
        P.map h = ((GMCTilings.coneRadialLaw 2 (GMCTilings.coupling 2 γ - β)).prod (GMCTilings.sphericalLaw 2)).map
          (Copy.coneMap β) :=
  by
    have hκ : 0 < GMCTilings.coupling 2 γ - β := sub_pos.2 hβ
    obtain ⟨hF1, hF2⟩ := dmsRadialFacts _ hκ
    exact ⟨hF1, hF2, fun P _ h => DMS.Lateral.isDMSQuantumCone_iff hκ hF2 P h,
      DMS.Lateral.exists_isDMSQuantumCone hκ hF2, fun P _ h H => DMS.Lateral.map_eq_of_isDMSQuantumCone' hF2 H⟩

end LBMHigherDim
