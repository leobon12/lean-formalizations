import LBMHigherDim.ConeLBM.CovPalm.TheoremE

/-!
# Provider of the frozen theorem `theoremE`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/TheoremE.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.theoremE_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by the tactic proof below (`LBMHigherDim.ConeLBM.CovPalm.TheoremE`, LBM-CLBM1–CLBM5, LBM-CONEGMC (L56–L62; the ingredients of `theoremE_proved`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.theoremE_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Theorem E** (LBM-E, repaired by ruling L9): for an `α`-quantum cone `h⋆` (drift `β = α`), every version `M` of its GMC
on `ℝ^d ∖ {0}` (Definition L0.5, measurable in `ω`, extended by `0` at `0`; a version exists) is a.s. in `𝒦_pb` with a strictly increasing,
divergent clock from every start (B–G Lemma 6.8: the LBM is not stuck at `0`); and for every `t ∈ ℝ`, with `𝒳` the two-sided LBM
from `0` (Definition 2.12) and `R_t = sup{r > 0 : h⋆_r(𝒳_t) + Q log r = 0}`: a.s. `R_t ∈ (0,∞)`, and
`(h⋆(𝒳_t + R_t·) + Q log R_t, (R_t⁻¹(𝒳_{t+s} − 𝒳_t))_s) =law (h⋆, 𝒳)`. -/
theorem theoremE_impl (hd : Even d) (hd2 : 2 ≤ d) {γ : ℝ} (hγ : Subcritical d γ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
      (∀ᵐ ω ∂P, IsKatoPB (M ω) ∧ ∀ x, ∀ᵐ b ∂(bm x), pcafClock (M ω) b 0 = 0 ∧
        (∀ t, pcafClock (M ω) b t ≠ ⊤) ∧ Continuous (pcafClock (M ω) b) ∧ StrictMono (pcafClock (M ω) b) ∧
        Tendsto (pcafClock (M ω) b) atTop (𝓝 ⊤)) ∧
      AEMeasurable (fun q : Ω × BrownianPath d × BrownianPath d => (hs q.1, twoSidedLBM (M q.1) q.2))
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))) ∧
      ∀ t : ℝ,
        (∀ᵐ q ∂(P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))),
          (embedLevelSet (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)).Nonempty ∧
          BddAbove (embedLevelSet (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)) ∧
          0 < embedRadius (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)) ∧
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))).map (fun q =>
          (GMCTilings.coneMove (GMCTilings.coupling d γ) (twoSidedLBM (M q.1) q.2 t)
              (embedRadius (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t)) 0 (hs q.1),
            recenterScale t (embedRadius (GMCTilings.coupling d γ) (hs q.1) (twoSidedLBM (M q.1) q.2 t))
              (twoSidedLBM (M q.1) q.2))) =
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))).map (fun q => (hs q.1, twoSidedLBM (M q.1) q.2)) :=
  by exact LBMHigherDim.theoremE_of_clbm LBMHigherDim.coneClockInputs_proved
      (LBMHigherDim.coneCampbellInput_of_covPalm (LBMHigherDim.covPalmInput d)) LBMHigherDim.coneSphereDilationInput
      hd hd2 hγ hcone

end LBMHigherDim
