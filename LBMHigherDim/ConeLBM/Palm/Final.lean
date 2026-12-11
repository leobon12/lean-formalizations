import LBMHigherDim.ConeLBM.Palm.Campbell
import LBMHigherDim.ConeLBM.Palm.Height
import LBMHigherDim.ConeLBM.Main
import LBMHigherDim.Prototype.TierC

/-!
# Theorem E: the final assembly (blueprint L6, Theorem E; ruling L9)

* `coneLBMFacts_of_clockInputs`: LBM-CLBM1's `theoremE_clock_of_input` (with `β = α`) discharges `ConeLBMFacts d` from
  CLBM1's named inputs `ConeClockInputs`.
* `theoremE_of_clbm`: the frozen statement of `theoremE`, from `ConeClockInputs`, `ConeCampbellInput d`,
  `ConeSphereDilationInput d` (`ConeHeightInput d` is proved from it, `coneHeightInput_of_dilation`);
  the `example` checks that its type is exactly the prototype's (= the frozen anchor's) `theoremE`, given the inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- LBM-CLBM1's results discharge `ConeLBMFacts d` (`theoremE_clock_of_input` with `β = α < Q`). -/
theorem coneLBMFacts_of_clockInputs (hin : ConeClockInputs) : ConeLBMFacts.{u} d := by
  intro hd γ hγ Ω _ P _ hs hcone
  have hβ : GMCTilings.alpha d γ < GMCTilings.coupling d γ := by
    have := coupling_sub_alpha_pos hγ
    linarith
  exact theoremE_clock_of_input hγ.two_le hcone (hin.gmc d γ _ hd hγ hβ)
    (coneClockGoodInput_of (hin.kato d γ _ hd hγ hβ) (hin.increase d γ _ hd hγ hβ) (hin.diverge d γ _ hd hγ hβ))

/-- **Theorem E** (blueprint L6, ruling L9's form; the frozen statement `theoremE` verbatim), from LBM-CLBM1's named inputs
`ConeClockInputs` (Prop L6.8) and this packet's `ConeCampbellInput` (the GMC functional of Def L6.3 with Lemma L6.5,
Props L6.11, L6.14 (a)) and `ConeSphereDilationInput` (Lemma L6.5 (a) at the origin for `sphereAvg`). -/
theorem theoremE_of_clbm (hin : ConeClockInputs) (hC : ConeCampbellInput.{u} d) (hD : ConeSphereDilationInput.{u} d)
    (hd : Even d) (hd2 : 2 ≤ d) {γ : ℝ} (hγ : Subcritical d γ) {Ω : Type u} [MeasurableSpace Ω]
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
  theoremE_of_campbell (coneLBMFacts_of_clockInputs hin) hC (coneHeightInput_of_dilation hD) hd hd2 hγ hcone

-- (LBM-FROZEN2, switch to the frozen layer: an `example` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
