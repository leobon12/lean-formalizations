import LBMHigherDim.ConeLBM.Palm.LMeasure

/-!
# The remaining Palm input of Theorem E (blueprint L6, Definition L6.3, Lemmas L6.4, L6.5, Propositions L6.11, L6.14 (a))

`ConeCampbellInput d`: for every subcritical `γ` (`α = alpha d γ`, `Q = coupling d γ`, `κ = Q − α`) there is a GMC
functional `𝔐` with
* `IsCovGMC 𝔐` — measurable, locally finite, exactly translation covariant (Definition L6.3 (b), Lemma L6.4 (a), (c));
* `𝔐(f + c) = e^{αc} 𝔐 f` exactly (Lemma L6.4 (c));
* `𝔐 H = Ψ_α(H)` for a.e. normalized LGF `H` (Lemma L6.5 (b) with `φ = 0`);
* `𝕄`-a.e. pair `(H − α log|·| + c, w)` is good (Proposition L6.11: `𝕄(𝒢ᶜ) = 0`);
* the Campbell formula (Proposition L6.14 (a), from Lemma L6.13 (d)): `∫𝕄(dx) ∫dU Ψ(x, F_x⁻¹(U)) = twoPointLint α 𝕃 Ψ`;
* the suspension (Proposition L6.11): `Π_#𝕄 = κ ∫ (a_τ)_# 𝒞 dτ` for every cone and every version of its GMC.

`conePalmInput_of_campbell`: it implies `ConePalmInput d`, the translation invariance of `𝕃` (Lemma L6.13 (c)) being proved
(`map_lMeasure_affineComp_cov`) from LBM-PGMC's rooted formula for every subcritical `γ` (`pathGMCInput_all`).
`theoremE_of_campbell`: Theorem E from `ConeLBMFacts`, `ConeCampbellInput`, `ConeHeightInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Named input** (Definition L6.3, Lemmas L6.4 (c), L6.5 (b), Propositions L6.11, L6.14 (a)) — see the module docstring. -/
def ConeCampbellInput.{u} (d : ℕ) : Prop :=
  Even d → ∀ {γ : ℝ}, Subcritical d γ →
    ∃ 𝔐 : DistRd d → Measure (Euc d), IsCovGMC 𝔐 ∧
      (∀ (f : DistRd d) (c : ℝ), 𝔐 (addConst f c) = ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * c)) • 𝔐 f) ∧
      (∀ᵐ H ∂normLGFLaw d, 𝔐 H = canonGMC (GMCTilings.alpha d γ) H) ∧
      (∀ᵐ x ∂brownSusp d (GMCTilings.alpha d γ), x ∈ goodM 𝔐) ∧
      (∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
        ∫⁻ x, ∫⁻ U, Ψ (x, invM 𝔐 x U) ∂(volume : Measure ℝ) ∂brownSusp d (GMCTilings.alpha d γ) =
          twoPointLint (GMCTilings.alpha d γ) (lMeasure d (GMCTilings.alpha d γ)) Ψ) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d},
        GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
        ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
          (brownSusp d (GMCTilings.alpha d γ)).map (piM 𝔐) =
            suspension (ENNReal.ofReal (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) (coneLBMLaw P hs M)
              (flowX (GMCTilings.coupling d γ))

/-- `ConeCampbellInput d → ConePalmInput d`: Lemma L6.13 (c) is proved (`map_lMeasure_affineComp_cov`). -/
theorem conePalmInput_of_campbell.{u} (hC : ConeCampbellInput.{u} d) : ConePalmInput.{u} d := by
  intro hd γ hγ
  obtain ⟨𝔐, h𝔐, hconst, hID, hgood, hF, hsusp⟩ := hC hd hγ
  exact ⟨𝔐, h𝔐, hgood, hF,
    fun z => map_lMeasure_affineComp_cov hγ.two_le h𝔐 (pathGMCInput_all hγ) hID hconst z, hsusp⟩

/-- **Theorem E** (blueprint L6, ruling L9's form; the frozen statement `theoremE` verbatim) from the three named inputs
`ConeLBMFacts` (LBM-CLBM1), `ConeCampbellInput` (the GMC functional, Props L6.11, L6.14 (a)), `ConeHeightInput` (Lemma L6.12). -/
theorem theoremE_of_campbell.{u} (hF : ConeLBMFacts.{u} d) (hC : ConeCampbellInput.{u} d) (hH : ConeHeightInput.{u} d)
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
  theoremE_of_palm hF (conePalmInput_of_campbell hC) hH hd hd2 hγ hcone

end LBMHigherDim
