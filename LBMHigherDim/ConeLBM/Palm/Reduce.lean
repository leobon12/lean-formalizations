import LBMHigherDim.ConeLBM.Palm.Symmetry
import LBMHigherDim.ConeLBM.Palm.Main
import GMCTilings.Rerooting.LMeasure

/-!
# Corollary L6.15 for the cone, from the Campbell formula and the suspension (blueprint L6, §§ L6.9–L6.15)

* `brownSusp d α` — **the measure `𝕄`** of Definition L6.9 (c): the fields `H − α log|·| + c` under `dc ⊗ Law(H)` (`H` the
  normalized LGF), with an independent two-sided Brownian path (GMCTilings' `bmR`).
* `ConePalmInput d` — the named input that replaces `ConeRerootTransport d`: an exactly covariant GMC functional `𝔐`
  (Definition L6.3 (b), Lemma L6.4 (c)) such that
  - `𝕄`-a.e. pair is good (Proposition L6.11: `𝕄(𝒢ᶜ) = 0`),
  - the Campbell formula holds (Proposition L6.14 (a)): `∫𝕄(dx) ∫dU Ψ(x, F_x⁻¹(U)) = twoPointLint α 𝕃 Ψ`, with GMCTilings'
    `lMeasure d α` for `𝕃` (Definition L6.9 (b)),
  - `𝕃` is translation invariant (Lemma L6.13 (c)),
  - `Π_#𝕄` is the suspension of `𝒞 = Law(h⋆, 𝒳)` (Proposition L6.11), for every cone and every version of its GMC.
* `coneRerootTransport_of_palm`: `ConePalmInput d → ConeRerootTransport d` (Proposition L6.14 (b), Corollary L6.15).
* `theoremE_of_palm`: Theorem E from `ConeLBMFacts`, `ConePalmInput`, `ConeHeightInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **The measure `𝕄`** (blueprint L6, Definition L6.9 (c)): the image of `Leb(dc) ⊗ Law(H) ⊗ 𝐖(dw)` under
`(c, H, w) ↦ (H − α log|·| + c, w)`. -/
noncomputable def brownSusp (d : ℕ) (α : ℝ) : Measure (DistRd d × PathR d) :=
  (((volume : Measure ℝ).prod (normLGFLaw d)).prod (bmR d)).map
    fun p => (addConst (p.1.2 + logD α 0) p.1.1, p.2)

theorem sFinite_brownSusp (hd : 2 ≤ d) (α : ℝ) : SFinite (brownSusp d α) := by
  have := (normLGFLaw_spec d hd).1
  unfold brownSusp
  infer_instance

/-- **Named input (Propositions L6.11, L6.14 (a), Lemma L6.13 (c))** — see the module docstring. -/
def ConePalmInput.{u} (d : ℕ) : Prop :=
  Even d → ∀ {γ : ℝ}, Subcritical d γ →
    ∃ 𝔐 : DistRd d → Measure (Euc d), IsCovGMC 𝔐 ∧
      (∀ᵐ x ∂brownSusp d (GMCTilings.alpha d γ), x ∈ goodM 𝔐) ∧
      (∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
        ∫⁻ x, ∫⁻ U, Ψ (x, invM 𝔐 x U) ∂(volume : Measure ℝ) ∂brownSusp d (GMCTilings.alpha d γ) =
          twoPointLint (GMCTilings.alpha d γ) (lMeasure d (GMCTilings.alpha d γ)) Ψ) ∧
      (∀ z : Euc d, (lMeasure d (GMCTilings.alpha d γ)).map (affineComp 1 z) = lMeasure d (GMCTilings.alpha d γ)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d},
        GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
        ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
          (brownSusp d (GMCTilings.alpha d γ)).map (piM 𝔐) =
            suspension (ENNReal.ofReal (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) (coneLBMLaw P hs M)
              (flowX (GMCTilings.coupling d γ))

/-- **Corollary L6.15 for the cone** (with Proposition L6.11): `ConePalmInput d → ConeRerootTransport d`. -/
theorem coneRerootTransport_of_palm.{u} (hP : ConePalmInput.{u} d) : ConeRerootTransport.{u} d := by
  intro hd γ hγ Ω _ P _ hs hcone M hM hGMC h0
  have hd2 := hγ.two_le
  have hd1 : 1 ≤ d := by omega
  obtain ⟨𝔐, h𝔐, hgood, hF, h𝔏, hsusp⟩ := hP hd hγ
  have := sFinite_brownSusp hd2 (GMCTilings.alpha d γ)
  have : SFinite (lMeasure d (GMCTilings.alpha d γ)) := sFinite_lMeasure hd2
  rw [← hsusp hcone M hM hGMC h0]
  exact h𝔐.map_piM_transport hgood (h𝔐.map_campbell_swap hd1 _ h𝔏 hF)

/-- **Theorem E** (the frozen statement) from `ConeLBMFacts`, `ConePalmInput` and `ConeHeightInput`. -/
theorem theoremE_of_palm.{u} (hF : ConeLBMFacts.{u} d) (hP : ConePalmInput.{u} d) (hH : ConeHeightInput.{u} d)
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
  theoremE_of_inputs hF (coneRerootTransport_of_palm hP) hH hd hd2 hγ hcone

end LBMHigherDim
