import LBMHigherDim.ConeLBM.CovPalm.Good
import LBMHigherDim.ConeLBM.ConeClockFinal

/-!
# `CovPalmInput` from the Campbell and suspension clauses (blueprint L6, Propositions L6.11, L6.14 (a))

`CovPalmInput d` (LBM-CLBM4) asks, for some sequence `δ` as in Lemma L6.5 (c), for three clauses on `𝔐 = covGMC α δ`. The
good-pairs clause is proved for EVERY such `δ` (`ae_brownSusp_goodM`). The two others are stated here, also for every such
`δ` (stronger than the existential form):

* `CovCampbellInput d` — Proposition L6.14 (a): `∫𝕄(dx) ∫dU Ψ(x, F_x⁻¹ U) = twoPointLint α 𝕃 Ψ`;
* `CovSuspInput d` — Proposition L6.11: `Π_#𝕄 = κ ∫ (a_τ)_# 𝒞 dτ` for every cone and every version of its GMC.

* `covPalmInput_of : CovCampbellInput d → CovSuspInput d → CovPalmInput d` (with `exists_seq_ae_isVagueLimitSeq_canonGMC`);
* `theoremE_of_covInputs`: Theorem E (the frozen statement) from them, with `coneClockInputs_proved`.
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

/-- **The Campbell clause (Proposition L6.14 (a)) for `covGMC`**, for every sequence `δ` as in Lemma L6.5 (c). -/
def CovCampbellInput (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, Subcritical d γ → ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) → Tendsto δ atTop (𝓝 0) →
    (∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H)) →
    ∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x, ∫⁻ U, Ψ (x, invM (covGMC (GMCTilings.alpha d γ) δ) x U) ∂(volume : Measure ℝ)
          ∂brownSusp d (GMCTilings.alpha d γ) =
        twoPointLint (GMCTilings.alpha d γ) (lMeasure d (GMCTilings.alpha d γ)) Ψ

/-- **The suspension clause (Proposition L6.11) for `covGMC`**, for every sequence `δ` as in Lemma L6.5 (c). -/
def CovSuspInput.{v} (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, Subcritical d γ → ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) → Tendsto δ atTop (𝓝 0) →
    (∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H)) →
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d},
      GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
      ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
        (brownSusp d (GMCTilings.alpha d γ)).map (piM (covGMC (GMCTilings.alpha d γ) δ)) =
          suspension (ENNReal.ofReal (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) (coneLBMLaw P hs M)
            (flowX (GMCTilings.coupling d γ))

/-- **`CovPalmInput d`** from the Campbell and suspension clauses (the good pairs are proved). -/
theorem covPalmInput_of (hC : CovCampbellInput d) (hS : CovSuspInput.{u} d) : CovPalmInput.{u} d := by
  intro _ γ hγ
  obtain ⟨δ, hδ, hδ0, hconv⟩ :=
    exists_seq_ae_isVagueLimitSeq_canonGMC hγ.two_le hγ.alpha_pos hγ.alpha_sq_lt_two_mul
  exact ⟨δ, hδ, hconv, ae_brownSusp_goodM hγ hδ hδ0 hconv, hC hγ δ hδ hδ0 hconv,
    fun hcone M hM hGMC h0 => hS hγ δ hδ hδ0 hconv hcone M hM hGMC h0⟩

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.theoremE_of_covInputs` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
