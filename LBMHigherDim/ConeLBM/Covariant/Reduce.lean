import LBMHigherDim.ConeLBM.Covariant.Functional
import LBMHigherDim.ConeLBM.Covariant.Dilation
import LBMHigherDim.ConeLBM.Palm.Final
import LBMHigherDim.LBM.Discharge

/-!
# `ConeCampbellInput` from the Palm clauses for the concrete covariant functional; Theorem E

CLBM2's `ConeCampbellInput d` asks for a functional `𝔐` with six clauses. For `𝔐 = covGMC α δ` (`Functional.lean`), the first
three are proved here: `IsCovGMC` (`isCovGMC_covGMC`), the additive constants (`covGMC_addConst`), and `𝔐 H = Ψ_α(H)` a.s.
(`ae_covGMC_eq_canonGMC`, along any sequence `δ` as in Lemma L6.5 (c), which exists: `exists_seq_ae_isVagueLimitSeq_canonGMC`).

**Named input `CovPalmInput d`** (Propositions L6.11, L6.14 (a)): for some such sequence `δ`, the three remaining clauses of
`ConeCampbellInput` hold for `covGMC α δ` — `𝕄`-a.e. pair is good, the Campbell formula, and the suspension identity for every
cone and every version of its GMC.

* `coneCampbellInput_of_covPalm : CovPalmInput d → ConeCampbellInput d`;
* `theoremE_of_covPalm`: **Theorem E** (the frozen statement) from LBM-CLBM1's `ConeClockInputs` and `CovPalmInput`
  (CLBM2's `ConeSphereDilationInput` is proved: `coneSphereDilationInput`).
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

/-- **Named input (Propositions L6.11, L6.14 (a) for the functional `covGMC α δ` of Definition L6.3 (b))**: for every even
`d` and subcritical `γ` there is a sequence of scales `δ_k > 0` along which the mollified GMC of the normalized LGF converges
vaguely to `Ψ_α` a.s. (Lemma L6.5 (c)), such that for `𝔐 = covGMC α δ`: `𝕄`-a.e. pair is good, the Campbell formula holds, and
`Π_#𝕄 = κ ∫ (a_τ)_# 𝒞 dτ` for every cone and every version of its GMC. -/
def CovPalmInput (d : ℕ) : Prop :=
  Even d → ∀ {γ : ℝ}, Subcritical d γ →
    ∃ δ : ℕ → ℝ, (∀ k, 0 < δ k) ∧
      (∀ᵐ H ∂normLGFLaw d,
        IsVagueLimitSeq (gmcSeq (GMCTilings.alpha d γ) δ H) (canonGMC (GMCTilings.alpha d γ) H)) ∧
      (∀ᵐ x ∂brownSusp d (GMCTilings.alpha d γ), x ∈ goodM (covGMC (GMCTilings.alpha d γ) δ)) ∧
      (∀ Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞, Measurable Ψ →
        ∫⁻ x, ∫⁻ U, Ψ (x, invM (covGMC (GMCTilings.alpha d γ) δ) x U) ∂(volume : Measure ℝ)
            ∂brownSusp d (GMCTilings.alpha d γ) =
          twoPointLint (GMCTilings.alpha d γ) (lMeasure d (GMCTilings.alpha d γ)) Ψ) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d},
        GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
        ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
          (brownSusp d (GMCTilings.alpha d γ)).map (piM (covGMC (GMCTilings.alpha d γ) δ)) =
            suspension (ENNReal.ofReal (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) (coneLBMLaw P hs M)
              (flowX (GMCTilings.coupling d γ))

/-- **`ConeCampbellInput d` from `CovPalmInput d`**: the first three clauses are proved for `covGMC α δ`. -/
theorem coneCampbellInput_of_covPalm (h : CovPalmInput.{u} d) : ConeCampbellInput.{u} d := by
  intro hd γ hγ
  obtain ⟨δ, hδ, hconv, hgood, hF, hsusp⟩ := h hd hγ
  have hα0 : 0 ≤ GMCTilings.alpha d γ := hγ.alpha_pos.le
  have hαlt : GMCTilings.alpha d γ < Real.sqrt (2 * d) := (Real.lt_sqrt hα0).2 hγ.alpha_sq_lt_two_mul
  exact ⟨covGMC _ δ, isCovGMC_covGMC hδ, fun f c => covGMC_addConst hδ f c,
    ae_covGMC_eq_canonGMC hγ.two_le hα0 hαlt hconv, hgood, hF, fun hcone M hM hGMC h0 => hsusp hcone M hM hGMC h0⟩

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.theoremE_of_covPalm` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
