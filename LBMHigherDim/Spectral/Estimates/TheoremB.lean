import LBMHigherDim.Spectral.Estimates.Inputs
import LBMHigherDim.Spectral.Estimates.Large

/-!
# Block SPEC, part 2: the assembly of Theorem B (blueprint L3, §Theorem B, proof)

`theoremB_canon` (canonical field) and `theoremB_of_inputs` (every normalized LGF; the prototype `theoremB` from the named
inputs), `theoremB_kernel_of_inputs` (the prototype `theoremB_kernel`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ : ℝ}

/-- **Lemma 5.18** for the field (blueprint L3, corrected; `d ≥ 3`), on the canonical field. -/
def SpecLowerBoundStatement (d : ℕ) (γ : ℝ) : Prop :=
  3 ≤ d → ∀ β : ℝ, β < GMCTilings.coupling d γ → ∀ᵐ g ∂(normLGFLaw d),
    ∀ χ ∈ Ico (0 : ℝ) (((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β)),
      specMoment (specGMC d γ β g) χ 0 0 = ⊤

/-- **Lemma L3.11, its probabilistic part** (blueprint L3; `d = 2`), on the canonical field: a.s.
`J = ∫_1^∞ E_0[min(1, F̄_{t/2}^{−1})] dt/t < ∞` (`= ∫_{1/2}^∞ E_0[min(1,F̄_u^{−1})] du/u`). The rest of Lemma L3.11 is
`lintegral_large_time_le_J`. -/
def SpecLargeTimeStatement (d : ℕ) (γ : ℝ) : Prop :=
  d = 2 → ∀ β : ℝ, β < GMCTilings.coupling d γ → ∀ᵐ g ∂(normLGFLaw d),
    ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, min 1 (pcafClock (specGMC d γ β g) ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d))) *
      ENNReal.ofReal t⁻¹ < ⊤

/-- **Theorem B on the canonical field** (blueprint L3, §Theorem B, proof): the prototype's conclusion for
`g ∼ normLGFLaw d`, from the named inputs. -/
theorem theoremB_canon (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (h518 : SpecLowerBoundStatement d γ) (h311 : SpecLargeTimeStatement d γ)
    {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d),
      (IsKatoPB (specGMC d γ β g) ∧ ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β g) b) ∧
        Tendsto (pcafClock (specGMC d γ β g) b) atTop (𝓝 ⊤)) ∧
      (∀ χ ∈ Set.Ico 0 (((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β)),
        specMoment (specGMC d γ β g) χ 0 0 = ⊤) ∧
      (∀ x, specMoment (specGMC d γ β g) 0 x x = ⊤) ∧
      (∀ χ, ((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β) < χ →
        specMoment (specGMC d γ β g) χ 0 0 < ⊤) ∧
      HasSpecDim (specGMC d γ β g) 0 (specDim d γ β) := by
  have hd := hγ.two_le
  set α := GMCTilings.alpha d γ with hα
  set κ : ℝ := 2 + α ^ 2 / 2 - α * β with hκ
  have hκ0 : 0 < κ := SpecEst.kappaBar_pos hγ hβ
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos hγ.alpha_lt_sqrt
  have hB3 := gmcStrictMonoInput hγ hL1
  -- the lower bound for `χ < χ̄`
  have hlow : ∀ᵐ g ∂(normLGFLaw d), ∀ χ ∈ Ico (0 : ℝ) (((d : ℝ) - 2) / κ), specMoment (specGMC d γ β g) χ 0 0 = ⊤ := by
    rcases eq_or_lt_of_le hd with hd2 | hd3
    · refine Eventually.of_forall fun g χ hχ => ?_
      have : ((d : ℝ) - 2) / κ = 0 := by rw [← hd2]; simp
      rw [this] at hχ
      exact absurd hχ (by simp)
    · exact h518 hd3 β hβ
  -- the large-time input for `d = 2`
  have hJ : ∀ᵐ g ∂(normLGFLaw d), d = 2 →
      ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, min 1 (pcafClock (specGMC d γ β g) ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d))) *
        ENNReal.ofReal t⁻¹ < ⊤ := by
    rcases eq_or_lt_of_le hd with hd2 | hd3
    · filter_upwards [h311 hd2.symm β hβ] with g hg _ using hg
    · exact Eventually.of_forall fun g h2 => absurd h2 (by omega)
  filter_upwards [ae_isTCMeasure_specGMC hγ hL1 hA4 hB3 hβ, ae_hasOriginKernelBound_canon hγ hL1 hβ, hlow, hJ]
    with g hTC hB hlo hJg
  have hK := hTC.1
  have hla : ∀ χ : ℝ, 0 < χ →
      ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, psiChi χ (pcafClock (specGMC d γ β g) ω t.toNNReal).toReal
        ∂(bridge (0 : Euc d) 0 t.toNNReal)) * ENNReal.ofReal (heat t (0 : Euc d) 0) < ⊤ := by
    intro χ hχ
    rcases eq_or_lt_of_le hd with hd2 | hd3
    · refine lt_of_le_of_lt (lintegral_large_time_le_J hd hK hχ) (ENNReal.mul_lt_top ?_ (hJg hd2.symm))
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))
        ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    · exact lintegral_large_time_lt_top hd3 _ hχ 0
  have hzero : ∀ x, specMoment (specGMC d γ β g) 0 x x = ⊤ := fun x => specMoment_zero_eq_top hd hK x
  have hfin : ∀ χ, ((d : ℝ) - 2) / κ < χ → specMoment (specGMC d γ β g) χ 0 0 < ⊤ := by
    intro χ hχ
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hχ0 : 0 < χ := lt_of_le_of_lt (div_nonneg (by linarith) hκ0.le) hχ
    rw [specMoment_eq_add]
    exact ENNReal.add_lt_top.mpr ⟨lintegral_small_time_lt_top hd hK hκ0 hB hχ, hla χ hχ0⟩
  have hD : (specDim d γ β - 2) / 2 = ((d : ℝ) - 2) / κ := by
    rw [specDim, ← hα, ← hκ]; ring
  refine ⟨hTC, hlo, hzero, hfin, ?_, ?_, fun _ => hzero 0⟩
  · rw [hD]; exact hlo
  · rw [hD]; exact hfin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Theorem B** (blueprint L3; the prototype `theoremB`, every `d ≥ 2`, every `β < Q`) from the named inputs:
GMC1's `CanonL1PhaseInput` (only used when `α² ≥ d`), Lemma 5.18 (`SpecLowerBoundStatement`, only `d ≥ 3`) and Lemma L3.11
(`SpecLargeTimeStatement`: `J < ∞` a.s., only `d = 2`). -/
theorem theoremB_of_inputs (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) (hh : IsNormalizedLGF h P)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (h518 : SpecLowerBoundStatement d γ) (h311 : SpecLargeTimeStatement d γ) :
    ∀ᵐ ω ∂P,
      (IsKatoPB (specGMC d γ β (h ω)) ∧ ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β (h ω)) b) ∧
        Tendsto (pcafClock (specGMC d γ β (h ω)) b) atTop (𝓝 ⊤)) ∧
      (∀ χ ∈ Set.Ico 0 (((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β)),
        specMoment (specGMC d γ β (h ω)) χ 0 0 = ⊤) ∧
      (∀ x, specMoment (specGMC d γ β (h ω)) 0 x x = ⊤) ∧
      (∀ χ, ((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β) < χ →
        specMoment (specGMC d γ β (h ω)) χ 0 0 < ⊤) ∧
      HasSpecDim (specGMC d γ β (h ω)) 0 (specDim d γ β) :=
  ae_of_normLGFLaw hγ.two_le hh (theoremB_canon hγ hL1 h518 h311 hβ)

/-- **Theorem B, (Biv)–(Bv), on the canonical field** (blueprint L3, Lemma 5.16, Corollary L3.9; the prototype `theoremB_kernel`) from the named
inputs: GMC1's `CanonL1PhaseInput`, the heat kernel (`HeatKernelInput`, packet LBM-L2A) and Lemma 5.16 / Corollary L3.9(b)
for measures satisfying Hypothesis L2A.1 (`SpecKernelStatement`, packet LBM-SPEC1). -/
theorem theoremB_kernel_canon (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hHK : HeatKernelInput d) (hK : SpecKernelStatement d) :
    ∀ᵐ g ∂(normLGFLaw d),
      ((∀ x, AEMeasurable (GMCTilings.lbmPath (specGMC d γ β g)) (bm x)) ∧
        HasHeatKernel (lbmLawFrom (specGMC d γ β g)) (specGMC d γ β g)) ∧
      (∀ (x : Euc d) (ψ : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞), Measurable ψ → Measurable f →
        Measurable (Function.uncurry (psiKernel (specGMC d γ β g) ψ)) ∧
        ∫⁻ t in Set.Ioi (0 : ℝ), ψ t * lbmSemigroup (specGMC d γ β g) t.toNNReal f x =
          ∫⁻ y, f y * psiKernel (specGMC d γ β g) ψ x y ∂(specGMC d γ β g)) ∧
      ∀ p : ℝ × Euc d × Euc d → ℝ≥0, Measurable p →
        (∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom (specGMC d γ β g) x).map (fun q => q.path t) =
          (specGMC d γ β g).withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞)) →
        ∀ x, ∀ᵐ y ∂(specGMC d γ β g), ∀ χ : ℝ, 0 ≤ χ →
          ∫⁻ t in Set.Ioi (0 : ℝ), psiChi χ t * (p (t, x, y) : ℝ≥0∞) = specMoment (specGMC d γ β g) χ x y := by
  have hd := hγ.two_le
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos hγ.alpha_lt_sqrt
  have hB3 := gmcStrictMonoInput hγ hL1
  filter_upwards [ae_isTCMeasure_specGMC hγ hL1 hA4 hB3 hβ] with g hTC
  have := hTC.1.1
  exact ⟨⟨fun x => aemeasurable_lbmPath hd hTC.1 hTC.2 x, hHK _ hTC⟩, (hK _ hTC).1, (hK _ hTC).2⟩

/-- **Theorem B, (Biv)–(Bv)** (blueprint L3, Lemma 5.16, Corollary L3.9; the prototype `theoremB_kernel`) from the named
inputs: GMC1's `CanonL1PhaseInput`, the heat kernel (`HeatKernelInput`, packet LBM-L2A) and Lemma 5.16 / Corollary L3.9(b)
for measures satisfying Hypothesis L2A.1 (`SpecKernelStatement`, packet LBM-SPEC1). -/
theorem theoremB_kernel_of_inputs (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hh : IsNormalizedLGF h P)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hHK : HeatKernelInput d) (hK : SpecKernelStatement d) :
    ∀ᵐ ω ∂P,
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
  ae_of_normLGFLaw hγ.two_le hh (theoremB_kernel_canon hγ hβ hL1 hHK hK)

end LBMHigherDim
