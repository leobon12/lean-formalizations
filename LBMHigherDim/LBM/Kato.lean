import LBMHigherDim.LBM.Inputs
import LBMHigherDim.PCAF.Unconditional
import LBMHigherDim.GMC.FirstMoment
import LBMHigherDim.Params.Basic

/-!
# Lemma 5.8: the LBM measure is in the Kato class (blueprint L2, §5.2)

* `ae_of_normLGFLaw`: an a.s. property of the canonical field holds a.s. for every normalized LGF (transfer through the
  law `normLGFLaw d`; this removes the universe restriction of the `Type`-valued inputs).
* `momGMCFacts_of`: LBM-MOM's input `MomGMCFacts d α` from its field part `MomFieldFacts d` and GMC2B's results (in the
  `L¹` phase given `CanonL1PhaseInput`).
* `ae_isLocalPowerBound_lbmGMC`, `ae_isKatoPB_lbmGMC` (Lemma 5.8 with L2-GMC-3, Lemma L2.2(c)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The canonical field `id` under `normLGFLaw d` is a normalized LGF. -/
theorem isNormalizedLGF_normLGFLaw (hd : 2 ≤ d) : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec d hd).2.1

theorem isProbabilityMeasure_normLGFLaw (hd : 2 ≤ d) : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1

/-- **Transfer from the canonical field**: an a.s. property of `g ∼ normLGFLaw d` holds a.s. for every normalized LGF. -/
theorem ae_of_normLGFLaw (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {p : DistRd d → Prop} (hp : ∀ᵐ g ∂(normLGFLaw d), p g) :
    ∀ᵐ ω ∂P, p (h ω) := by
  rw [← hh.map_eq_normLGFLaw hd] at hp
  exact ae_of_ae_map hh.1.measurable.aemeasurable hp

/-- LBM-MOM's input `MomGMCFacts d α` from its field part and GMC2B (`L¹` phase from `CanonL1PhaseInput`). -/
theorem momGMCFacts_of (hd : 2 ≤ d) {α : ℝ} (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α) : MomGMCFacts d α :=
  ⟨hF, fun _ _ _ hh => ⟨canonIsGMCOfInput_of_subcritical hd hL1 hh, fun ω => isLocallyFiniteMeasure_canonGMC hd _ _⟩⟩

theorem _root_.LBMHigherDim.Subcritical.alpha_lt_sqrt {γ : ℝ} (hγ : Subcritical d γ) :
    GMCTilings.alpha d γ < Real.sqrt (2 * d) :=
  hγ.alpha_lt_two.trans_le (two_le_sqrt_two_mul hγ.two_le)

/-- **L2-GMC-3** (Lemma A.2, `n = ∞`) for the LBM measure, for every normalized LGF. -/
theorem ae_isLocalPowerBound_lbmGMC {γ : ℝ} (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < d + GMCTilings.alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * GMCTilings.alpha d γ →
      IsLocalPowerBound (lbmGMC d γ (h ω)) a := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  exact ae_of_normLGFLaw hd hh (p := fun g => ∀ a : ℝ, a < d + GMCTilings.alpha d γ ^ 2 / 2 -
      Real.sqrt (2 * d) * GMCTilings.alpha d γ → IsLocalPowerBound (lbmGMC d γ g) a)
    (ae_isLocalPowerBound_canonGMC (momGMCFacts_of hd hF hL1) hγ.alpha_pos hγ.alpha_lt_sqrt
      (isNormalizedLGF_normLGFLaw hd))

/-- **Lemma 5.8** (the Kato property): a.s. `µ_{h,α} ∈ 𝒦_pb`. -/
theorem isKatoPB_of_powerBound {γ : ℝ} (hγ : Subcritical d γ) {g : DistRd d}
    (hb : ∀ a : ℝ, a < d + GMCTilings.alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * GMCTilings.alpha d γ →
      IsLocalPowerBound (lbmGMC d γ g) a) : IsKatoPB (lbmGMC d γ g) := by
  have hlt := hγ.sub_two_lt_aAlpha
  obtain ⟨a, ha1, ha2⟩ := exists_between hlt
  exact ⟨isLocallyFiniteMeasure_canonGMC hγ.two_le _ g, a, ha1, hb a ha2⟩

theorem ae_isKatoPB_lbmGMC {γ : ℝ} (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, IsKatoPB (lbmGMC d γ (h ω)) := by
  filter_upwards [ae_isLocalPowerBound_lbmGMC hγ hF hL1 hh] with ω hω
  exact isKatoPB_of_powerBound hγ hω

end LBMHigherDim
