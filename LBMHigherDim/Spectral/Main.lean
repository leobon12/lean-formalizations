import LBMHigherDim.Spectral.Moments

/-!
# Theorem B, structural part, for `µ̄ = |·|^{−αβ} µ_h` (blueprint L3, Proposition L3.6, Lemma 5.16, Corollary L3.9)

* `ae_specGMC_lbm` (**Proposition L3.6**, on the canonical field): a.s. `µ̄ ∈ 𝒦_pb`, its clock is a PCAF in the strict sense with
  the Revuz formula and the Green martingale (a), (b); strictly increasing (c) and divergent (d) from every start; and the
  occupation formula of its LBM (e).
* `theoremB_structural`: the first conjunct of the prototype `theoremB`, for every normalized LGF.
* `theoremB_kernel_of`: the prototype `theoremB_kernel`'s conclusion, verbatim, for every normalized LGF.
Inputs: GMC1's `CanonL1PhaseInput`, `SpecPrereqs d` (Lemma A.4, (B3) for `µ_h`, the spectral heat kernel), and for
Lemma 5.16 / Corollary L3.9 the open Lemma L3.8 (`PastRevuzInput d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- **Lemma L3.8 for every admissible measure** (blueprint L3, exact statement; named input: see the report). -/
def PastRevuzInput (d : ℕ) : Prop := ∀ ν : Measure (Euc d), IsAdmissible ν → PastRevuzStatement ν

theorem measurable_psiChi (χ : ℝ) : Measurable (psiChi χ) :=
  ((measurable_id.pow_const χ).mul (Real.measurable_exp.comp measurable_neg)).ennreal_ofReal

theorem IsTCMeasure.isAdmissible {ν : Measure (Euc d)} (hν : IsTCMeasure ν) : IsAdmissible ν :=
  ⟨hν.1, fun x => (hν.2 x).mono fun _ h => h.1⟩

/-- **Proposition L3.6** (blueprint L3; Theorem 5.12 and Definition 2.4 for `h̄`), on the canonical field. -/
theorem ae_specGMC_lbm {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hpre : SpecPrereqs d) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (specGMC d γ β g) ∧
      (IsStrictPCAF (pcafClock (specGMC d γ β g)) ∧ HasRevuzFormula (pcafClock (specGMC d γ β g)) (specGMC d γ β g) ∧
        HasGreenMartingale (pcafClock (specGMC d γ β g)) (specGMC d γ β g)) ∧
      (∀ x : Euc d, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β g) b) ∧
        Tendsto (pcafClock (specGMC d γ β g) b) atTop (𝓝 ⊤)) ∧
      ∀ (x : Euc d) (ψ : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞), Measurable ψ → Measurable f →
        (∀ᵐ b ∂(bm x), (GMCTilings.lbmPath (specGMC d γ β g) b).path 0 = x) ∧
        ∫⁻ b, (∫⁻ t in Ioi (0 : ℝ), ψ t * f ((GMCTilings.lbmPath (specGMC d γ β g) b).path t.toNNReal)) ∂(bm x) =
          ∫⁻ b, ∫⁻ s, ψ (pcafClock (specGMC d γ β g) b s.toNNReal).toReal * f (b s.toNNReal)
            ∂clockMeasure (pcafClock (specGMC d γ β g) b) ∂(bm x) := by
  have hd := hγ.two_le
  have hα := hγ.alpha_pos
  filter_upwards [ae_isTCMeasure_specGMC hγ hL1 (hpre.1 _ hα (alpha_lt_sqrt hγ)) (hpre.2.1 γ hγ) hβ] with g hg
  exact ⟨hg.1, kato_isStrictPCAF hd hg.1, hg.2, fun x ψ f hψ hf =>
    ⟨ae_lbmPath_zero hd hg x, lintegral_occupation_lbmPath hd hg x hψ hf⟩⟩

/-- **Theorem B, first clause** (prototype `theoremB`, (Bi)–(Biii) structural part), for every normalized LGF. -/
theorem theoremB_structural {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hpre : SpecPrereqs d) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsKatoPB (specGMC d γ β (h ω)) ∧ ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β (h ω)) b) ∧
      Tendsto (pcafClock (specGMC d γ β (h ω)) b) atTop (𝓝 ⊤) := by
  refine ae_comp_of_ae_normLGFLaw (p := fun g => IsKatoPB (specGMC d γ β g) ∧ ∀ x, ∀ᵐ b ∂(bm x),
    StrictMono (pcafClock (specGMC d γ β g) b) ∧ Tendsto (pcafClock (specGMC d γ β g) b) atTop (𝓝 ⊤))
    hγ.two_le hh ?_
  filter_upwards [ae_specGMC_lbm hγ hL1 hpre hβ] with g hg
  exact ⟨hg.1, hg.2.2.1⟩

/-- **The prototype `theoremB_kernel`** (LBM-B (Biv), (Bv); Lemma 5.16, Corollary L3.9 (b), Proposition 2.5 for `h̄`), its
conclusion verbatim, for every normalized LGF, from the inputs. -/
theorem theoremB_kernel_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hpre : SpecPrereqs d) (hPR : PastRevuzInput d) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hh : IsNormalizedLGF h P) :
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
          ∫⁻ t in Set.Ioi (0 : ℝ), psiChi χ t * (p (t, x, y) : ℝ≥0∞) = specMoment (specGMC d γ β (h ω)) χ x y := by
  have hd := hγ.two_le
  have hα := hγ.alpha_pos
  have hTC := ae_isTCMeasure_specGMC hγ hL1 (hpre.1 _ hα (alpha_lt_sqrt hγ)) (hpre.2.1 γ hγ) hβ
  filter_upwards [ae_comp_of_ae_normLGFLaw (p := fun g => IsTCMeasure (specGMC d γ β g)) hd hh hTC] with ω hg
  have := hg.1.1
  have hPRg := hPR _ hg.isAdmissible
  refine ⟨⟨fun x => aemeasurable_lbmPath hd hg.1 hg.2 x, hpre.2.2 _ hg⟩, fun x ψ f hψ hf =>
    ⟨measurable_psiKernel _ hψ, lintegral_psiKernel hd hg hPRg x hψ hf⟩, fun p hp hpk x => ?_⟩
  filter_upwards [ae_forall_lintegral_heatKernel_eq hd hg hPRg hp hpk x] with y hy χ _
  exact hy (psiChi χ) (measurable_psiChi χ)

end LBMHigherDim
