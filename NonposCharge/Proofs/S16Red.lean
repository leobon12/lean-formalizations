import NonposCharge.Proofs.S16Rea
import NonposCharge.Proofs.S13Exi
import NonposCharge.Proofs.S13Hme
import NonposCharge.Proofs.S13Res
import NonposCharge.Proofs.S14Unq
import NonposCharge.Proofs.S10NorA
import NonposCharge.Defs.S16

/-!
# Lemma 16.2 (`lem:reduce`): reduction to `𝖣`

`S16Red.exists_limitMetric`: for every `D_∞` as in Theorem 12.4 there is a metric `D` as in Theorem 13.8 with `D_h = 𝖣` almost surely. By uniqueness `X_h = c 𝖣`, by (A3) `X_{h+f} = e^{ξf} · X_h` for all `f` simultaneously, and Lemma 16.1
goes from `h` to every field with the law of `h`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace S16Red

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The metric of Theorem 13.8 for a given `D_∞`, with `D_h = 𝖣` almost surely for every noise. -/
theorem exists_limitMetric (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hDinf : IsLocalLimitMetric K ξ Dinf) :
    ∃ D : Distribution d → LSCMetric (Space d), IsLimitMetric K ξ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ p, D (S.h ω) p = S.metD ξ Dinf ω p := by
  obtain ⟨⟨Ψ⟩, -, C₃, -, hC₃⟩ := residual_projection hd K
  obtain ⟨⟨t, ht⟩, h2⟩ := limit_function_of_field hd K hξ hq hDinf C₃
  obtain ⟨Φ₀, e, he⟩ := h2 hC₃ t ht
  obtain ⟨θ, hθ⟩ := exists_isCutoff (d := d)
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  let A : EtaData K := ⟨t, fun n => (toPos (S₀.a ξ (t n)))⁻¹, e, Ψ, θ⟩
  have hA : A.Good ξ Dinf C₃ Φ₀ := ⟨ht, fun S n => by
    change ((toPos (S₀.a ξ (t n)))⁻¹ : PosReal).1 = _
    rw [S.a_eq S₀]
    change ((toPos (S₀.a ξ (t n)) : PosReal) : ℝ)⁻¹ = _
    rw [coe_toPos (S₀.a_pos hξ _)], he, hθ⟩
  exact ⟨A.map ξ, (exists_strongExpMetric hd K hξ hq hDinf A hA).1, (good_fields hd K hξ hq hDinf A hA).2⟩

end S16Red

/-- **Lemma 16.2** (`lem:reduce`), reduction to `𝖣`. -/
theorem reduce_to_metD {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Dinf : Noise d → ExtMetric (Space d)} (hDinf : IsLocalLimitMetric K ξ Dinf) (Pr : Set (ExtMetric (Space d)))
    (hreg : ∀ D ∈ Pr, IsLocallyRegular D) (hinv : ∀ D ∈ Pr, ∀ w : Space d → ℝ, Continuous w → (∀ x, 0 < w x) → weylMet D w ∈ Pr)
    (hD : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, S.metD ξ Dinf ω ∈ Pr)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) :
    ∀ᵐ ω ∂P₁, (X (η ω)).toExtMetric ∈ Pr := by
  obtain ⟨D, hDl, hDh⟩ := S16Red.exists_limitMetric hd hξ hq hDinf
  obtain ⟨c, hc, huniq⟩ := uniqueness hd K hξ hq hX hDl
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨h', f, hh, hlaw, -, he⟩ := (isLGFPlusCont_iff hd S₀ η).1 hη
  have key := ae_mem_of_noise hd (K := K) {η₀ | ∀ f : C(Space d, ℝ), (X (addFun η₀ f)).toExtMetric ∈ Pr} (fun {Ω _ P} S => by
    have := S.isProbabilityMeasure
    have hin : IsLGFPlusCont S.h P := S.isLGFPlusCont_hp .sphere
    filter_upwards [hD S, hDh S, huniq P S.h hin, hX.weyl P S.h hin] with ω h1 h2 h3 h4 f
    have e : (X (S.h ω)).toExtMetric = weylMet (S.metD ξ Dinf ω) fun _ => c := by
      rw [Nor.weylMet_const (hreg _ h1) ⟨c, hc⟩]
      refine ExtMetric.ext fun p => ?_
      rw [smulMet_apply, ← h2 p]
      exact h3 p.1 p.2
    have h5 : (X (S.h ω)).toExtMetric ∈ Pr := e ▸ hinv _ h1 _ continuous_const fun _ => hc
    have hw : Continuous fun x => Real.exp (ξ * f x) := by fun_prop
    have e' : (X (addFun (S.h ω) f)).toExtMetric = weylMet (X (S.h ω)).toExtMetric fun x => Real.exp (ξ * f x) :=
      ExtMetric.ext fun p => (h4 f p.1 p.2).trans ((hreg _ h5).weylMet_apply hw (fun _ => Real.exp_pos _) p).symm
    exact e' ▸ hinv _ h5 _ hw fun _ => Real.exp_pos _) S₀ P₁ h' hh hlaw
  filter_upwards [key] with ω hω
  rw [he ω]
  exact hω (f ω)

end NonposCharge.Proofs
