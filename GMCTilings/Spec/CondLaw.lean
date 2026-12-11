import GMCTilings.Spec.GoodNuclei
import GMCTilings.Spec.Anchors
import GMCTilings.Limit.Cox
import GMCTilings.Skorokhod.Transfer

/-!
# Anchor D (`cond_law_annealedWalkLaw`, T1 Lemma 1.S(b)) from `GMCInput` and `MassBoundsInput` (worker GST-SPEC)

The fidelity of the explicit kernels, in integrated form. For a measurable path map `Φ` (the interpolation `interpPath t₀`, or the
step path `stepPath t₀`) and `C = Φ⁻¹ E`:
1. `hVlaw` with `B = univ` gives `P(h ∈ A, Φ(V) ∈ E) = ∫_{h ∈ A} W^{𝒫}(C) dP`;
2. a.s. the configuration is in GST-W5's `Voronoi.goodSet` (`Spec.ae_mem_goodSet`), where `W^{𝒫}` is GST-W5's measurable kernel
   `Voronoi.walkK`;
3. GST-W7's disintegration `IsCoxGiven.lintegral_eq` replaces `𝒫` by an independent `pppLaw (ε⁻¹ M_h)` sample;
4. for a.e. field the Poisson law charges only `goodSet` (`Spec.ae_mem_goodIntensity`), so the inner integral is the mixture
   `(pppLaw (ε⁻¹ M_h)).bind (W^· ∘ Φ⁻¹)` evaluated at `E` (`Measure.bind_apply`, with the a.e.-measurability of the kernel).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

namespace Spec

/-- The core of anchor D, for any measurable path map `Φ`. -/
theorem cond_law_map_of_inputs (hg : GMCInput) (hm : MassBoundsInput) {γ : ℝ} (hγ : InRange d γ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)} (hN : IsCoxGiven h N (poissonIntensity γ ε) P)
    {V : Ω → ℕ → Euc d}
    (hVlaw : ∀ (A : Set (DistRd d)) (B : Set (Config (Euc d))) (C : Set (ℕ → Euc d)),
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      P (h ⁻¹' A ∩ N ⁻¹' B ∩ V ⁻¹' C) = ∫⁻ ω in h ⁻¹' A ∩ N ⁻¹' B, walkTrajLaw (nuclei (N ω)) C ∂P)
    {Y : Type*} [MeasurableSpace Y] {Φ : (ℕ → Euc d) → Y} (hΦ : Measurable Φ)
    {A : Set (DistRd d)} (hA : MeasurableSet A) {E : Set Y} (hE : MeasurableSet E) :
    P (h ⁻¹' A ∩ (fun ω => Φ (V ω)) ⁻¹' E) =
      ∫⁻ ω in h ⁻¹' A, ((pppLaw (poissonIntensity γ ε (h ω))).bind fun N' => (walkTrajLaw (nuclei N')).map Φ) E ∂P := by
  have hd1 : 1 ≤ d := by have := hγ.three_le; omega
  set C : Set (ℕ → Euc d) := Φ ⁻¹' E with hCdef
  have hC : MeasurableSet C := hΦ hE
  have hI : Measurable fun f => (poissonIntensity γ ε f : Measure (Euc d)) :=
    measurable_smul_gmc (hg.measurable_gmc d γ) _
  have hσ : ∀ f, SigmaFinite (poissonIntensity γ ε f : Measure (Euc d)) := fun f => sigmaFinite_smul_gmc γ ε⁻¹ f
  have hker : Measurable fun f => pppLaw (poissonIntensity γ ε f : Measure (Euc d)) := measurable_pppLaw_comp hI hσ
  have hprob : ∀ f, IsProbabilityMeasure (pppLaw (poissonIntensity γ ε f : Measure (Euc d))) := fun f =>
    have := hσ f
    (Poisson.isPoissonLaw_pppLaw _).prob
  have hwK : Measurable (Voronoi.walkK : Config (Euc d) → Measure (ℕ → Euc d)) := Voronoi.measurable_walkK hd1
  have hwKC : Measurable fun N' : Config (Euc d) => Voronoi.walkK N' C := (Measure.measurable_coe hC).comp hwK
  have hhA : MeasurableSet (h ⁻¹' A) := H.measurable hA
  -- 1. the law of the walk given `(h, 𝒫)`
  have h1 : P (h ⁻¹' A ∩ (fun ω => Φ (V ω)) ⁻¹' E) = ∫⁻ ω in h ⁻¹' A, walkTrajLaw (nuclei (N ω)) C ∂P := by
    have := hVlaw A univ C hA MeasurableSet.univ hC
    rw [preimage_univ, inter_univ] at this
    exact this
  -- 2. on `goodSet`, the walk law is the measurable kernel `walkK`
  have h2 : ∫⁻ ω in h ⁻¹' A, walkTrajLaw (nuclei (N ω)) C ∂P = ∫⁻ ω in h ⁻¹' A, Voronoi.walkK (N ω) C ∂P := by
    refine setLIntegral_congr_fun_ae hhA ?_
    filter_upwards [ae_mem_goodSet hg hm hγ H hε hN] with ω hω _
    simp only [Voronoi.walkK, hω, ite_true]
  -- 3. disintegration of the Cox pair
  let g : DistRd d × Config (Euc d) → ℝ≥0∞ := fun p => A.indicator 1 p.1 * Voronoi.walkK p.2 C
  have hgm : Measurable g := ((measurable_one.indicator hA).comp measurable_fst).mul (hwKC.comp measurable_snd)
  have h3 : ∫⁻ ω in h ⁻¹' A, Voronoi.walkK (N ω) C ∂P =
      ∫⁻ ω in h ⁻¹' A, ∫⁻ N', Voronoi.walkK N' C ∂(pppLaw (poissonIntensity γ ε (h ω))) ∂P := by
    have hcox := hN.lintegral_eq H.measurable hker hprob hgm
    rw [← lintegral_indicator hhA, ← lintegral_indicator hhA]
    have eL : ∀ ω, (h ⁻¹' A).indicator (fun ω => Voronoi.walkK (N ω) C) ω = g (h ω, N ω) := by
      intro ω
      by_cases hω : h ω ∈ A <;> simp [g, hω, Set.indicator]
    have eR : ∀ ω, (h ⁻¹' A).indicator (fun ω => ∫⁻ N', Voronoi.walkK N' C ∂(pppLaw (poissonIntensity γ ε (h ω)))) ω =
        ∫⁻ N', g (h ω, N') ∂(pppLaw (poissonIntensity γ ε (h ω))) := by
      intro ω
      by_cases hω : h ω ∈ A <;> simp [g, hω, Set.indicator]
    simp only [eL, eR]
    exact hcox
  -- 4. for a.e. field, the inner integral is the mixture at `E`
  have h4 : ∀ᵐ ω ∂P, ∫⁻ N', Voronoi.walkK N' C ∂(pppLaw (poissonIntensity γ ε (h ω))) =
      ((pppLaw (poissonIntensity γ ε (h ω))).bind fun N' => (walkTrajLaw (nuclei N')).map Φ) E := by
    filter_upwards [ae_mem_goodIntensity hg hm hγ (inv_pos.2 hε) H] with ω hω
    have hG : ∀ᵐ N' ∂(pppLaw (poissonIntensity γ ε (h ω))), N' ∈ Voronoi.goodSet d := by
      have h0 : pppLaw (poissonIntensity γ ε (h ω)) (Voronoi.goodSet d)ᶜ = 0 := hω
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with N' hN'
      simpa using hN'
    have hae : (fun N' => (walkTrajLaw (nuclei N')).map Φ) =ᵐ[pppLaw (poissonIntensity γ ε (h ω))]
        fun N' => (Voronoi.walkK N').map Φ := by
      filter_upwards [hG] with N' hN'
      simp only [Voronoi.walkK, hN', ite_true]
    have hmeas : AEMeasurable (fun N' => (walkTrajLaw (nuclei N')).map Φ) (pppLaw (poissonIntensity γ ε (h ω))) :=
      ⟨_, (Measure.measurable_map Φ hΦ).comp hwK, hae⟩
    rw [Measure.bind_apply hE hmeas]
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with N' hN'
    rw [Measure.map_apply hΦ hE]
    simp only [Voronoi.walkK, hN', ite_true, hCdef]
  rw [h1, h2, h3]
  exact setLIntegral_congr_fun_ae hhA (h4.mono fun ω hω _ => hω)

end Spec

/-- Anchor D (`cond_law_annealedWalkLaw`), from `GMCInput` and `MassBoundsInput`. -/
theorem Spec.cond_law_annealedWalkLaw_of_inputs (hg : GMCInput) (hm : MassBoundsInput) {γ : ℝ} (hγ : InRange d γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)} (hN : IsCoxGiven h N (poissonIntensity γ ε) P)
    {V : Ω → ℕ → Euc d} (_hV : Measurable V)
    (hVlaw : ∀ (A : Set (DistRd d)) (B : Set (Config (Euc d))) (C : Set (ℕ → Euc d)),
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      P (h ⁻¹' A ∩ N ⁻¹' B ∩ V ⁻¹' C) = ∫⁻ ω in h ⁻¹' A ∩ N ⁻¹' B, walkTrajLaw (nuclei (N ω)) C ∂P)
    (t₀ : ℝ≥0) {A : Set (DistRd d)} (hA : MeasurableSet A) :
    (∀ E : Set (PathSpace d), MeasurableSet E → P (h ⁻¹' A ∩ (fun ω => interpPath t₀ (V ω)) ⁻¹' E) =
      ∫⁻ ω in h ⁻¹' A, annealedWalkLaw (poissonIntensity γ ε (h ω)) t₀ E ∂P) ∧
    (∀ E : Set (CadlagPath d), MeasurableSet E → P (h ⁻¹' A ∩ (fun ω => stepPath t₀ (V ω)) ⁻¹' E) =
      ∫⁻ ω in h ⁻¹' A, annealedStepLaw (poissonIntensity γ ε (h ω)) t₀ E ∂P) :=
  ⟨fun _ hE => Spec.cond_law_map_of_inputs hg hm hγ H hε hN hVlaw (measurable_interpPath t₀) hA hE,
    fun _ hE => Spec.cond_law_map_of_inputs hg hm hγ H hε hN hVlaw (CadlagPath.measurable_stepPath t₀) hA hE⟩

end GMCTilings
