import PositiveQMetric.S14.BridgedSrcPinFree
import PositiveQMetric.S14.BridgedNodeNonsingular
import PositiveQMetric.S01.OpenInputs5

/-!
# PR-SV-14 round 6: ASM-5's field 4 (`pairMixedBound`) through pin-free labels

For a canonical pair `(D, E)` the law is `i11Law p`, the pinned field alone: it carries no white
noise. SV-14.11–14 are run on a white-noise realization `(Ω, P, W, H)` of the **pre-pinned** field
`H`, with pinned field `S13.srcField H = H − H₁(0)` of law `i11Law p`, for the pin-free versions
`e^{ξπ}·D(h)`, `e^{ξπ}·E(h)` (ASM-5's A1: labels modulo the shared pin). Back on `i11Law p`:

* `fullMixed_pinFree`: SV-14.11–14 for pin-free metrics on any white-noise space (F-0's (13.7)
  for the pre-pinned field, `meshCoreEventBound_of_literal_labels_onA`,
  `fullMixedEventBoundOn_of_mesh`, `FullMixedEventBoundOn.of_scaleR`);
* `FullMixedEventBoundOn.congr_ae`: versions;
* `fullMixed_law_of_sandwich`: from the realization to `i11Law p`, using E-24's measurable
  sandwich of mixed-success failure (`E24MixedSuccessLocalTestInput`, ASM-5's field 5): the literal
  success event need not be measurable;
* `PairPinFreeRealization`: the named input for one ordered pair;
* `asm5_pairMixedBound_of_pinFree`: ASM-5's field 4 verbatim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

/-- **SV-14.11–14 for the pin-free metrics `lam·D₀`, `lam·E₀` on any white-noise space**, with the
pre-pinned field `H`; the conclusion is for `D₀`, `E₀` themselves. -/
theorem fullMixed_pinFree {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : Ω → Distribution d) (hH : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    (D₀ E₀ : Ω → LSCMetric (Fin d → ℝ)) (lam : Ω → ℝ) (hlam : ∀ ω, 0 < lam ω)
    (hvalD : ∀ ω, Continuous (D₀ ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E₀ ω).toExtMetric.val)
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ5 : τ < 1 / 5)
    (ha : 0 < a) (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, RatDyadic z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, RatDyadic z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, RatDyadic z r → ∀ n x,
      G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    {pm : ℝ} (hpm : 0 < pm) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m b i neg, Measurable
      (fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE z r m b i neg))
    (hmomY : ∀ z r m b i neg, (∫⁻ ω,
      fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE z r m b i neg ω ^ pm ∂P) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence P (fun b => (literalGood
        (fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P (fun b => (niceEvent (literalGood
        (fineEdgeNorm (fun ω => (E₀ ω).scaleR (hlam ω)) ξ G cE) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r, RatDyadic z r → ∀ (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        shellCrossOpt (toSpace (cond m ((E₀ ω).scaleR (hlam ω))
          ((D₀ ω).scaleR (hlam ω))).toExtMetric) ξ (fun x => G z r (ℓ + 1) x ω) r ℓ v) ^ a) P)
    (hmom : ∀ z r, RatDyadic z r → 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        shellCrossOpt (toSpace (cond m ((E₀ ω).scaleR (hlam ω))
          ((D₀ ω).scaleR (hlam ω))).toExtMetric) ξ (fun x => G z r (ℓ + 1) x ω) r ℓ v) ^ a ∂P) ≤
        Cinv)
    (hinv : DInverseCrossingInput P (fun ω => (D₀ ω).scaleR (hlam ω))
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (H ω) r (coordEquiv d z)))) :
    FullMixedEventBoundOn RatDyadic P D₀ E₀ (fun r => cE r / cD r) := by
  have hsph : CoarseSphereAverageIncrementInput P W K H :=
    Bridges.CoarseSphereAverageIncrementInput_holds (by omega) hW K hH hp
  have hcont : ∀ z r, RatDyadic z r → ∀ (m : Bool) n ω,
      Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
        (toSpace (cond m ((E₀ ω).scaleR (hlam ω)) ((D₀ ω).scaleR (hlam ω))).toExtMetric).val) := by
    intro z r hA m n ω
    have hv : Continuous
        (toSpace (cond m ((E₀ ω).scaleR (hlam ω)) ((D₀ ω).scaleR (hlam ω))).toExtMetric).val := by
      cases m
      · show Continuous (toSpace ((D₀ ω).toExtMetric.scaleR (hlam ω))).val
        exact continuous_val_toSpace _
          (ExtMetric.continuous_val_scaleR (D := (D₀ ω).toExtMetric) (hlam ω) (hvalD ω))
      · show Continuous (toSpace ((E₀ ω).toExtMetric.scaleR (hlam ω))).val
        exact continuous_val_toSpace _
          (ExtMetric.continuous_val_scaleR (D := (E₀ ω).toExtMetric) (hlam ω) (hvalE ω))
    exact (Real.continuous_exp.comp ((hGc z r hA n ω).const_mul ξ).neg).comp hv
  have hvalE' : ∀ ω, Continuous ((E₀ ω).scaleR (hlam ω)).toExtMetric.val := fun ω => by
    show Continuous ((E₀ ω).toExtMetric.scaleR (hlam ω)).val
    exact ExtMetric.continuous_val_scaleR (D := (E₀ ω).toExtMetric) (hlam ω) (hvalE ω)
  have hY' : ∀ z r (hA : RatDyadic z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω)) ξ
          (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P := by
    intro z r hA m ℓ v
    simp_rw [fineShellCrossing_eq_opt]
    exact hY z r hA m ℓ v
  have hmom' : ∀ z r (hA : RatDyadic z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω)) ξ
          (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv := by
    intro z r hA hr ℓ hℓ m v
    simp_rw [fineShellCrossing_eq_opt]
    exact hmom z r hA hr ℓ hℓ m v
  obtain ⟨Cτ, hCτ, hmesh⟩ := meshCoreEventBound_of_literal_labels_val hd RatDyadic P hW K H hH hsph
    (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω))
    hξ hQ hτ ha hdecay hC₀ hCprof cD cE hcD hcE hprofE hprofR hvalE' G hGc hGm hGa hcont hpm Cm hCm
    hYm hmomY R hind Cinv hCinv Lm hY' hmom'
  have hfull := fullMixedEventBoundOn_of_mesh P (by omega) RatDyadic
    (fun ω => (D₀ ω).scaleR (hlam ω)) (fun ω => (E₀ ω).scaleR (hlam ω)) hCτ hτ5
    (fun r => cE r / cD r) _ (fun r hr => div_pos (hcE r hr) (hcD r hr))
    (fun z r ω hr => mul_pos (hcD r hr) (Real.exp_pos _)) hmesh hinv
  exact FullMixedEventBoundOn.of_scaleR lam hlam hfull

/-- SV-14.14's event bound only sees the metrics almost surely. -/
theorem FullMixedEventBoundOn.congr_ae {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : (Fin d → ℝ) → ℝ → Prop} {P : Measure Ω} {D E D' E' : Ω → LSCMetric (Fin d → ℝ)}
    {R : ℝ → ℝ} (hDE : ∀ᵐ ω ∂P, D ω = D' ω ∧ E ω = E' ω)
    (h : FullMixedEventBoundOn A P D E R) : FullMixedEventBoundOn A P D' E' R := by
  intro ε p₀ hε hp₀
  obtain ⟨K, hK, hev⟩ := h ε p₀ hε hp₀
  refine ⟨K, hK, fun z r hA hr => ?_⟩
  obtain ⟨ev, hP, hS⟩ := hev z r hA hr
  set N := toMeasurable P {ω | ¬ (D ω = D' ω ∧ E ω = E' ω)}
  have hN : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hDE
  refine ⟨ev ∩ Nᶜ, ?_, fun ω hω => ?_⟩
  · rw [compl_inter, compl_compl]
    calc P (evᶜ ∪ N) ≤ P evᶜ + P N := measure_union_le _ _
      _ = P evᶜ := by rw [hN, add_zero]
      _ ≤ _ := hP
  · have hgood : D ω = D' ω ∧ E ω = E' ω := by
      by_contra hc
      exact hω.2 (subset_toMeasurable _ _ hc)
    rw [← hgood.1, ← hgood.2]
    exact hS ω hω.1

/-- **From a realization to the pinned law**, through E-24's measurable sandwich of mixed-success
failure (`E24MixedSuccessLocalTestInput`): the literal success event need not be measurable. -/
theorem fullMixed_law_of_sandwich {p : Parameters} {D E : Rule p} {a b : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → Distribution p.d}
    (hf : Measurable f) (hlaw : P.map f = i11Law p)
    (hloc : E24MixedSuccessLocalTestInput p D E a b) {R : ℝ → ℝ}
    (h : FullMixedEventBoundOn RatDyadic P (fun ω => LSCMetric.toFin (D (f ω)))
      (fun ω => LSCMetric.toFin (E (f ω))) R) :
    FullMixedEventBoundOn RatDyadic (i11Law p) (fun h => LSCMetric.toFin (D h))
      (fun h => LSCMetric.toFin (E h)) R := by
  intro ε p₀ hε hp₀
  obtain ⟨K, hK, hev⟩ := h (ε / 2) p₀ (half_pos hε) hp₀
  refine ⟨2 * K, by positivity, fun z r hA hr => ?_⟩
  obtain ⟨ev, hP, hS⟩ := hev z r hA hr
  obtain ⟨-, n, hrn⟩ := hA
  have hr' : r = (2⁻¹ : ℝ) ^ n := by rw [hrn, one_div]
  subst hr'
  obtain ⟨F, hFm, h1, h2⟩ := hloc ε (2 * K * R ((2⁻¹ : ℝ) ^ n)) z n
  have hF : MeasurableSet F := restrictionSigma_le_ambient measurable_id _ F hFm
  have hhalf : 2 * K * R ((2⁻¹ : ℝ) ^ n) / 2 = K * R ((2⁻¹ : ℝ) ^ n) := by ring
  rw [hhalf] at h2
  set N₁ := toMeasurable (i11Law p) {h | ¬ (¬ MixedSuccess (LSCMetric.toFin (D h)).toExtMetric
    (LSCMetric.toFin (E h)).toExtMetric ε (2 * K * R ((2⁻¹ : ℝ) ^ n)) 3 z ((2⁻¹ : ℝ) ^ n) → h ∈ F)}
  set N₂ := toMeasurable (i11Law p) {h | ¬ (h ∈ F → ¬ MixedSuccess (LSCMetric.toFin (D h)).toExtMetric
    (LSCMetric.toFin (E h)).toExtMetric (ε / 2) (K * R ((2⁻¹ : ℝ) ^ n)) 3 z ((2⁻¹ : ℝ) ^ n))}
  have hN₁ : i11Law p N₁ = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h1
  have hN₂ : i11Law p N₂ = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h2
  have hN₂m : MeasurableSet N₂ := measurableSet_toMeasurable _ _
  refine ⟨Fᶜ ∩ N₁ᶜ, ?_, fun h hh => ?_⟩
  · rw [compl_inter, compl_compl, compl_compl]
    have hFP : i11Law p F ≤ P evᶜ := by
      rw [← hlaw, Measure.map_apply hf hF]
      calc P (f ⁻¹' F) ≤ P (evᶜ ∪ f ⁻¹' N₂) := by
            refine measure_mono fun ω hω => ?_
            by_cases hω2 : f ω ∈ N₂
            · exact Or.inr hω2
            · refine Or.inl fun hωe => ?_
              have hgood : f ω ∈ F → ¬ MixedSuccess (LSCMetric.toFin (D (f ω))).toExtMetric
                  (LSCMetric.toFin (E (f ω))).toExtMetric (ε / 2) (K * R ((2⁻¹ : ℝ) ^ n)) 3 z
                  ((2⁻¹ : ℝ) ^ n) := by
                by_contra hc
                exact hω2 (subset_toMeasurable _ _ hc)
              exact hgood hω (hS ω hωe)
        _ ≤ P evᶜ + P (f ⁻¹' N₂) := measure_union_le _ _
        _ = P evᶜ := by
            rw [← Measure.map_apply hf hN₂m, hlaw, hN₂, add_zero]
    calc i11Law p (F ∪ N₁) ≤ i11Law p F + i11Law p N₁ := measure_union_le _ _
      _ = i11Law p F := by rw [hN₁, add_zero]
      _ ≤ P evᶜ := hFP
      _ ≤ _ := hP
  · by_contra hc
    have hgood : ¬ MixedSuccess (LSCMetric.toFin (D h)).toExtMetric
        (LSCMetric.toFin (E h)).toExtMetric ε (2 * K * R ((2⁻¹ : ℝ) ^ n)) 3 z ((2⁻¹ : ℝ) ^ n) →
        h ∈ F := by
      by_contra hc'
      exact hh.2 (subset_toMeasurable _ _ hc')
    exact hh.1 (hgood hc)

/-- The pin factor `e^{ξ H₁(0)}` of a pre-pinned field. -/
def pinFactor (p : Parameters) {Ω : Type*} (H : Ω → Distribution p.d) (ω : Ω) : ℝ :=
  Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (H ω) 1 0)

theorem pinFactor_pos (p : Parameters) {Ω : Type*} (H : Ω → Distribution p.d) (ω : Ω) :
    0 < pinFactor p H ω := Real.exp_pos _

/-- **The named input for one ordered canonical pair `(D, E)` with profiles `cD`, `cE`**: a
white-noise realization of the pre-pinned field `H` whose pinned field `H − H₁(0)` has law
`i11Law p`, versions `D₀`, `E₀` of `D(h)`, `E(h)` with continuous `val`, and SV-14.11–14's
single-space inputs for the **pin-free** metrics `e^{ξπ}·D₀`,
`e^{ξπ}·E₀` (`π = H₁(0)`, `ξ = p.ξ`): fine-edge moments (SV-14.10), separated independence of the
pin-free labels (SV-12.16 / INDEP-1), inverse shell moments and Theorem 11.1(2)'s
`DInverseCrossingInput`, all at one pair of profiles with (13.2). Owners: PR-SV-10 (Theorem
11.1(2)–(3) for canonical rules, scale-uniform), INDEP-1 (`hind`). No nonsingularity input: the
menu nodes are nonsingular by the fine-edge moments (`ae_nonsingular_coreMenu_of_fineEdge`). -/
structure PairPinFreeRealization (p : Parameters) [NeZero p.d] (D E : Rule p)
    (cD cE : ℝ → ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  W : WhiteNoiseIndex p.d → Ω → ℝ
  hW : IsWhiteNoise P W
  K : NoiseKernel p.d
  H : Ω → Distribution p.d
  hH : Measurable H
  hp : ∀ φ : Test p.d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))
  hlaw : P.map (S13.srcField H) = i11Law p
  D₀ : Ω → LSCMetric (Fin p.d → ℝ)
  E₀ : Ω → LSCMetric (Fin p.d → ℝ)
  hver : ∀ᵐ ω ∂P, D₀ ω = LSCMetric.toFin (D (S13.srcField H ω)) ∧
    E₀ ω = LSCMetric.toFin (E (S13.srcField H ω))
  hvalD : ∀ ω, Continuous (D₀ ω).toExtMetric.val
  hvalE : ∀ ω, Continuous (E₀ ω).toExtMetric.val
  Q : ℝ
  τ : ℝ
  a : ℝ
  C₀ : ℝ
  Cprof : ℝ
  hQ : 0 < Q
  hτ : 0 < τ
  hτ5 : τ < 1 / 5
  ha : 0 < a
  hdecay : (p.d : ℝ) - a * τ < 0
  hC₀ : 0 < C₀
  hCprof : 1 ≤ Cprof
  hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (p.ξ.1 * Q - 1)
  hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
    Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1))
  G : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → Ω → ℝ
  hGc : ∀ z r, RatDyadic z r → ∀ n ω, Continuous fun x => G z r n x ω
  hGm : ∀ z r, RatDyadic z r → ∀ n x, Measurable (G z r n x)
  hGa : ∀ z r, RatDyadic z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x)
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm
    (fun ω => (E₀ ω).scaleR (pinFactor_pos p H ω)) p.ξ.1 G cE z r m b i neg)
  hmomY : ∀ z r m b i neg, (∫⁻ ω, fineEdgeNorm
    (fun ω => (E₀ ω).scaleR (pinFactor_pos p H ω)) p.ξ.1 G cE z r m b i neg ω ^ pm ∂P) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence P (fun b => (literalGood
      (fineEdgeNorm (fun ω => (E₀ ω).scaleR (pinFactor_pos p H ω)) p.ξ.1 G cE) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence P (fun b => (niceEvent (literalGood
      (fineEdgeNorm (fun ω => (E₀ ω).scaleR (pinFactor_pos p H ω)) p.ξ.1 G cE) T z r) m b)ᶜ) R
  Cinv : ℝ≥0∞
  hCinv : Cinv ≠ ⊤
  Lm : ℕ
  hY : ∀ z r, RatDyadic z r → ∀ (m : Bool) ℓ v, AEMeasurable (fun ω =>
    (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m ((E₀ ω).scaleR (pinFactor_pos p H ω))
        ((D₀ ω).scaleR (pinFactor_pos p H ω))).toExtMetric) p.ξ.1
        (fun x => G z r (ℓ + 1) x ω) r ℓ v) ^ a) P
  hmom : ∀ z r, RatDyadic z r → 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
    (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m ((E₀ ω).scaleR (pinFactor_pos p H ω))
        ((D₀ ω).scaleR (pinFactor_pos p H ω))).toExtMetric) p.ξ.1
        (fun x => G z r (ℓ + 1) x ω) r ℓ v) ^ a ∂P) ≤ Cinv
  hinv : DInverseCrossingInput P (fun ω => (D₀ ω).scaleR (pinFactor_pos p H ω))
    (fun z r ω => cD r * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (H ω) r (coordEquiv p.d z)))

/-- SV-14.14 on the pinned law for one ordered canonical pair, from a pin-free realization and
the locality sandwich. -/
theorem PairPinFreeRealization.fullMixed {p : Parameters} [NeZero p.d] {D E : Rule p}
    {cD cE : ℝ → ℝ} (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (X : PairPinFreeRealization p D E cD cE) {a b : ℝ}
    (hloc : E24MixedSuccessLocalTestInput p D E a b) :
    FullMixedEventBoundOn RatDyadic (i11Law p) (fun h => LSCMetric.toFin (D h))
      (fun h => LSCMetric.toFin (E h)) (fun r => cE r / cD r) := by
  let := X.mΩ
  have := X.prob
  have hf : Measurable (S13.srcField X.H) :=
    HigherDimLQGMetric.Measurable.addConst X.hH
      ((HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp X.hH).neg
  have h0 := fullMixed_pinFree p.dimension X.P X.hW X.K X.H X.hH X.hp X.D₀ X.E₀
    (pinFactor p X.H) (pinFactor_pos p X.H) X.hvalD X.hvalE p.ξ.2 X.hQ X.hτ X.hτ5 X.ha
    X.hdecay X.hC₀ X.hCprof cD cE hcD hcE X.hprofE X.hprofR X.G X.hGc X.hGm X.hGa X.hpm X.Cm
    X.hCm X.hYm X.hmomY X.R X.hind X.Cinv X.hCinv X.Lm X.hY X.hmom X.hinv
  exact fullMixed_law_of_sandwich hf X.hlaw hloc (h0.congr_ae X.hver)

/-- **ASM-5's field 4 (`pairMixedBound : ASM5PairMixedBoundInput p`)**, verbatim, from pin-free
realizations of every canonical `PreStrong` pair (both orders, one pair of profiles) and ASM-5's
field 5 (`pairMixedLocality`, the measurable sandwich of mixed-success failure). -/
theorem asm5_pairMixedBound_of_pinFree (p : Parameters) [NeZero p.d]
    (hin : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∃ cD cE : ℝ → ℝ, (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
        Nonempty (PairPinFreeRealization p D E cD cE) ∧
        Nonempty (PairPinFreeRealization p E D cE cD))
    (hloc : S01.ASM5PairMixedLocalityInput p) : S01.ASM5PairMixedBoundInput p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨cD, cE, hcD, hcE, ⟨X⟩, ⟨Y⟩⟩ := hin D E hD hDpre hE hEpre
  obtain ⟨a, b, -, -, hl1, hl2⟩ := hloc D E hD hDpre hE hEpre
  exact ⟨cD, cE, hcD, hcE, X.fullMixed hcD hcE hl1, Y.fullMixed hcE hcD hl2⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.fullMixed_pinFree
#print axioms PositiveQMetric.S14.fullMixed_law_of_sandwich
#print axioms PositiveQMetric.S14.PairPinFreeRealization.fullMixed
#print axioms PositiveQMetric.S14.asm5_pairMixedBound_of_pinFree
