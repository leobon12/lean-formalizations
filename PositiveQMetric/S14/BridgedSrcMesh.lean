import PositiveQMetric.S14.BridgedSrcF9

/-!
# SV-14.14 on rational annuli of the conditional replicas of a source-model coupling (F2)

`src_replica_fullMixedEventBoundOn` is round 3's `i09_replica_fullMixedEventBound` for the source
model's couplings:
* the white noise of the single-replica space is `srcWc` of the shared retained coordinates
  (`isWhiteNoise_srcWc`), not a Hilbert-basis coordinate white noise;
* separated label independence is required only for rational annuli with dyadic radii
  (INDEP-1's finding F2), through `meshCoreEventBound_of_literal_labels_on` and
  `fullMixedEventBoundOn_of_mesh`;
* the conclusion is SV-14.14's event bound on `RatDyadic` annuli, the form consumed by
  `i09ReplicaDenseInput_src`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The white noise of the single-replica space: `srcWc` of the noise coordinate. -/
def srcW1 (_C : SrcCoupling p ε I2 I8) :
    WhiteNoiseIndex p.d → (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ :=
  fun g ws => srcWc p.d g ws.1

/-- **SV-14.14 on rational annuli of a source-model replica space** from single-replica inputs. -/
theorem src_replica_fullMixedEventBoundOn (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) (K : NoiseKernel p.d)
    (Gm : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → (ℕ → ℝ) → ℝ)
    (hGmc : ∀ z r n w, Continuous fun x => Gm z r n x w)
    (hGmm : ∀ z r n x, Measurable (Gm z r n x))
    (hGma : ∀ z r n x, Gm z r n x =ᵐ[srcNoiseLaw p.d]
      srcWc p.d (KernelBand.wnsPt K (r * rscale n) x))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ5 : τ < 1 / 5)
    (ha : 0 < a) (hdecay : (p.d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hprof : ∀ s r : ℝ, 0 < s → s ≤ r → c s / c r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hns : ∀ q, ∀ᵐ s ∂C.P, (LSCMetric.toFin (i09CloseCode C s)).toExtMetric.Nonsingular q)
    (hsph : CoarseSphereAverageIncrementInput (i09P1 C) (srcW1 C) K (i09h1 C))
    {pm : ℝ} (hpm : 0 < pm) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x ws.1) c z r m b i neg))
    (hmomY : ∀ z r m b i neg, (∫⁻ ws, fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x ws.1) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence (i09P1 C) (fun b => (literalGood (fineEdgeNorm (i09E1 C) ξ
        (fun z r n x ws => Gm z r n x ws.1) c) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence (i09P1 C) (fun b => (niceEvent (literalGood
        (fineEdgeNorm (i09E1 C) ξ (fun z r n x ws => Gm z r n x ws.1) c) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r ℓ v, AEMeasurable (fun ws =>
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x ws.1) r ℓ v) ^ a) (i09P1 C))
    (hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ v, (∫⁻ ws,
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x ws.1) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv)
    (hinv : DInverseCrossingInput (i09P1 C) (i09E1 C) (fun z r ws =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (i09h1 C ws) r (coordEquiv p.d z)))) :
    FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) := by
  classical
  have hne := i09_nonempty_space C
  have hμW : C.P.map C.noiseLim = srcNoiseLaw p.d := C.noiseLim_law
  have hN := C.measurable_noiseLim
  set PR := S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C) with hPR
  -- the measurable selector of good samples
  have hfacts := i09_close_facts H hε C
  let Good : Set (S11NSpace p.d I8.Core (srcModel p ε).J) := {s | I09LimitFacts (i09CloseCode C s)}
  let GM : Set (S11NSpace p.d I8.Core (srcModel p ε).J) := (toMeasurable C.P Goodᶜ)ᶜ
  have hGMm : MeasurableSet GM := (measurableSet_toMeasurable _ _).compl
  have hGMsub : GM ⊆ Good := fun s hs => by
    by_contra h
    exact hs (subset_toMeasurable _ _ h)
  have hGMae : ∀ᵐ s ∂C.P, s ∈ GM := by
    have h0 : C.P Goodᶜ = 0 := ae_iff.mp hfacts
    rw [ae_iff]
    simpa [GM, measure_toMeasurable] using h0
  obtain ⟨s0, hs0⟩ := hGMae.exists
  let sel : S11NSpace p.d I8.Core (srcModel p ε).J → S11NSpace p.d I8.Core (srcModel p ε).J := fun s =>
    if s ∈ GM then s else s0
  have hsel : Measurable sel := Measurable.ite hGMm measurable_id measurable_const
  have hselGM : ∀ s, sel s ∈ GM := fun s => by
    by_cases hs : s ∈ GM
    · simp only [sel, hs, ↓reduceIte]
    · simp only [sel, hs, ↓reduceIte]; exact hs0
  have hselid : ∀ s ∈ GM, sel s = s := fun s hs => by simp only [sel, hs, ↓reduceIte]
  let σ₁ : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J := fun x => (x.1, sel x.2.1)
  let σ₂ : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J := fun x => (x.1, sel x.2.2)
  have hσ₁ : Measurable σ₁ := measurable_fst.prodMk (hsel.comp (measurable_fst.comp measurable_snd))
  have hσ₂ : Measurable σ₂ := measurable_fst.prodMk (hsel.comp (measurable_snd.comp measurable_snd))
  have hae1 : ∀ᵐ x ∂PR, x.2.1 ∈ GM := replica_ae_one C.P hN hGMae
  have hae2 : ∀ᵐ x ∂PR, x.2.2 ∈ GM := replica_ae_two C.P hN hGMae
  have hmap1 : PR.map σ₁ = i09P1 C := by
    rw [Measure.map_congr (g := fun x => (x.1, x.2.1)) (hae1.mono fun x hx => by
      simp only [σ₁, hselid _ hx])]
    exact replica_map_one C.P hN
  have hmap2 : PR.map σ₂ = i09P1 C := by
    rw [Measure.map_congr (g := fun x => (x.1, x.2.2)) (hae2.mono fun x hx => by
      simp only [σ₂, hselid _ hx])]
    exact replica_map_two C.P hN
  have hP1fst : (i09P1 C).map Prod.fst = srcNoiseLaw p.d := by
    unfold i09P1
    rw [Measure.map_map (g := Prod.fst) (f := fun s => (C.noiseLim s, s))
      measurable_fst (by fun_prop), ← hμW]
    rfl
  have hW1 : IsWhiteNoise (i09P1 C) (srcW1 C) :=
    isWhiteNoise_comp_of_map measurable_fst (by rw [hP1fst]; exact isWhiteNoise_srcWc p.d)
  -- the replica objects
  let D : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₁ x)
  let E : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₂ x)
  let WR : WhiteNoiseIndex p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ :=
    fun g x => srcW1 C g (σ₁ x)
  have hWR : IsWhiteNoise PR WR := isWhiteNoise_comp_of_map hσ₁ (by rw [hmap1]; exact hW1)
  let hR : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    Distribution p.d := fun x => i09h1 C (σ₁ x)
  have hhR : Measurable hR :=
    C.toPairing.base.measurable_hlim.comp (hsel.comp (measurable_fst.comp measurable_snd))
  have hsphR : CoarseSphereAverageIncrementInput PR WR K hR :=
    coarseSphere_comp_of_map hσ₁ (by rw [hmap1]; exact hW1) K (by rw [hmap1]; exact hsph)
  let GR : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ :=
    fun z r n x ω => Gm z r n x ω.1
  have hsel1 : Measurable (fun x : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J ×
      S11NSpace p.d I8.Core (srcModel p ε).J) => x.1) := measurable_fst
  have hPRfst : PR.map (fun x => x.1) = srcNoiseLaw p.d :=
    (replica_map_fst C.P hN).trans hμW
  have hGRa : ∀ z r n x, GR z r n x =ᵐ[PR] WR (KernelBand.wnsPt K (r * rscale n) x) := by
    intro z r n x
    have h := hGma z r n x
    rw [← hPRfst] at h
    exact ae_of_ae_map hsel1.aemeasurable h
  have hvalE1 : ∀ ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J,
      Continuous (i09E1 C (ws.1, sel ws.2)).toExtMetric.val := fun ws =>
    continuous_val_toFin _ (hGMsub (hselGM ws.2)).2.1
  have hcont : ∀ z r (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * GR z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val) := by
    intro z r m n ω
    have hv : Continuous (toSpace (cond m (E ω) (D ω)).toExtMetric).val := by
      cases m
      · exact continuous_val_toSpace _ (hvalE1 (ω.1, ω.2.1))
      · exact continuous_val_toSpace _ (hvalE1 (ω.1, ω.2.2))
    exact (Real.continuous_exp.comp ((hGmc z r n ω.1).const_mul ξ).neg).comp hv
  -- SV-14.11–13 transfers
  have hnsR : ∀ q, ∀ᵐ ω ∂PR, (E ω).toExtMetric.Nonsingular q := by
    intro q
    filter_upwards [replica_ae_two C.P hN (hns q), hae2] with x hx h2
    change (LSCMetric.toFin (i09CloseCode C (sel x.2.2))).toExtMetric.Nonsingular q
    rw [hselid _ h2]
    exact hx
  have hYmR : ∀ z r m b i neg, Measurable (fineEdgeNorm E ξ GR c z r m b i neg) :=
    fun z r m b i neg => (hYm z r m b i neg).comp hσ₂
  have hmomYR : ∀ z r m b i neg, (∫⁻ ω, fineEdgeNorm E ξ GR c z r m b i neg ω ^ pm ∂PR) ≤ Cm := by
    intro z r m b i neg
    have h := hmomY z r m b i neg
    rw [← hmap2, lintegral_map ((hYm z r m b i neg).pow_const pm) hσ₂] at h
    exact h
  have hindR : ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence PR (fun b => (literalGood (fineEdgeNorm E ξ GR c) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence PR
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ GR c) T z r) m b)ᶜ) R := by
    intro T z r hA m
    obtain ⟨h1, h2⟩ := hind T z r hA m
    rw [← hmap2] at h1 h2
    have hmG : ∀ m b, MeasurableSet (literalGood (fineEdgeNorm (i09E1 C) ξ
        (fun z r n x ws => Gm z r n x ws.1) c) T z r m b) :=
      fun m b => literalGood_measurable _ T hYm z r m b
    exact ⟨separatedLabelIndependence_comp_of_map hσ₂ (fun b => (hmG m b).compl) h1,
      separatedLabelIndependence_comp_of_map hσ₂
        (fun b => (niceEvent_measurable _ hmG m b).compl) h2⟩
  have hshell : ∀ z r (m : Bool) ℓ v ω,
      fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω) =
        shellCrossOpt (toSpace (i09E1 C (cond m (σ₂ ω) (σ₁ ω))).toExtMetric) ξ
          (fun x => Gm z r (ℓ + 1) x ω.1) r ℓ v := by
    intro z r m ℓ v ω
    rw [fineShellCrossing_eq_opt]
    cases m <;> rfl
  have hYR : ∀ z r (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a) PR := by
    intro z r m ℓ v
    simp_rw [hshell]
    cases m
    · have h := hY z r ℓ v
      rw [← hmap1] at h
      exact h.comp_aemeasurable hσ₁.aemeasurable
    · have h := hY z r ℓ v
      rw [← hmap2] at h
      exact h.comp_aemeasurable hσ₂.aemeasurable
  have hmomR : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a ∂PR) ≤ Cinv := by
    intro z r hr ℓ hℓ m v
    simp_rw [hshell]
    have h := hmom z r hr ℓ hℓ v
    cases m
    · rw [← hmap1, lintegral_map' (by rw [hmap1]; exact hY z r ℓ v) hσ₁.aemeasurable] at h
      exact h
    · rw [← hmap2, lintegral_map' (by rw [hmap2]; exact hY z r ℓ v) hσ₂.aemeasurable] at h
      exact h
  have hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, c (r * rscale (ℓ + 1)) / c (r * rscale (ℓ + 1)) ≤
      Cprof * (c r / c r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)) := by
    intro r hr ℓ
    rw [div_self (hc _ (mul_pos hr (rscale_pos _))).ne', div_self (hc r hr).ne', mul_one]
    exact one_le_mul_of_one_le_of_one_le hCprof
      (Real.one_le_rpow (by norm_num) (by positivity))
  obtain ⟨Cτ, hCτ, hmesh⟩ := meshCoreEventBound_of_literal_labels_on hd RatDyadic PR hWR K hR hhR
    hsphR D E
    hξ hQ hτ ha hdecay hC₀ hCprof c c hc hc hprof hprofR hnsR GR
    (fun z r n ω => hGmc z r n ω.1) (fun z r n x => (hGmm z r n x).comp hsel1) hGRa
    hcont hpm Cm hCm hYmR hmomYR R hindR Cinv hCinv Lm hYR hmomR
  have hinvR : DInverseCrossingInput PR D (fun z r ω =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (hR ω) r (coordEquiv p.d z))) :=
    dInverseCrossingInput_comp_of_map hσ₁ (by rw [hmap1]; exact hinv)
  have hfullR := fullMixedEventBoundOn_of_mesh PR (by omega) RatDyadic D E hCτ hτ5
    (fun r => c r / c r) _ (fun r hr => div_pos (hc r hr) (hc r hr))
    (fun z r ω hr => mul_pos (hc r hr) (Real.exp_pos _)) hmesh hinvR
  -- back to the unregularized replicas, with raw ratio one
  intro ε₁ p₀ hε₁ hp₀
  obtain ⟨Kc, hKc, hev⟩ := hfullR ε₁ p₀ hε₁ hp₀
  refine ⟨Kc, hKc, fun z r hA hr => ?_⟩
  obtain ⟨ev, hevP, hevS⟩ := hev z r hA hr
  have hbad : PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ = 0 := ae_iff.mp (hae1.and hae2)
  refine ⟨ev ∩ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}, ?_, fun x hx => ?_⟩
  · rw [Set.compl_inter]
    calc PR (evᶜ ∪ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ)
        ≤ PR evᶜ + PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ := measure_union_le _ _
      _ = PR evᶜ := by rw [hbad, add_zero]
      _ ≤ _ := hevP
  · have h := hevS x hx.1
    have hD : D x = LSCMetric.toFin (i09CloseCode C x.2.1) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.1)) = _
      rw [hselid _ hx.2.1]
    have hE : E x = LSCMetric.toFin (i09CloseCode C x.2.2) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.2)) = _
      rw [hselid _ hx.2.2]
    rw [hD, hE] at h
    simp only [div_self (hc r hr).ne'] at h
    exact h

/-- **The single-replica inputs of SV-14.11–14 on a source-model coupling** (one sample of the
limit metric with the limiting noise, under `i09P1 C`), with label independence required only on
rational annuli with dyadic radii. Owners: SV-14.10 moments and Theorem 11.1(2) inverse crossings
of the limit metric (PR-SV-10/11), (13.2) and 12.12 (PR-SV-11/12), the coarse-sphere increment
(F-0/E-21), separated label independence of one sample (INDEP-1). -/
structure SrcMeshData (C : SrcCoupling p ε I2 I8) where
  K : NoiseKernel p.d
  Gm : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → (ℕ → ℝ) → ℝ
  hGmc : ∀ z r n w, Continuous fun x => Gm z r n x w
  hGmm : ∀ z r n x, Measurable (Gm z r n x)
  hGma : ∀ z r n x, Gm z r n x =ᵐ[srcNoiseLaw p.d] srcWc p.d (KernelBand.wnsPt K (r * rscale n) x)
  ξ : ℝ
  Q : ℝ
  τ : ℝ
  a : ℝ
  C₀ : ℝ
  Cprof : ℝ
  hξ : 0 < ξ
  hQ : 0 < Q
  hτ : 0 < τ
  hτ5 : τ < 1 / 5
  ha : 0 < a
  hdecay : (p.d : ℝ) - a * τ < 0
  hC₀ : 0 < C₀
  hCprof : 1 ≤ Cprof
  c : ℝ → ℝ
  hc : ∀ r, 0 < r → 0 < c r
  hprof : ∀ s r : ℝ, 0 < s → s ≤ r → c s / c r ≤ C₀ * (s / r) ^ (ξ * Q - 1)
  hns : ∀ q, ∀ᵐ s ∂C.P, (LSCMetric.toFin (i09CloseCode C s)).toExtMetric.Nonsingular q
  hsph : CoarseSphereAverageIncrementInput (i09P1 C) (srcW1 C) K (i09h1 C)
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1 C) ξ
    (fun z r n x ws => Gm z r n x ws.1) c z r m b i neg)
  hmomY : ∀ z r m b i neg, (∫⁻ ws, fineEdgeNorm (i09E1 C) ξ
    (fun z r n x ws => Gm z r n x ws.1) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence (i09P1 C) (fun b => (literalGood (fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x ws.1) c) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence (i09P1 C) (fun b => (niceEvent (literalGood
      (fineEdgeNorm (i09E1 C) ξ (fun z r n x ws => Gm z r n x ws.1) c) T z r) m b)ᶜ) R
  Cinv : ℝ≥0∞
  hCinv : Cinv ≠ ⊤
  Lm : ℕ
  hY : ∀ z r ℓ v, AEMeasurable (fun ws =>
    (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
      (fun x => Gm z r (ℓ + 1) x ws.1) r ℓ v) ^ a) (i09P1 C)
  hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ v, (∫⁻ ws,
    (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
      (fun x => Gm z r (ℓ + 1) x ws.1) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv
  hinv : DInverseCrossingInput (i09P1 C) (i09E1 C) (fun z r ws =>
    c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (i09h1 C ws) r (coordEquiv p.d z)))

theorem SrcMeshData.fullMixed (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) {C : SrcCoupling p ε I2 I8} (M : SrcMeshData C) :
    FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) :=
  src_replica_fullMixedEventBoundOn hd H hε C M.K M.Gm M.hGmc M.hGmm M.hGma M.hξ M.hQ M.hτ M.hτ5
    M.ha M.hdecay M.hC₀ M.hCprof M.c M.hc M.hprof M.hns M.hsph M.hpm M.Cm M.hCm M.hYm M.hmomY M.R
    M.hind M.Cinv M.hCinv M.Lm M.hY M.hmom M.hinv

/-- **`I09SrcReplicaInput`** from XFER-1's bundle and, for every source-model coupling, SV-14.2's
germ bound for the limit metric and the single-replica inputs of SV-14.11–14 (`SrcMeshData`). -/
theorem i09SrcReplicaInput_of_single (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (hin : ∀ (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) (I2 : S11Prop112 p ε)
      (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      S13.SV13_16Input C.P (i09CloseCode C) ∧ Nonempty (SrcMeshData C)) :
    S15.I09SrcReplicaInput p :=
  i09SrcReplicaInput_of_bridged' p H fun ε hε I2 I8 C =>
    ⟨(hin ε hε I2 I8 C).1, (hin ε hε I2 I8 C).2.some.fullMixed p.dimension H hε⟩

/-- **Interface I09** (Proposition 13.10, Theorem 1.2's `enhancedFieldDetermination`) from
XFER-1's bundle, SV-14.2 for the limit metric and the single-replica SV-14.11–14 inputs. -/
theorem i09_holds_src_single (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (hin : ∀ (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) (I2 : S11Prop112 p ε)
      (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      S13.SV13_16Input C.P (i09CloseCode C) ∧ Nonempty (SrcMeshData C)) :
    FieldDeterminationStatement p :=
  S15.i09_holds_src p H (i09SrcReplicaInput_of_single p H hin)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.src_replica_fullMixedEventBoundOn
#print axioms PositiveQMetric.S14.SrcMeshData.fullMixed
#print axioms PositiveQMetric.S14.i09SrcReplicaInput_of_single
#print axioms PositiveQMetric.S14.i09_holds_src_single
