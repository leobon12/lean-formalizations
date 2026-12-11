import PositiveQMetric.S14.BridgedScale
import PositiveQMetric.S14.BridgedSrcFinal
import PositiveQMetric.Bridges.F0.S14

/-!
# PR-SV-14 round 6: ASM-5's field 3 (`srcReplicaMixedBound`) through pin-free labels

ASM-5's finding A1 (PR-SV-14's F13): every fine-edge label of the pinned limit metric carries the
shared pin factor `e^{-ξπ}`, `π = H₁(0)`, so `SrcMeshOpen.hind` (exact separated independence) fails.
Repair: run SV-14.11–14 on the replica space for the **pin-free** metrics `e^{ξπ}·D`, `e^{ξπ}·E`
(both replicas share the noise, hence the pin), whose labels are the pin-free factors `F_b`, with
the **pre-pinned** field `H` (`srcHc`, realized from the retained noise coordinates). SV-14.14's
mixed success is invariant under the common factor (`FullMixedEventBoundOn.of_scaleR`).

* `srcHc`, `srcPinN`, `pinScale`: the pre-pinned field of the noise coordinates, its pin and `e^{ξπ}`;
* `i09E1pf`: the pin-free single-sample metric `e^{ξπ}·E₁`; `i09H1`: the pre-pinned field;
* `SrcMeshPinFree C`: the single-sample inputs for the pin-free metric (no `hns`, no `hsph`, no
  coarse fields: those are discharged — 12.12 by `src_nonsingular`, (13.7) by F-0's pre-pinned
  `CoarseSphereAverageIncrementInput_holds` directly, the coarse fields by `srcGm`);
* `src_replica_fullMixedPinFree`: SV-14.14 for the replicas from `SrcMeshPinFree C`;
* `asm5_srcReplicaMixedBound_of_pinFree`: ASM-5's field 3 verbatim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

section Field

variable (d : ℕ) [NeZero d]

/-- The pre-pinned field realized from the retained noise coordinates (smooth pinned realization
of the coordinate white noise `srcWc`, source kernel). -/
def srcHc : (ℕ → ℝ) → Distribution d :=
  (exists_smoothPinned_realization (isWhiteNoise_srcWc d) (srcKernel d)).choose

theorem measurable_srcHc : Measurable (srcHc d) :=
  (exists_smoothPinned_realization (isWhiteNoise_srcWc d) (srcKernel d)).choose_spec.1

theorem srcHc_pairing (φ : Test d) :
    (fun w => srcHc d w φ) =ᵐ[srcNoiseLaw d]
      srcWc d (testNoiseVector (srcKernel d) (smoothPinnedTest φ)) :=
  (exists_smoothPinned_realization (isWhiteNoise_srcWc d) (srcKernel d)).choose_spec.2 φ

/-- Its pin `H₁(0)`. -/
def srcPinN (w : ℕ → ℝ) : ℝ := HigherDimLQGMetric.sphereAvg (srcHc d w) 1 0

theorem measurable_srcPinN : Measurable (srcPinN d) :=
  (HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (measurable_srcHc d)

end Field

/-- The Weyl factor `e^{ξπ}` of the pin. -/
def pinScale (p : Parameters) [NeZero p.d] (w : ℕ → ℝ) : ℝ := Real.exp (p.ξ.1 * srcPinN p.d w)

theorem pinScale_pos (p : Parameters) [NeZero p.d] (w : ℕ → ℝ) : 0 < pinScale p w :=
  Real.exp_pos _

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The pin-free single-sample metric `e^{ξπ}·E₁` (π the pin of the sample's noise). -/
def i09E1pf [NeZero p.d] (C : SrcCoupling p ε I2 I8)
    (ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J) : LSCMetric (Fin p.d → ℝ) :=
  (i09E1 C ws).scaleR (pinScale_pos p ws.1)

/-- The pre-pinned field of a sample (a function of its noise coordinate). -/
def i09H1 [NeZero p.d] (_C : SrcCoupling p ε I2 I8)
    (ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J) : Distribution p.d :=
  srcHc p.d ws.1

/-- **The single-sample inputs of SV-14.11–14 for the pin-free metric** `e^{ξπ}·E₁` under the
single-replica law `i09P1 C`, with the canonical coarse fields `srcGm1 C` and `ξ = p.ξ`.
The labels `fineEdgeNorm (i09E1pf C) …` are the pin-free factors `F_b` of ASM-5's A1, so the
separated independence `hind` is the one the paper uses. Owners: PR-SV-10 (Theorem 11.1(2)–(3)
for the limit metric, scale-uniform, one profile `c` with (13.2): `c`, `hprof`, `hYm`/`hmomY`,
`hY`/`hmom`, `hinv`), INDEP-1 (`hind`). -/
structure SrcMeshPinFree [NeZero p.d] (C : SrcCoupling p ε I2 I8) where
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
  c : ℝ → ℝ
  hc : ∀ r, 0 < r → 0 < c r
  hprof : ∀ s r : ℝ, 0 < s → s ≤ r → c s / c r ≤ C₀ * (s / r) ^ (p.ξ.1 * Q - 1)
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c z r m b i neg)
  hmomY : ∀ z r m b i neg,
    (∫⁻ ws, fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence (i09P1 C)
      (fun b => (literalGood (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence (i09P1 C)
      (fun b => (niceEvent (literalGood (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c) T z r) m b)ᶜ) R
  Cinv : ℝ≥0∞
  hCinv : Cinv ≠ ⊤
  Lm : ℕ
  hY : ∀ z r ℓ v, AEMeasurable (fun ws =>
    (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1pf C ws).toExtMetric)
      p.ξ.1 (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v) ^ a) (i09P1 C)
  hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ v, (∫⁻ ws,
    (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1pf C ws).toExtMetric)
      p.ξ.1 (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv
  hinv : DInverseCrossingInput (i09P1 C) (i09E1pf C) (fun z r ws =>
    c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (i09H1 C ws) r (coordEquiv p.d z)))

/-- **SV-14.14 for the two conditional replicas, with raw ratio one, from the pin-free
single-sample inputs.** -/
theorem src_replica_fullMixedPinFree (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) (M : SrcMeshPinFree C) :
    FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) := by
  classical
  obtain ⟨Q, τ, a, C₀, Cprof, hQ, hτ, hτ5, ha, hdecay, hC₀, hCprof, c, hc, hprof, pm, hpm, Cm, hCm,
    hYm, hmomY, R, hind, Cinv, hCinv, Lm, hY, hmom, hinv⟩ := M
  have hne := i09_nonempty_space C
  have hμW : C.P.map C.noiseLim = srcNoiseLaw p.d := C.noiseLim_law
  have hN := C.measurable_noiseLim
  set PR := S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C) with hPR
  -- the measurable selector of good samples
  have hfacts := i09_close_facts H hε C
  have hns := src_nonsingular H hε C
  set ξ : ℝ := p.ξ.1 with hξdef
  have hξ : 0 < ξ := p.ξ.2
  set K : NoiseKernel p.d := srcKernel p.d with hKdef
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
  let lam : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ := fun x => pinScale p x.1
  have hlam : ∀ x, 0 < lam x := fun x => pinScale_pos p x.1
  let D0 : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₁ x)
  let E0 : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₂ x)
  let D : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => (D0 x).scaleR (hlam x)
  let E : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => (E0 x).scaleR (hlam x)
  let WR : WhiteNoiseIndex p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ :=
    fun g x => srcW1 C g (σ₁ x)
  have hWR : IsWhiteNoise PR WR := isWhiteNoise_comp_of_map hσ₁ (by rw [hmap1]; exact hW1)
  let hR : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    Distribution p.d := fun x => srcHc p.d x.1
  have hhR : Measurable hR := (measurable_srcHc p.d).comp measurable_fst
  have hPRfst0 : PR.map (fun x => x.1) = srcNoiseLaw p.d :=
    (replica_map_fst C.P hN).trans hμW
  have hpR : ∀ φ : Test p.d, (fun x => hR x φ) =ᵐ[PR]
      WR (testNoiseVector K (smoothPinnedTest φ)) := by
    intro φ
    have h := srcHc_pairing p.d φ
    rw [← hPRfst0] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hsphR : CoarseSphereAverageIncrementInput PR WR K hR :=
    Bridges.CoarseSphereAverageIncrementInput_holds (by omega) hWR K hhR hpR
  let GR : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ :=
    fun z r n x ω => srcGm p.d K z r n x ω.1
  have hsel1 : Measurable (fun x : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J ×
      S11NSpace p.d I8.Core (srcModel p ε).J) => x.1) := measurable_fst
  have hPRfst : PR.map (fun x => x.1) = srcNoiseLaw p.d :=
    (replica_map_fst C.P hN).trans hμW
  have hGRa : ∀ z r, RatDyadic z r → ∀ n x,
      GR z r n x =ᵐ[PR] WR (KernelBand.wnsPt K (r * rscale n) x) := by
    intro z r hA n x
    have h := (srcGm_spec p.d K z (ratDyadic_pos hA) n).2.2 x
    rw [← hPRfst] at h
    exact ae_of_ae_map hsel1.aemeasurable h
  have hvalE1 : ∀ ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J,
      Continuous (i09E1 C (ws.1, sel ws.2)).toExtMetric.val := fun ws =>
    continuous_val_toFin _ (hGMsub (hselGM ws.2)).2.1
  have hcont : ∀ z r, RatDyadic z r → ∀ (m : Bool) n ω,
      Continuous ((fun x => Real.exp (-(ξ * GR z r n x ω))) ∘
        (toSpace (cond m (E ω) (D ω)).toExtMetric).val) := by
    intro z r hA m n ω
    have hv : Continuous (toSpace (cond m (E ω) (D ω)).toExtMetric).val := by
      cases m
      · show Continuous (toSpace ((D0 ω).toExtMetric.scaleR (hlam ω))).val
        exact continuous_val_toSpace _
          (ExtMetric.continuous_val_scaleR (D := (D0 ω).toExtMetric) (hlam ω) (hvalE1 (ω.1, ω.2.1)))
      · show Continuous (toSpace ((E0 ω).toExtMetric.scaleR (hlam ω))).val
        exact continuous_val_toSpace _
          (ExtMetric.continuous_val_scaleR (D := (E0 ω).toExtMetric) (hlam ω) (hvalE1 (ω.1, ω.2.2)))
    exact (Real.continuous_exp.comp
      (((srcGm_spec p.d K z (ratDyadic_pos hA) n).1 ω.1).const_mul ξ).neg).comp hv
  -- SV-14.11–13 transfers
  have hnsR : ∀ q, ∀ᵐ ω ∂PR, (E ω).toExtMetric.Nonsingular q := by
    intro q
    filter_upwards [replica_ae_two C.P hN (hns q), hae2] with x hx h2
    change ((LSCMetric.toFin (i09CloseCode C (sel x.2.2))).toExtMetric.scaleR (hlam x)).Nonsingular q
    rw [hselid _ h2]
    exact ExtMetric.nonsingular_scaleR (hlam x) hx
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
    have hmG : ∀ m b, MeasurableSet (literalGood (fineEdgeNorm (i09E1pf C) ξ
        (srcGm1 C) c) T z r m b) :=
      fun m b => literalGood_measurable _ T hYm z r m b
    exact ⟨separatedLabelIndependence_comp_of_map hσ₂ (fun b => (hmG m b).compl) h1,
      separatedLabelIndependence_comp_of_map hσ₂
        (fun b => (niceEvent_measurable _ hmG m b).compl) h2⟩
  have hshell : ∀ z r (hA : RatDyadic z r) (m : Bool) ℓ v ω,
      fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω) =
        shellCrossOpt (toSpace (i09E1pf C (cond m (σ₂ ω) (σ₁ ω))).toExtMetric) ξ
          (fun x => srcGm p.d K z r (ℓ + 1) x ω.1) r ℓ v := by
    intro z r hA m ℓ v ω
    rw [fineShellCrossing_eq_opt]
    cases m <;> rfl
  have hYR : ∀ z r (hA : RatDyadic z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) PR := by
    intro z r hA m ℓ v
    simp_rw [hshell z r hA]
    cases m
    · have h := hY z r ℓ v
      rw [← hmap1] at h
      exact h.comp_aemeasurable hσ₁.aemeasurable
    · have h := hY z r ℓ v
      rw [← hmap2] at h
      exact h.comp_aemeasurable hσ₂.aemeasurable
  have hmomR : ∀ z r (hA : RatDyadic z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂PR) ≤ Cinv := by
    intro z r hA hr ℓ hℓ m v
    simp_rw [hshell z r hA]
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
  obtain ⟨Cτ, hCτ, hmesh⟩ := meshCoreEventBound_of_literal_labels_onA hd RatDyadic PR hWR K hR hhR
    hsphR D E
    hξ hQ hτ ha hdecay hC₀ hCprof c c hc hc hprof hprofR hnsR GR
    (fun z r hA n ω => (srcGm_spec p.d K z (ratDyadic_pos hA) n).1 ω.1)
    (fun z r hA n x => ((srcGm_spec p.d K z (ratDyadic_pos hA) n).2.1 x).comp hsel1) hGRa
    hcont hpm Cm hCm hYmR hmomYR R hindR Cinv hCinv Lm hYR hmomR
  have hinvR : DInverseCrossingInput PR D (fun z r ω =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (hR ω) r (coordEquiv p.d z))) :=
    dInverseCrossingInput_comp_of_map hσ₁ (D := i09E1pf C) (sD := fun z r ws =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (i09H1 C ws) r (coordEquiv p.d z)))
      (by rw [hmap1]; exact hinv)
  have hfullR := fullMixedEventBoundOn_of_mesh PR (by omega) RatDyadic D E hCτ hτ5
    (fun r => c r / c r) _ (fun r hr => div_pos (hc r hr) (hc r hr))
    (fun z r ω hr => mul_pos (hc r hr) (Real.exp_pos _)) hmesh hinvR
  have hfull0 : FullMixedEventBoundOn RatDyadic PR D0 E0 (fun r => c r / c r) :=
    FullMixedEventBoundOn.of_scaleR lam hlam hfullR
  -- back to the unregularized replicas, with raw ratio one
  intro ε₁ p₀ hε₁ hp₀
  obtain ⟨Kc, hKc, hev⟩ := hfull0 ε₁ p₀ hε₁ hp₀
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
    have hD : D0 x = LSCMetric.toFin (i09CloseCode C x.2.1) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.1)) = _
      rw [hselid _ hx.2.1]
    have hE : E0 x = LSCMetric.toFin (i09CloseCode C x.2.2) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.2)) = _
      rw [hselid _ hx.2.2]
    rw [hD, hE] at h
    simp only [div_self (hc r hr).ne'] at h
    exact h


/-- **ASM-5's field 3 (`srcReplicaMixedBound`)**, verbatim, from XFER-1's bundle and the pin-free
single-sample inputs on every source coupling. -/
theorem asm5_srcReplicaMixedBound_of_pinFree (p : Parameters) (H : XferS11Inputs p)
    (hin : ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
      (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      Nonempty (SrcMeshPinFree C)) :
    ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
      (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      FullMixedEventBoundOn RatDyadic
        (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) :=
  fun ε hε I2 I8 C => src_replica_fullMixedPinFree p.dimension H hε C (hin ε hε I2 I8 C).some

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.src_replica_fullMixedPinFree
#print axioms PositiveQMetric.S14.asm5_srcReplicaMixedBound_of_pinFree
