import PositiveQMetric.S14.BridgedPairPinFree

/-!
# PR-SV-14 round 6: field 4's realization built on the source model

`PairPinFreeRealization` asks for a white-noise realization of the pre-pinned field together with
continuous versions of the canonical metrics and coarse fields. All of these are constructed here
on F-0's source model `(srcP, srcW, srcH)`:

* `ruleGood D`, `ruleVer D`: the metric `toFin (D (srcField ω))`, replaced off a measurable
  full-measure set of bounded-ball samples by one fixed good sample. So `val` is continuous for
  **every** `ω` (`continuous_val_ruleVer`), and the version is a.s. the metric of the source field.
* `srcPairG`: continuous measurable versions of the coarse point noise at positive scales.
* `PairSrcInputs p D E cD cE`: what is left, the single-space analytic inputs for the
  **pin-free** metrics `e^{ξ h₁(0)}·ruleVer D`, `e^{ξ h₁(0)}·ruleVer E` on `srcP` (profiles with
  (13.2), SV-14.10 moments, separated independence of the pin-free labels, inverse shell moments,
  Theorem 11.1(2)'s `DInverseCrossingInput`).
* `PairSrcInputs.toRealization`: given `XferS11Inputs p` and canonical rules, the realization.
* `asm5_pairMixedBound_of_src`: ASM-5's field 4 from `XferS11Inputs p`, `PairSrcInputs` in both
  orders and ASM-5's field 5.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly Classical

variable {p : Parameters}

/-- The samples where the canonical metric has bounded balls. -/
def ruleGood (D : Rule p) [NeZero p.d] : Set SrcΩ :=
  {ω | MetricBallsBoundedInput (D (srcField p.d ω)).toExtMetric}

/-- A measurable full-measure subset of `ruleGood D` (the complement of a measurable hull of the
bad set). -/
def ruleGoodM (D : Rule p) [NeZero p.d] : Set SrcΩ := (toMeasurable srcP (ruleGood D)ᶜ)ᶜ

theorem ruleGoodM_subset (D : Rule p) [NeZero p.d] : ruleGoodM D ⊆ ruleGood D := by
  intro ω hω
  by_contra h
  exact hω (subset_toMeasurable srcP _ h)

theorem measurableSet_ruleGoodM (D : Rule p) [NeZero p.d] : MeasurableSet (ruleGoodM D) :=
  (measurableSet_toMeasurable _ _).compl

theorem ae_ruleGood (H : XferS11Inputs p) [NeZero p.d] {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ ω ∂srcP, ω ∈ ruleGood D := by
  have h := I13CanonicalBoundedBallsInput_holds H D hD
  have hlaw : srcP.map (srcField p.d) = HigherDimLQGMetric.normLGFLaw p.d := srcField_law p
  rw [← hlaw] at h
  exact ae_of_ae_map (srcField_measurable p.d).aemeasurable h

theorem ae_ruleGoodM (H : XferS11Inputs p) [NeZero p.d] {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ ω ∂srcP, ω ∈ ruleGoodM D := by
  have h0 : srcP (toMeasurable srcP (ruleGood D)ᶜ) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp (ae_ruleGood H hD)
  rw [ae_iff]
  simpa [ruleGoodM] using h0

/-- **The version of a canonical metric on the source model**: `toFin (D (srcField ω))` on
`ruleGoodM D`, and the metric of one fixed sample of `ruleGoodM D` elsewhere. -/
def ruleVer (D : Rule p) [NeZero p.d] (ω : SrcΩ) : LSCMetric (Fin p.d → ℝ) :=
  if ω ∈ ruleGoodM D then LSCMetric.toFin (D (srcField p.d ω))
  else if h : (ruleGoodM D).Nonempty then LSCMetric.toFin (D (srcField p.d h.some))
  else LSCMetric.toFin (D (srcField p.d ω))

theorem ruleVer_ae (H : XferS11Inputs p) [NeZero p.d] {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ ω ∂srcP, ruleVer D ω = LSCMetric.toFin (D (srcField p.d ω)) := by
  filter_upwards [ae_ruleGoodM H hD] with ω hω
  simp [ruleVer, hω]

theorem continuous_val_ruleVer (H : XferS11Inputs p) [NeZero p.d] {D : Rule p}
    (hD : Canonical p D) (ω : SrcΩ) : Continuous (ruleVer D ω).toExtMetric.val := by
  have hne : (ruleGoodM D).Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := (ae_ruleGoodM H hD).exists
    exact ⟨ω₀, hω₀⟩
  by_cases hω : ω ∈ ruleGoodM D
  · rw [show ruleVer D ω = LSCMetric.toFin (D (srcField p.d ω)) by simp [ruleVer, hω]]
    exact continuous_val_toFin _ (ruleGoodM_subset D hω)
  · rw [show ruleVer D ω = LSCMetric.toFin (D (srcField p.d hne.some)) by
      simp [ruleVer, hω, hne]]
    exact continuous_val_toFin _ (ruleGoodM_subset D hne.some_mem)

/-- Continuous measurable versions of the coarse point noise `W(wnsPt K (r 2^{-n}) x)` on the
source model, at positive scales (`0` otherwise). -/
def srcPairG (d : ℕ) [NeZero d] (_z : Fin d → ℝ) (r : ℝ) (n : ℕ) : Space d → SrcΩ → ℝ :=
  if h : 0 < r * rscale n then
    (exists_full_coarse_version (srcW_spec d) (srcKernel d) ⟨r * rscale n, h⟩).choose
  else fun _ _ => 0

theorem srcPairG_spec (d : ℕ) [NeZero d] (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∀ ω, Continuous fun x => srcPairG d z r n x ω) ∧ (∀ x, Measurable (srcPairG d z r n x)) ∧
      ∀ x, srcPairG d z r n x =ᵐ[srcP]
        srcW d (KernelBand.wnsPt (srcKernel d) (r * rscale n) x) := by
  have h : 0 < r * rscale n := mul_pos hr (rscale_pos n)
  simp only [srcPairG, h, ↓reduceDIte]
  exact (exists_full_coarse_version (srcW_spec d) (srcKernel d) ⟨r * rscale n, h⟩).choose_spec

/-- The pin-free version of a canonical metric on the source model: `e^{ξ H₁(0)}·ruleVer D`. -/
def ruleVerPF (D : Rule p) [NeZero p.d] (ω : SrcΩ) : LSCMetric (Fin p.d → ℝ) :=
  (ruleVer D ω).scaleR (pinFactor_pos p (S11.srcH p.d) ω)

/-- **The pin-free version is the metric of the pre-pinned field** (Weyl scaling by the pin):
a.s. `e^{ξ H₁(0)}·D(H − H₁(0)) = D(H)`, for `PreStrong` canonical rules. So `PairSrcInputs` is about
the metrics `D(srcH)`, `E(srcH)` of F-0's pre-pinned field, whose labels against the equally
θ-pinned coarse fields `srcPairG` are functions of the fine field only. -/
theorem ruleVerPF_ae (H : XferS11Inputs p) [NeZero p.d] {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) :
    ∀ᵐ ω ∂srcP, ruleVerPF D ω = LSCMetric.toFin (D (S11.srcH p.d ω)) := by
  have hs := isWholeSpaceLGF_of_smoothPinned_realization (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d)
  have hL := hDpre.length srcP (S11.srcH p.d) hs.isLGFPlusCont
  have hWe := hDpre.weyl srcP (S11.srcH p.d) hs.isLGFPlusCont
  filter_upwards [ruleVer_ae H hD, hL, hWe] with ω hv hl hw
  apply Subtype.ext
  funext q
  set π := HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) 1 0 with hπ
  have h1 := hw (ContinuousMap.const _ (-π)) (coordEquiv p.d q.1) (coordEquiv p.d q.2)
  have h2 := (D (S11.srcH p.d ω)).toExtMetric.weightedDistOn_const univ
    (Real.exp_pos (p.ξ.1 * -π)) ⟨coordEquiv p.d q.1, mem_univ _⟩ ⟨coordEquiv p.d q.2, mem_univ _⟩
  rw [ExtMetric.internal_univ _ hl] at h2
  have hfield : srcField p.d ω =
      HigherDimLQGMetric.addFun (S11.srcH p.d ω) (ContinuousMap.const _ (-π)) := rfl
  have h3 : (ruleVer D ω).1 q = D (S11.srcH p.d ω) (coordEquiv p.d q.1, coordEquiv p.d q.2) *
      ENNReal.ofReal (Real.exp (p.ξ.1 * -π)) := by
    rw [hv, mul_comm]
    show D (srcField p.d ω) (coordEquiv p.d q.1, coordEquiv p.d q.2) = _
    rw [hfield, h1]
    exact h2
  show ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) * (ruleVer D ω).1 q =
    D (S11.srcH p.d ω) (coordEquiv p.d q.1, coordEquiv p.d q.2)
  rw [h3, mul_comm, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, pinFactor, ← hπ,
    ← Real.exp_add, show p.ξ.1 * -π + p.ξ.1 * π = 0 by ring, Real.exp_zero, ENNReal.ofReal_one,
    mul_one]

/-- **The remaining inputs of ASM-5's field 4 for one ordered canonical pair, on the source
model.** SV-14.11–14's single-space inputs for the pin-free metrics `ruleVerPF D`, `ruleVerPF E`
on `srcP`, with the coarse fields `srcPairG` and `ξ = p.ξ`: profiles with (13.2), SV-14.10's
fine-edge moments, separated independence of the pin-free labels, inverse shell moments and
Theorem 11.1(2)'s `DInverseCrossingInput` with the pre-pinned sphere averages. Owners: PR-SV-10
(Theorem 11.1(2)–(3) for canonical rules, scale-uniform, one profile) and INDEP-1 (`hind`). -/
structure PairSrcInputs (p : Parameters) [NeZero p.d] (D E : Rule p) (cD cE : ℝ → ℝ) where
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
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable
    (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE z r m b i neg)
  hmomY : ∀ z r m b i neg, (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE
    z r m b i neg ω ^ pm ∂srcP) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence srcP (fun b => (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r) m b)ᶜ) R
  Cinv : ℝ≥0∞
  hCinv : Cinv ≠ ⊤
  Lm : ℕ
  hY : ∀ z r, RatDyadic z r → ∀ (m : Bool) ℓ v, AEMeasurable (fun ω =>
    (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m (ruleVerPF E ω) (ruleVerPF D ω)).toExtMetric) p.ξ.1
        (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a) srcP
  hmom : ∀ z r, RatDyadic z r → 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
    (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m (ruleVerPF E ω) (ruleVerPF D ω)).toExtMetric) p.ξ.1
        (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a ∂srcP) ≤ Cinv
  hinv : DInverseCrossingInput srcP (ruleVerPF D)
    (fun z r ω => cD r * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r (coordEquiv p.d z)))

/-- The source model realizes `PairPinFreeRealization` once the analytic inputs hold. -/
def PairSrcInputs.toRealization [NeZero p.d] (H : XferS11Inputs p) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) {cD cE : ℝ → ℝ}
    (X : PairSrcInputs p D E cD cE) : PairPinFreeRealization p D E cD cE where
  Ω := SrcΩ
  mΩ := inferInstance
  P := srcP
  prob := inferInstance
  W := srcW p.d
  hW := srcW_spec p.d
  K := srcKernel p.d
  H := S11.srcH p.d
  hH := S11.srcH_measurable p.d
  hp := S11.srcH_pairing p.d
  hlaw := srcField_law p
  D₀ := ruleVer D
  E₀ := ruleVer E
  hver := by
    filter_upwards [ruleVer_ae H hD, ruleVer_ae H hE] with ω h1 h2
    exact ⟨h1, h2⟩
  hvalD := continuous_val_ruleVer H hD
  hvalE := continuous_val_ruleVer H hE
  Q := X.Q
  τ := X.τ
  a := X.a
  C₀ := X.C₀
  Cprof := X.Cprof
  hQ := X.hQ
  hτ := X.hτ
  hτ5 := X.hτ5
  ha := X.ha
  hdecay := X.hdecay
  hC₀ := X.hC₀
  hCprof := X.hCprof
  hprofE := X.hprofE
  hprofR := X.hprofR
  G := srcPairG p.d
  hGc := fun z r hA n => (srcPairG_spec p.d z (ratDyadic_pos hA) n).1
  hGm := fun z r hA n => (srcPairG_spec p.d z (ratDyadic_pos hA) n).2.1
  hGa := fun z r hA n => (srcPairG_spec p.d z (ratDyadic_pos hA) n).2.2
  pm := X.pm
  hpm := X.hpm
  Cm := X.Cm
  hCm := X.hCm
  hYm := X.hYm
  hmomY := X.hmomY
  R := X.R
  hind := X.hind
  Cinv := X.Cinv
  hCinv := X.hCinv
  Lm := X.Lm
  hY := X.hY
  hmom := X.hmom
  hinv := X.hinv

/-- **ASM-5's field 4 from source-model inputs**: `XferS11Inputs p`, the analytic inputs
`PairSrcInputs` in both orders for every canonical `PreStrong` pair, and ASM-5's field 5. -/
theorem asm5_pairMixedBound_of_src (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (hin : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∃ cD cE : ℝ → ℝ, (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
        Nonempty (PairSrcInputs p D E cD cE) ∧ Nonempty (PairSrcInputs p E D cE cD))
    (hloc : S01.ASM5PairMixedLocalityInput p) : S01.ASM5PairMixedBoundInput p := by
  refine asm5_pairMixedBound_of_pinFree p (fun D E hD hDpre hE hEpre => ?_) hloc
  obtain ⟨cD, cE, hcD, hcE, ⟨X⟩, ⟨Y⟩⟩ := hin D E hD hDpre hE hEpre
  exact ⟨cD, cE, hcD, hcE, ⟨X.toRealization H hD hE⟩, ⟨Y.toRealization H hE hD⟩⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.continuous_val_ruleVer
#print axioms PositiveQMetric.S14.ruleVer_ae
#print axioms PositiveQMetric.S14.ruleVerPF_ae
#print axioms PositiveQMetric.S14.PairSrcInputs.toRealization
#print axioms PositiveQMetric.S14.asm5_pairMixedBound_of_src
