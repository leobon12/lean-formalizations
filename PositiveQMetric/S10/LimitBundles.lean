import PositiveQMetric.S10.LimitShellMoment
import PositiveQMetric.Bridges.IndepPairMixedLocality

/-!
# PR-SV-10 round 4: PR-SV-14's bundles `SrcMeshPinFree` and `PairSrcInputs` assembled

The analytic fields of both bundles that are Theorem 11.1(1)–(3) for the pin-free limit metric
are now proved (`S10/Limit*.lean`), with ONE tight profile per metric:

* the profile `c`, `hc`, `hprof` (13.2) (`s10l_srcProfile_fields`, `s10l_ruleProfile_*`), and for
  pairs `hprofE`, `hprofR` (`s10l_ruleProfile_rel`, `τ = 1/10`);
* `hinv` (`s10l_srcHinv`, `s10l_pairHinv`);
* `hmom`, the inverse shell moments, for every exponent (`s10l_srcHmom`, `s10l_pairHmom`);
  here `a = 10(d+1)`, `τ = 1/10`, so `d - aτ = -1 < 0`, and `Lm = 0`.

What remains is stated as exact named inputs whose wording is that of the bundle fields:

* `S10lSrcShellMeasInput C` / `S10lRuleShellMeasInput D`: measurability of the shell crossings
  (the bundles' `hY`; random weights, not covered by S17's fixed-weight measurability);
* `S10lSrcFineEdgeInput C c` / `S10lRuleFineEdgeInput D c`: the fine-edge fields `pm`, `Cm`,
  `hYm`, `hmomY` (SV-14.10: upper moments of the limit's INTERNAL distances, Theorem 11.1(2)'s upper
  half for the limit metric; owner PR-SV-10, not reached);
* `S10lSrcIndepInput C c` / `S10lRuleIndepInput D c`: the separated independence `hind`
  (owner INDEP-1).

Results: `s10l_srcMeshPinFree`, `s10l_pairSrcInputs`, and ASM-5's fields 3 and 4 in their frozen
forms (`s10l_asm5_srcReplicaMixedBound`, `s10l_asm5_pairMixedBound`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-! ## The remaining named inputs -/

/-- Measurability of the shell crossings of a source coupling's pin-free metric (the field `hY`
of `SrcMeshPinFree`, before division and powers). -/
def S10lSrcShellMeasInput [NeZero p.d] (C : SrcCoupling p ε I2 I8) : Prop :=
  ∀ (z : Fin p.d → ℝ) (r : ℝ) (ℓ : ℕ) (v : Space p.d), AEMeasurable (fun ws =>
    shellCrossOpt (toSpace (i09E1pf C ws).toExtMetric) p.ξ.1
      (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v) (i09P1 C)

/-- The fine-edge fields `pm`, `Cm`, `hYm`, `hmomY` of `SrcMeshPinFree` for the profile `c`
(SV-14.10, the upper half of Theorem 11.1(2) for the limit metric's internal distances). -/
def S10lSrcFineEdgeInput [NeZero p.d] (C : SrcCoupling p ε I2 I8) (c : ℝ → ℝ) : Prop :=
  ∃ pm : ℝ, 0 < pm ∧ ∃ Cm : ℝ≥0∞, Cm ≠ ⊤ ∧
    (∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c z r m b i neg)) ∧
    ∀ z r m b i neg,
      (∫⁻ ws, fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm

/-- INDEP-1's separated independence (the field `hind` of `SrcMeshPinFree`) for the profile `c`. -/
def S10lSrcIndepInput [NeZero p.d] (C : SrcCoupling p ε I2 I8) (c : ℝ → ℝ) : Prop :=
  ∃ R : ℕ, ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence (i09P1 C)
      (fun b => (literalGood (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence (i09P1 C)
      (fun b => (niceEvent (literalGood (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c) T z r) m b)ᶜ) R

/-- Measurability of the shell crossings of a canonical rule's pin-free metric on `srcP`. -/
def S10lRuleShellMeasInput [NeZero p.d] (D : Rule p) : Prop :=
  ∀ (z : Fin p.d → ℝ) (r : ℝ) (ℓ : ℕ) (v : Space p.d), AEMeasurable (fun ω =>
    shellCrossOpt (toSpace (ruleVerPF D ω).toExtMetric) p.ξ.1
      (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) srcP

/-- The fine-edge fields of `PairSrcInputs` for the second rule `E` with profile `c`. -/
def S10lRuleFineEdgeInput [NeZero p.d] (E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∃ pm : ℝ, 0 < pm ∧ ∃ Cm : ℝ≥0∞, Cm ≠ ⊤ ∧
    (∀ z r m b i neg, Measurable (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) c z r m b i neg)) ∧
    ∀ z r m b i neg,
      (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) c z r m b i neg ω ^ pm ∂srcP) ≤ Cm

/-- INDEP-1's separated independence (the field `hind` of `PairSrcInputs`) for `E`, profile `c`. -/
def S10lRuleIndepInput [NeZero p.d] (E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∃ R : ℕ, ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence srcP (fun b => (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) c) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) c) T z r) m b)ᶜ) R

/-! ## The bundles -/

theorem s10l_constants (d : ℕ) :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 5 ∧ (0 : ℝ) < 10 * ((d : ℝ) + 1) ∧
      (d : ℝ) - 10 * ((d : ℝ) + 1) * (1 / 10) < 0 := by
  refine ⟨by norm_num, by norm_num, by positivity, by linarith⟩

/-- **`SrcMeshPinFree C` for every source coupling**, from XFER-1's bundle, I06's
`UniformEstimates` and the remaining named inputs. -/
theorem s10l_srcMeshPinFree [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8)
    (hshell : S10lSrcShellMeasInput C)
    (hfine : S10lSrcFineEdgeInput C (s10lProfile p (ε ∘ C.φ)))
    (hindep : S10lSrcIndepInput C (s10lProfile p (ε ∘ C.φ))) :
    Nonempty (SrcMeshPinFree C) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨hτ, hτ5, ha, hdecay⟩ := s10l_constants p.d
  obtain ⟨hc, C₀, hC₀, hprof⟩ := s10l_srcProfile_fields est hε C.φ C.mono
  obtain ⟨pm, hpm, Cm, hCm, hYm, hmomY⟩ := hfine
  obtain ⟨R, hind⟩ := hindep
  obtain ⟨Cinv, hCinv, hmom⟩ := s10l_srcHmom hd H est hε C ha
  exact ⟨{ Q := Q p, τ := 1 / 10, a := 10 * ((p.d : ℝ) + 1), C₀ := C₀, Cprof := 1
           hQ := H.hQ, hτ := hτ, hτ5 := hτ5, ha := ha, hdecay := hdecay, hC₀ := hC₀
           hCprof := le_rfl, c := s10lProfile p (ε ∘ C.φ), hc := hc, hprof := hprof
           pm := pm, hpm := hpm, Cm := Cm, hCm := hCm, hYm := hYm, hmomY := hmomY
           R := R, hind := hind, Cinv := Cinv, hCinv := hCinv, Lm := 0
           hY := fun z r ℓ v => (((aemeasurable_const (b := (ENNReal.ofReal _))).div
             (hshell z r ℓ v)).pow_const _)
           hmom := fun z r hr ℓ _ v => hmom z r hr ℓ v
           hinv := s10l_srcHinv hd H est hε C }⟩

/-- **ASM-5's field 3 (`srcReplicaMixedBound`) in its frozen form**, through
`asm5_srcReplicaMixedBound_of_pinFree`: only the named inputs remain. -/
theorem s10l_asm5_srcReplicaMixedBound (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p)
    (hin : ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
      (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      S10lSrcShellMeasInput C ∧ S10lSrcFineEdgeInput C (s10lProfile p (ε ∘ C.φ)) ∧
        S10lSrcIndepInput C (s10lProfile p (ε ∘ C.φ))) :
    ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
      (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      FullMixedEventBoundOn RatDyadic
        (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) :=
  asm5_srcReplicaMixedBound_of_pinFree p H fun ε hε I2 I8 C =>
    let h := hin ε hε I2 I8 C
    s10l_srcMeshPinFree H est hε C h.1 h.2.1 h.2.2

/-- **`PairSrcInputs p D E cD cE` with the tight profiles of two canonical rules**, from XFER-1's
bundle, I06's `UniformEstimates` and the remaining named inputs. -/
theorem s10l_pairSrcInputs [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E)
    (hshD : S10lRuleShellMeasInput D) (hshE : S10lRuleShellMeasInput E)
    (hfine : S10lRuleFineEdgeInput E (s10lRuleProfile p E))
    (hindep : S10lRuleIndepInput E (s10lRuleProfile p E)) :
    Nonempty (PairSrcInputs p D E (s10lRuleProfile p D) (s10lRuleProfile p E)) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨hτ, hτ5, ha, hdecay⟩ := s10l_constants p.d
  obtain ⟨C₀, hC₀, hprofE⟩ := s10l_ruleProfile_ratio est hE
  obtain ⟨Cprof, hCprof, hprofR⟩ := s10l_ruleProfile_rel est hD hE hτ
  obtain ⟨pm, hpm, Cm, hCm, hYm, hmomY⟩ := hfine
  obtain ⟨R, hind⟩ := hindep
  obtain ⟨Cinv, hCinv, hmom⟩ := s10l_pairHmom hd H est hD hE ha
  exact ⟨{ Q := Q p, τ := 1 / 10, a := 10 * ((p.d : ℝ) + 1), C₀ := C₀, Cprof := Cprof
           hQ := H.hQ, hτ := hτ, hτ5 := hτ5, ha := ha, hdecay := hdecay, hC₀ := hC₀
           hCprof := hCprof, hprofE := hprofE, hprofR := hprofR
           pm := pm, hpm := hpm, Cm := Cm, hCm := hCm, hYm := hYm, hmomY := hmomY
           R := R, hind := hind, Cinv := Cinv, hCinv := hCinv, Lm := 0
           hY := fun z r _ m ℓ v => by
             cases m
             · exact ((aemeasurable_const (b := (ENNReal.ofReal _))).div (hshD z r ℓ v)).pow_const _
             · exact ((aemeasurable_const (b := (ENNReal.ofReal _))).div (hshE z r ℓ v)).pow_const _
           hmom := fun z r _ hr ℓ _ m v => hmom z r hr ℓ m v
           hinv := s10l_pairHinv hd H est hD }⟩

/-- **ASM-5's field 4 (`pairMixedBound`) in its frozen form**, through
`asm5_pairMixedBound_of_src` (field 5 from XFER-1's bundle, `asm5_pairMixedLocality_of_xfer`):
for every canonical `PreStrong` rule, only the named inputs remain. -/
theorem s10l_asm5_pairMixedBound (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (est : UniformEstimates p)
    (hin : ∀ D : Rule p, Canonical p D → PreStrong p D →
      S10lRuleShellMeasInput D ∧ S10lRuleFineEdgeInput D (s10lRuleProfile p D) ∧
        S10lRuleIndepInput D (s10lRuleProfile p D)) :
    S01.ASM5PairMixedBoundInput p := by
  refine asm5_pairMixedBound_of_src p H (fun D E hD hDpre hE hEpre => ?_)
    (asm5_pairMixedLocality_of_xfer p H)
  obtain ⟨hshD, hfD, hiD⟩ := hin D hD hDpre
  obtain ⟨hshE, hfE, hiE⟩ := hin E hE hEpre
  exact ⟨s10lRuleProfile p D, s10lRuleProfile p E, s10l_ruleProfile_pos est hD,
    s10l_ruleProfile_pos est hE, s10l_pairSrcInputs H est hD hE hshD hshE hfE hiE,
    s10l_pairSrcInputs H est hE hD hshE hshD hfD hiD⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_srcMeshPinFree
#print axioms PositiveQMetric.S14.s10l_asm5_srcReplicaMixedBound
#print axioms PositiveQMetric.S14.s10l_pairSrcInputs
#print axioms PositiveQMetric.S14.s10l_asm5_pairMixedBound
