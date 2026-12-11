import PositiveQMetric.S14.BridgedSrcSphere
import PositiveQMetric.S14.BridgedSrcGerm

/-!
# PR-SV-14 round 5: `I09SrcReplicaInput` with everything landed plugged in

Round 4's `SrcMeshData C` had 40 fields. Here:

* SV-14.2 for the limit metric is `src_SV13_16` (from `UniformEstimates p`, IF-11's argument on
  the coupling's own raw limit, `BridgedSrcGerm`);
* the kernel is the source kernel and the mesh coarse fields are the canonical continuous
  versions `srcGm` (`BridgedSrcSingle`; only rational annuli are used, `BridgedSrcMeshA`);
* 12.12 nonsingularity is `src_nonsingular` (Fatou from Theorem 11.1(3)'s point moments);
* the coarse-sphere increment for the pinned limiting field is `src_hsph` (`BridgedSrcSphere`).

What remains per coupling is `SrcMeshOpen C`: one profile `c` with (13.2), the SV-14.10 fine
moments and the Theorem 11.1(2) inverse shell moments of the limit metric for that SAME profile,
Theorem 11.1(2)'s `DInverseCrossingInput`, and separated label independence of one sample on
rational annuli.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The canonical mesh coarse fields on the single-replica space (source kernel). -/
def srcGm1 [NeZero p.d] (_C : SrcCoupling p ε I2 I8) :
    (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ :=
  fun z r n x ws => srcGm p.d (srcKernel p.d) z r n x ws.1

/-- **The single-replica inputs that remain open** on a source-model coupling, after round 5.
Owners: PR-SV-10/11 (Theorem 11.1(2)–(3) for the limit metric with one median profile `c`
satisfying (13.2): `c`, `hprof`, `hYm`/`hmomY`, `hY`/`hmom`, `hinv`); INDEP-1 (`hind`). -/
structure SrcMeshOpen [NeZero p.d] (C : SrcCoupling p ε I2 I8) where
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
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1 C) ξ (srcGm1 C) c z r m b i neg)
  hmomY : ∀ z r m b i neg,
    (∫⁻ ws, fineEdgeNorm (i09E1 C) ξ (srcGm1 C) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence (i09P1 C)
      (fun b => (literalGood (fineEdgeNorm (i09E1 C) ξ (srcGm1 C) c) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence (i09P1 C)
      (fun b => (niceEvent (literalGood (fineEdgeNorm (i09E1 C) ξ (srcGm1 C) c) T z r) m b)ᶜ) R
  Cinv : ℝ≥0∞
  hCinv : Cinv ≠ ⊤
  Lm : ℕ
  hY : ∀ z r ℓ v, AEMeasurable (fun ws =>
    (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
      (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v) ^ a) (i09P1 C)
  hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ v, (∫⁻ ws,
    (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
      (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv
  hinv : DInverseCrossingInput (i09P1 C) (i09E1 C) (fun z r ws =>
    c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (i09h1 C ws) r (coordEquiv p.d z)))

/-- SV-14.14 on rational annuli of the replica space from the open single-replica inputs only. -/
theorem SrcMeshOpen.fullMixed (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) {C : SrcCoupling p ε I2 I8} (M : SrcMeshOpen C) :
    FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) :=
  src_replica_fullMixedEventBoundOnA hd H hε C (srcKernel p.d) (srcGm p.d (srcKernel p.d))
    (fun z _ hA n => (srcGm_spec p.d (srcKernel p.d) z (ratDyadic_pos hA) n).1)
    (fun z _ hA n => (srcGm_spec p.d (srcKernel p.d) z (ratDyadic_pos hA) n).2.1)
    (fun z _ hA n => (srcGm_spec p.d (srcKernel p.d) z (ratDyadic_pos hA) n).2.2)
    M.hξ M.hQ M.hτ M.hτ5 M.ha M.hdecay M.hC₀ M.hCprof M.c M.hc M.hprof
    (src_nonsingular H hε C) (src_hsph C) M.hpm M.Cm M.hCm M.hYm M.hmomY M.R M.hind
    M.Cinv M.hCinv M.Lm M.hY M.hmom M.hinv

/-- **`I09SrcReplicaInput`** from XFER-1's bundle, `UniformEstimates p` (I06, for SV-14.2 of the
limit metric) and the open single-replica inputs `SrcMeshOpen` of every source-model coupling. -/
theorem i09SrcReplicaInput_of_open (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (est : UniformEstimates p)
    (hin : ∀ (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) (I2 : S11Prop112 p ε)
      (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8), Nonempty (SrcMeshOpen C)) :
    S15.I09SrcReplicaInput p :=
  i09SrcReplicaInput_of_bridged' p H fun ε hε I2 I8 C =>
    ⟨src_SV13_16 H est hε C, (hin ε hε I2 I8 C).some.fullMixed p.dimension H hε⟩

/-- **Interface I09** (Proposition 13.10, Theorem 1.2's `enhancedFieldDetermination`): round 4's
`i09_holds_src_single` with SV-14.2, the kernel and coarse fields, 12.12 nonsingularity and the
pinned coarse-sphere increment discharged. -/
theorem i09_holds_src_open (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (est : UniformEstimates p)
    (hin : ∀ (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) (I2 : S11Prop112 p ε)
      (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8), Nonempty (SrcMeshOpen C)) :
    FieldDeterminationStatement p :=
  S15.i09_holds_src p H (i09SrcReplicaInput_of_open p H est hin)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.SrcMeshOpen.fullMixed
#print axioms PositiveQMetric.S14.i09SrcReplicaInput_of_open
#print axioms PositiveQMetric.S14.i09_holds_src_open
