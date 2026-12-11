import PositiveQMetric.S18.O1LimClosure
import PositiveQMetric.S09.R7FieldOneT12
import PositiveQMetric.S09.R7FieldOneT12Three
import PositiveQMetric.S09.R7FieldOne
import PositiveQMetric.S10.LimitStdCore
import PositiveQMetric.A112.S14.BridgedSrcF9
import PositiveQMetric.A112.S14.BridgedSrcGerm
import PositiveQMetric.S01.Asm6S10LimitSrcPinFreeG
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.S11.FieldPairingsAssembly

/-!
# O1-Lim, part 3: N4.3 from `0 < Q p` alone (QAUDIT-9 §N; ruling Q72)

`o1lim_closure` is §N's N4.3 **exactly as typed**. Its inputs are the landed proofs of the §§8–12 statements, as in
`S01.asm7_theorem_1_2_of_rows` (`S01/OpenInputs7.lean`):

* `S01.s09_xferS11InputsA_holds` (XFER-1's bundle `XferS11InputsA`, from `0 < Q p`, `UniformEstimates`
  (`s09_uniformEstimates_holds`) and the pinned core (`S01.s09_pinnedCore_holds`, via
  `S11.s10f_stdCappedInput_of_pinnedCore`));
* I08 `SubsequenceCompactness` (`S11.s11_subsequenceCompactnessA`), I09 `FieldDeterminationStatement`
  (`S14.i09_holds_src_bridged'A`), I10 `ReconstructionStatement` (`Interfaces.xfer_i10_holdsA`).

None of these uses Lemma 13.28 or Proposition 13.31 (they are §§8–13.10 and SV-12/13.35's reconstruction), so there
is no cycle with the O1 chain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces S11

/-- The inputs of `o1lim_closure_of`, all landed, from `0 < Q p`. -/
theorem o1lim_inputs_holds (p : Parameters) (hQ : 0 < Q p) :
    S11NormalizerRatioLFPP p ∧ S11InverseCrossingLFPP p ∧ S11PointMomentLFPP p ∧
      (∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε)) ∧
      (∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) ∧
      SubsequenceCompactness p ∧ FieldDeterminationStatement p ∧ ReconstructionStatement p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  have xfer : XferS11InputsA p := S01.s09_xferS11InputsA_holds p hQ
    (S11.s10f_stdCappedInput_of_pinnedCore p est (S01.s09_pinnedCore_holds p hQ))
  have compactness : SubsequenceCompactness p :=
    S11.s11_subsequenceCompactnessA xfer.hQ xfer.I1 xfer.I2c
      (S11.pointMoment_of_internal xfer.I3) (fun ε hε => (xfer.I2 ε hε).some)
      (fun ε hε => (xfer.I8 ε hε).some)
  have determination : FieldDeterminationStatement p :=
    S14.i09_holds_src_bridged'A p xfer fun ε hε I2 I8 C =>
      ⟨S14.src_SV13_16A xfer est hε C,
        S14.s10l_asm5_srcReplicaMixedBoundG_fullA6 p xfer est ε hε I2 I8 C⟩
  have reconstruction : ReconstructionStatement p :=
    Interfaces.xfer_i10_holdsA xfer determination
  exact ⟨xfer.I1, xfer.I2c, S11.pointMoment_of_internal xfer.I3, xfer.I2, xfer.I8, compactness,
    determination, reconstruction⟩

/-- **N4.3 — Proposition 13.11's cross-level closure on ONE field** (QAUDIT-9 §N, exactly as typed there).
A sequence of canonical `PreStrong` rules has a subsequence converging, for almost every field, in epigraph and at all
rational pairs, to a canonical `PreStrong` rule. No Skorokhod. -/
theorem o1lim_closure (p : Parameters) (hQ : 0 < Q p) (Ek : ℕ → Rule p)
    (hEk : ∀ k, Canonical p (Ek k) ∧ PreStrong p (Ek k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Einf : Rule p, Canonical p Einf ∧ PreStrong p Einf ∧
      ∀ᵐ h ∂i11Law p,
        Tendsto (fun k => epi (Ek (φ k) h)) atTop (𝓝 (epi (Einf h))) ∧
        ∀ q q' : Fin p.d → ℚ, Tendsto (fun k => Ek (φ k) h (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))
          atTop (𝓝 (Einf h (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))) := by
  obtain ⟨I1, I2c, I3, hI2, hI8, hcomp, hdet, hrec⟩ := o1lim_inputs_holds p hQ
  exact o1lim_closure_of' hQ I1 I2c I3 hI2 hI8 hcomp hdet hrec Ek fun k => (hEk k).1

/-- N4.3 in code form (used by N4.4): convergence of `o1limCode`. -/
theorem o1lim_closure_code (p : Parameters) (hQ : 0 < Q p) (Ek : ℕ → Rule p)
    (hEk : ∀ k, Canonical p (Ek k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Einf : Rule p, Canonical p Einf ∧ PreStrong p Einf ∧
      ∀ᵐ h ∂i11Law p, Tendsto (fun k => o1limCode (Ek (φ k) h)) atTop (𝓝 (o1limCode (Einf h))) := by
  obtain ⟨I1, I2c, I3, hI2, hI8, hcomp, hdet, hrec⟩ := o1lim_inputs_holds p hQ
  exact o1lim_closure_of hQ I1 I2c I3 hI2 hI8 hcomp hdet hrec Ek hEk

end PositiveQMetric

#print axioms PositiveQMetric.o1lim_inputs_holds
#print axioms PositiveQMetric.o1lim_closure
#print axioms PositiveQMetric.o1lim_closure_code
