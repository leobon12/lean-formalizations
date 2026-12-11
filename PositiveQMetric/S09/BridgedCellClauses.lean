import PositiveQMetric.S09.BridgedLocality
import PositiveQMetric.S09.BridgedClauses

/-!
# The coarse-field clauses (G, X) of the block data on the cell split (bridged, SV-09.14/15)

On the split coordinates `(h, f) ~ stdP ⊗ stdP`, `splitNoise w g (h, f) = coordLim w g (split⁻¹ (h, f))`
is a white noise (`isWhiteNoise_splitNoise`) and the realized depth-`K` field is a band version on
`(2^{-K}, 1)` of it (`splitField_isBandVersion`). For the cell split it does not depend on the fine
coordinates (`coarse_field_indepG`), so it is a function `cellCoarseField Kn K Mb z h` of the coarse
coordinates alone. Hence:

* `cellCoarseField_hasLaw`: every point value is `N(0, K log 2)` under `stdP` (the `X` clause);
* `cell_oscillation_clauses`: its buffer oscillation `G` over any box has the SV-09.15 moments
  `∫ e^{CG}, ∫ e^{2CG} ≤ H₀ e^{H₀√K}` with `H₀` fixed before `K`, the box and the block structure.

`S09CellSurgery` is `S09BlockAnalytic` with `G` and `X` fixed to these coarse quantities;
`blockAnalytic_of_cellSurgery` restores the full clause set, and
`network_bernstein_actual_cellSurgery` is Proposition 9.3 for the actual sharp fields with the
G/X clauses discharged (remaining: `S09CellSurgery`, i.e. measurability/`L²` of the block
functional, the exterior-product and penalty-coefficient clauses, and the per-ε surgery clause).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- White noise transported along a measure-preserving map. -/
theorem isWhiteNoise_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {W : WhiteNoiseIndex d → Ω' → ℝ} (hW : IsWhiteNoise Q W)
    {φ : Ω → Ω'} (hφ : MeasurePreserving φ P Q) :
    IsWhiteNoise P (fun g ω => W g (φ ω)) := by
  refine ⟨fun f => (hW.measurable f).comp hφ.measurable, ?_⟩
  intro ι _ f c
  have h := hW.hasLaw f c
  have hm : Measurable (fun ω' => ∑ i, c i * W (f i) ω') :=
    Finset.measurable_sum _ fun i _ => (hW.measurable (f i)).const_mul (c i)
  refine ⟨(hm.comp hφ.measurable).aemeasurable, ?_⟩
  show Measure.map ((fun ω' => ∑ i, c i * W (f i) ω') ∘ φ) P = _
  rw [← Measure.map_map hm hφ.measurable, hφ.map_eq]
  exact h.map_eq

/-- The canonical white noise on the split coordinates. -/
def splitNoise (w : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (p : Coord × Coord) : ℝ :=
  coordLim w g (splitEquiv.symm p)

theorem isWhiteNoise_splitNoise {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) : IsWhiteNoise (stdP.prod stdP) (splitNoise w) :=
  isWhiteNoise_comp (isWhiteNoise_coordLim hw hws)
    (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv)

/-- The realized depth-`K` field on the split coordinates is a band version on `(2^{-K}, 1)`. -/
theorem splitField_isBandVersion {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) (K : ℕ) :
    HigherDimLFPP.IsBandVersion (stdP.prod stdP) (splitNoise w) Kn.1 ((2 : ℝ) ^ (-(K : ℝ))) 1
      (fun z p => coordField w (sharpKernelMap Kn K) (splitEquiv.symm p) z) := by
  have hs := isBandVersion_of_isSharpVersion (isSharpVersion_coordField hw hws Kn K)
  have hmp := MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv
  refine ⟨fun p => (coordField w _ _).continuous, fun z => (hs.measurable z).comp hmp.measurable,
    fun z => ?_⟩
  exact hmp.quasiMeasurePreserving.ae_eq_comp (hs.ae_eq z)

/-- The coarse field at depth `K` of the cell split, as a function of the coarse coordinates. -/
def cellCoarseField (Kn : NoiseKernel d) (K Mb : ℕ) (z : Space d) (h : Coord) : ℝ :=
  coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (h, 0)) z

theorem cellCoarseField_eq (Kn : NoiseKernel d) (K Mb : ℕ) (z : Space d) (h f : Coord) :
    coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (h, f)) z =
      cellCoarseField Kn K Mb z h :=
  congrArg (fun F : C(Space d, ℝ) => F z)
    (coarse_field_indepG (cellSplit_spec d K Mb) Kn le_rfl h f 0)

theorem cellCoarseField_eq' (Kn : NoiseKernel d) (K Mb : ℕ) (z : Space d) (p : Coord × Coord) :
    coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm p) z =
      cellCoarseField Kn K Mb z p.1 :=
  cellCoarseField_eq Kn K Mb z p.1 p.2

theorem measurable_cellCoarseField (Kn : NoiseKernel d) (K Mb : ℕ) (z : Space d) :
    Measurable (cellCoarseField Kn K Mb z) :=
  (ContinuousMap.measurable_eval z).comp ((measurable_coordField _ _).comp
    (splitEquiv.symm.measurable.comp measurable_prodMk_right))

/-- **The `X` clause.** Every point value of the coarse field is `N(0, K log 2)`. -/
theorem cellCoarseField_hasLaw [NeZero d] (Kn : NoiseKernel d) (K Mb : ℕ) (z : Space d) :
    HasLaw (cellCoarseField Kn K Mb z) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) stdP := by
  have hs := cellSplit_spec d K Mb
  have hb := splitField_isBandVersion hs.orth hs.complete Kn K
  have hl := bandVersion_point_hasLaw Kn.2 (isWhiteNoise_splitNoise hs.orth hs.complete) hb z
  have hfun : (fun p : Coord × Coord => coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K)
      (splitEquiv.symm p) z) = cellCoarseField Kn K Mb z ∘ Prod.fst := by
    funext p
    exact cellCoarseField_eq Kn K Mb z p.1 p.2
  have hl' : HasLaw (cellCoarseField Kn K Mb z ∘ Prod.fst)
      (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) (stdP.prod stdP) := by
    rw [← hfun]
    exact hl
  have hm := measurable_cellCoarseField Kn K Mb z
  refine ⟨hm.aemeasurable, ?_⟩
  rw [← (measurePreserving_fst (μ := stdP) (ν := stdP)).map_eq, Measure.map_map hm measurable_fst]
  exact hl'.map_eq

theorem coarseBufferOsc_cell_eq (Kn : NoiseKernel d) (K Mb : ℕ) (x₀ : Space d) (S R : ℝ)
    (p : Coord × Coord) :
    coarseBufferOsc (fun z p => coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K)
      (splitEquiv.symm p) z) x₀ S R K p =
      coarseBufferOsc (cellCoarseField Kn K Mb) x₀ S R K p.1 := by
  unfold coarseBufferOsc
  refine iSup_congr fun q => ?_
  change |coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm p) q.1.2.1 -
    coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm p) q.1.2.2| = _
  rw [cellCoarseField_eq', cellCoarseField_eq']

/-- **The `G` clauses (SV-09.15) on the cell split.** -/
theorem cell_oscillation_clauses [NeZero d] (Kn : NoiseKernel d) {Rosc Sbox C : ℝ}
    (hR : 0 ≤ Rosc) (hS : 0 ≤ Sbox) (hC : 0 < C) :
    ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ (K Mb : ℕ) (x₀ : Space d),
      Measurable (coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K) ∧
      Integrable (fun h => Real.exp (C * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K h))
        stdP ∧
      (∫ h, Real.exp (C * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K h) ∂stdP) ≤
        H₀ * Real.exp (H₀ * Real.sqrt K) ∧
      Integrable
        (fun h => Real.exp (2 * C * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K h))
        stdP ∧
      (∫ h, Real.exp (2 * C * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K h)
        ∂stdP) ≤ H₀ * Real.exp (H₀ * Real.sqrt K) := by
  obtain ⟨H₀, hH₀, hosc⟩ := oscillation_clauses_sharp.{0} Kn.2 hR hS hC
  refine ⟨H₀, hH₀, fun K Mb x₀ => ?_⟩
  have hs := cellSplit_spec d K Mb
  have hW2 : IsWhiteNoise (stdP.prod stdP) (splitNoise (cellSplitBasis d K Mb)) :=
    isWhiteNoise_splitNoise hs.orth hs.complete
  have hb : HigherDimLFPP.IsBandVersion (stdP.prod stdP) (splitNoise (cellSplitBasis d K Mb))
      Kn.1 ((2 : ℝ) ^ (-(K : ℝ))) 1 (fun z p => coordField (cellSplitBasis d K Mb)
        (sharpKernelMap Kn K) (splitEquiv.symm p) z) :=
    splitField_isBandVersion hs.orth hs.complete Kn K
  obtain ⟨hm, hi1, hb1, hi2, hb2⟩ := hosc hW2 K hb x₀
  set G := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K with hGdef
  have hGp : coarseBufferOsc (fun z p => coordField (cellSplitBasis d K Mb)
      (sharpKernelMap Kn K) (splitEquiv.symm p) z) x₀ Sbox Rosc K = G ∘ Prod.fst := by
    funext p
    exact coarseBufferOsc_cell_eq Kn K Mb x₀ Sbox Rosc p
  rw [hGp] at hm hi1 hb1 hi2 hb2
  have hGm : Measurable G := measurable_coarseBufferOsc (measurable_cellCoarseField Kn K Mb)
    (fun h => (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K)
      (splitEquiv.symm (h, 0))).continuous) x₀ Sbox Rosc K
  have hfst := measurePreserving_fst (μ := stdP) (ν := stdP)
  have hexp : ∀ a : ℝ, Measurable (fun h => Real.exp (a * G h)) := fun a =>
    Real.measurable_exp.comp (hGm.const_mul a)
  have hint : ∀ a : ℝ, ∫ h, Real.exp (a * G h) ∂stdP =
      ∫ p, Real.exp (a * (G ∘ Prod.fst) p) ∂(stdP.prod stdP) := by
    intro a
    have h := integral_map (μ := stdP.prod stdP) hfst.measurable.aemeasurable
      (f := fun h => Real.exp (a * G h)) (by rw [hfst.map_eq]; exact (hexp a).aestronglyMeasurable)
    rw [hfst.map_eq] at h
    exact h
  refine ⟨hGm, ?_, ?_, ?_, ?_⟩
  · exact (hfst.integrable_comp (hexp C).aestronglyMeasurable).1 hi1
  · rw [hint]
    exact hb1
  · exact (hfst.integrable_comp (hexp (2 * C)).aestronglyMeasurable).1 hi2
  · rw [hint]
    exact hb2

end PositiveQMetric

#print axioms PositiveQMetric.isWhiteNoise_splitNoise
#print axioms PositiveQMetric.splitField_isBandVersion
#print axioms PositiveQMetric.cellCoarseField_hasLaw
#print axioms PositiveQMetric.cell_oscillation_clauses
