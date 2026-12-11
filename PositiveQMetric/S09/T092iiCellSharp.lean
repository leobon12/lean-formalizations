import PositiveQMetric.S09.BridgedCellScaling
import PositiveQMetric.S09.BridgedNetFubini
import PositiveQMetric.S09.BridgedNetTransport

/-!
# T09-2ii (7): the sharp fine increments of a cell are the reference sharp fields

`t092ii_ae_cell_sharp`: on the copy space, almost surely, for every depth `j` and every `u`,
`H_{K+j}(z + 2^{-K}u) - H_K(z + 2^{-K}u) = H^{ref}_j(u)` read at the cell coordinates `cellPoint K Mb z p`
(`H_k` the sharp fields of the old configuration `copyOldPoint p`, `H^{ref}_j = coordField (coordBasis d)
(sharpKernelMap Kn j)`). This is the sharp-field companion of `ae_cell_ref_eq_copyDiff` (the convolution
field): both are continuous versions of the rescaled white noise `W'(g_j(u))`
(`cellFineField_isSharpVersion`, `ae_coordLim_wnCoordMap`), equal on a countable dense set.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (simL2)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **Pathwise identification of sharp versions through the coordinate map.** -/
theorem t092ii_ae_sharp_wnCoordMap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {G : ℕ → Space d → Ω → ℝ} (hG : ∀ j : ℕ, IsSharpVersion P W Kn (j : ℝ≥0) (G j)) :
    ∀ᵐ ω ∂P, ∀ (j : ℕ) (u : Space d),
      coordField (coordBasis d) (sharpKernelMap Kn j) (wnCoordMap W ω) u = G j u ω := by
  have hall : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ u ∈ coordDense d,
      coordField (coordBasis d) (sharpKernelMap Kn j) (wnCoordMap W ω) u = G j u ω := by
    intro j
    rw [ae_ball_iff (coordDense_countable (d := d))]
    intro u _
    have h1 : (fun ω => coordField (coordBasis d) (sharpKernelMap Kn j) (wnCoordMap W ω) u) =ᵐ[P]
        W (sharpKernelMap Kn j u) :=
      ((measurePreserving_wnCoordMap hW).quasiMeasurePreserving.ae_eq_comp
        (canonical_sharp_ae Kn j u)).trans (ae_coordLim_wnCoordMap hW _)
    have h2 : (fun ω => G j u ω) =ᵐ[P] W (sharpKernelMap Kn j u) := by
      rw [sharpKernelMap_apply, bandVector_eq_bandVec]
      exact (hG j).ae_eq u
    filter_upwards [h1, h2] with ω e1 e2
    rw [e1, e2]
  filter_upwards [ae_all_iff.2 hall] with ω hω j u
  have heq : EqOn (fun u => coordField (coordBasis d) (sharpKernelMap Kn j) (wnCoordMap W ω) u)
      (fun u => G j u ω) (coordDense d) := fun u hu => hω j u hu
  exact congrFun ((coordField (coordBasis d) (sharpKernelMap Kn j) (wnCoordMap W ω)).continuous.ext_on
    (coordDense_dense (d := d)) ((hG j).continuous ω) heq) u

/-- The copy-space configuration on the split space. -/
def t092iiSplitPoint {K Mb : ℕ} (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    Coord × Coord :=
  (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2))

omit [NeZero d] in
theorem measurePreserving_t092iiSplitPoint (K Mb : ℕ) :
    MeasurePreserving (t092iiSplitPoint (d := d) (K := K) (Mb := Mb))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) (stdP.prod stdP) := by
  have hq : MeasurePreserving (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (copyFst ω)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) stdP :=
    (measurePreserving_blockMerge (cellEnum d K Mb)).comp
      (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))
  exact (MeasurePreserving.id stdP).prod hq

omit [NeZero d] in
theorem t092ii_simL2_congr (z : Space d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : a = b) :
    simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z ha =
      simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hb := by
  subst e
  rfl

omit [NeZero d] in
theorem t092ii_dyadicScale_nat_val (K : ℕ) :
    ((dyadicScale (K : ℝ≥0)).1 : ℝ) = (2 : ℝ) ^ (-(K : ℝ)) := by
  simp [dyadicScale]

/-- **The sharp fine increments of a cell are the reference sharp fields at the cell coordinates.** -/
theorem t092ii_ae_cell_sharp (Kn : NoiseKernel d) (K Mb : ℕ) (z : Space d) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))), ∀ (j : ℕ) (u : Space d),
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn (K + j)) (copyOldPoint p)
          (z + (dyadicScale (K : ℝ≥0)).1 • u) -
        coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (copyOldPoint p)
          (z + (dyadicScale (K : ℝ≥0)).1 • u) =
      coordField (coordBasis d) (sharpKernelMap Kn j) (cellPoint K Mb z p) u := by
  have hs := cellSplit_spec d K Mb
  set w := cellSplitBasis d K Mb with hw
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℝ)) := Real.rpow_pos_of_pos two_pos _
  set W'' : WhiteNoiseIndex d → Coord × Coord → ℝ := fun g =>
    splitNoise w (simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hpos g) with hW''
  have hW : IsWhiteNoise (stdP.prod stdP) W'' :=
    (isWhiteNoise_splitNoise hs.orth hs.complete).comp_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z
      hpos
  set G : ℕ → Space d → Coord × Coord → ℝ := fun j u =>
    splitFineField w Kn (K + j) K (z + (2 : ℝ) ^ (-(K : ℝ)) • u) with hG
  have hGs : ∀ j : ℕ, IsSharpVersion (stdP.prod stdP) W'' Kn (j : ℝ≥0) (G j) := by
    intro j
    have h := cellFineField_isSharpVersion hs.orth hs.complete Kn (n := K + j) (K := K)
      (Nat.le_add_right K j) z
    rwa [Nat.add_sub_cancel_left] at h
  have hsplit := t092ii_ae_sharp_wnCoordMap_eq hW Kn hGs
  have hmp := measurePreserving_t092iiSplitPoint (d := d) K Mb
  have h := ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hsplit)
  filter_upwards [h] with p hp j u
  have hpt : wnCoordMap W'' (t092iiSplitPoint p) = cellPoint K Mb z p := by
    funext i
    simp only [wnCoordMap, hW'', splitNoise, cellPoint, cellNoise]
    rw [t092ii_simL2_congr z hpos (dyadicScale (K : ℝ≥0)).2 (t092ii_dyadicScale_nat_val K).symm]
    rfl
  have e := hp j u
  rw [hpt] at e
  rw [e, t092ii_dyadicScale_nat_val]
  rfl

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_ae_sharp_wnCoordMap_eq
#print axioms PositiveQMetric.t092ii_ae_cell_sharp
