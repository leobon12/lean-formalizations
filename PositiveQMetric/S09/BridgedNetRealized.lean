import PositiveQMetric.S09.BridgedNetCell
import PositiveQMetric.S09.BridgedConvActive

/-!
# §8's nets at every cell of the copy space, with uniform constants (bridged)

* `s08_reference_net`: Proposition 8.2 (`proposition_8_2_net_actual`) once, on the reference space
  `(Coord, stdP)` with the canonical white noise, `refFine`, `refSharp`; constants `L₀ C c`, cores and
  core variables `Y` with all moments.
* `cell_net_realized`: on `(Coord, stdP)` with the cell split basis, a.s. the realized convolution
  density `e^{ξ X_n}` has §8's net at the cell `z + 2^{-K}·(band)` built from the reference net at the
  cell coordinates, whenever the realized coarse convolution stays within `G` of a level `c` there.
* `cell_net_copy`: the same on the copy space for the old configuration of every cell, a.s.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The record ratio of §8 for the reference model. -/
def refRR (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p : ℝ) (R : ℕ) (η₇ p₀ : ℝ) (N : ℕ) : ℝ :=
  recordRatio (s08SrcA stdP ξ p ρ (refFine Kn))
    (s08SrcC stdP ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ (refFine Kn)) N

/-- The combined envelope of §8 for the reference model. -/
def refB (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p : ℝ) (R : ℕ) (η₇ p₀ : ℝ) (N : ℕ) : ℝ :=
  combinedEnvelope (s08SrcA stdP ξ p ρ (refFine Kn))
    (s08SrcC stdP ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ (refFine Kn)) N

/-- **Proposition 8.2 once, on the reference space.** -/
theorem s08_reference_net (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ℕ → ℕ → Coord → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Coord → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ y, Y N L y ^ q ∂stdP ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L y, L₀ ≤ L →
        (core N L y).mass (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x))) ≤
          ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y ∧
        NetAttaches (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x)))
          (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (core N L y)
          (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ N * Real.exp (-(c * Real.log 2) * L)))
          (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, _, core, Y, _, _, _, hYm, hmom, hω⟩ :=
    proposition_8_2_net_actual hd stdP isWhiteNoise_canonical Kn (refFine_spec Kn) ρ
      (refSharp_spec Kn) hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall hr₀ hr
      hη hηr
  exact ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, fun N L y hL => hω N L y hL⟩

/-- **§8's net at a cell for the realized convolution density (cell split basis).** -/
theorem cell_net_realized (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    (z : Space d) {ξ r₀ r₁ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {coreR : Coord → PolygonalTrace (Space d)} {coefR budR : Coord → ℝ≥0∞}
    (hnet : ∀ y : Coord, NetAttaches
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x)))
      (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (coreR y) (coefR y) (budR y)) :
    ∀ᵐ y ∂stdP, ∀ c G : ℝ,
      (∀ u ∈ cbox (0 : Space d) (r₁ + η),
        |coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) y)
            (z + (dyadicScale (K : ℝ≥0)).1 • u) - c| ≤ G) →
      NetAttaches (fun x => ENNReal.ofReal (Real.exp
          (ξ * coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y x))) z
          ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
          (blockHomothety z (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => z + x) '' s08Band (r₀ - η) (r₁ + η)))
          (((coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) y)).s09translate
            z).homothety z (dyadicScale (K : ℝ≥0)).2.ne')
          (coefR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) y) *
            ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (ENNReal.ofReal (Real.exp (ξ * (c - G))))⁻¹)
          (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
              budR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) y))) ∧
      (((coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) y)).s09translate
          z).homothety z (dyadicScale (K : ℝ≥0)).2.ne').mass
          (fun x => ENNReal.ofReal (Real.exp
            (ξ * coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y x))) ≤
        ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
          (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) y)).mass
              (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K)
                (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) y) x)))) := by
  have hs := cellSplit_spec d K Mb
  obtain ⟨Fd, hF, hae⟩ := coordField_conv_eq_stationary hs.orth hs.complete Kn ρ
  have hHK := isSharpVersion_coordField hs.orth hs.complete Kn K
  filter_upwards [cell_net_of_reference (isWhiteNoise_coordLim hs.orth hs.complete) Kn hF ρ hKn
    hHK z hξ hη hnet, hae] with y hy hyae c G hosc
  have e : coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y = srcX ρ Fd n y := hyae n
  rw [e]
  exact hy c G hosc

/-- The split coordinates of the old configuration of the copy space. -/
def copyOldPoint {K Mb : ℕ} (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : Coord :=
  splitEquiv.symm (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2))

omit [NeZero d] in
theorem measurePreserving_copyOldPoint (K Mb : ℕ) :
    MeasurePreserving (copyOldPoint (d := d) (K := K) (Mb := Mb))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) stdP := by
  have hq : MeasurePreserving (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (copyFst ω)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) stdP :=
    (measurePreserving_blockMerge (cellEnum d K Mb)).comp
      (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))
  have hpr := (MeasurePreserving.id stdP).prod hq
  exact (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv).comp hpr

/-- The old convolution field of the copy space is the realized field at `copyOldPoint` (on the
active good set). -/
theorem convOldFields_snd_eq {Kn : NoiseKernel d} {ρ : Mollifier d} {Mb n K : ℕ}
    {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hp : p ∈ convActiveGood Kn ρ K Mb) :
    (convOldFields Kn ρ Mb n K p).2 =
      coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) := by
  have hm : (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)).2 ∈
      convFineGood Kn ρ K Mb := hp.2.1
  have e := convRcR_of_mem (n := n) _ hm
  exact congrArg Prod.snd e

/-- The old sharp field at depth `K` of the copy space is the coarse field, a function of `p.1`. -/
theorem convOldFields_fst_eq {Kn : NoiseKernel d} {ρ : Mollifier d} {Mb n K : ℕ}
    {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hp : p ∈ convActiveGood Kn ρ K Mb) :
    (convOldFields Kn ρ Mb n K p).1 K =
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)) := by
  have hm : (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)).2 ∈
      convFineGood Kn ρ K Mb := hp.2.1
  have e := convRcR_of_mem (n := n) _ hm
  exact (congrFun (congrArg Prod.fst e) K).trans
    (coarse_field_indepG (cellSplit_spec d K Mb) Kn le_rfl _ _ _)

/-- **§8's nets at countably many cell centres of the copy space, for the old configuration.** -/
theorem cell_net_copy (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    {ι : Type*} [Countable ι] (zc : ι → Space d) {ξ r₀ r₁ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {coreR : Coord → PolygonalTrace (Space d)} {coefR budR : Coord → ℝ≥0∞}
    (hnet : ∀ y : Coord, NetAttaches
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x)))
      (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (coreR y) (coefR y) (budR y)) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧ ∀ (i : ι) (c G : ℝ),
      (∀ u ∈ cbox (0 : Space d) (r₁ + η),
        |coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)))
            (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c| ≤ G) →
      NetAttaches (fun x => ENNReal.ofReal
          ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) (zc i)
          ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
          (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => zc i + x) '' s08Band (r₀ - η) (r₁ + η)))
          (((coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
            (copyOldPoint p))).s09translate (zc i)).homothety (zc i) (dyadicScale (K : ℝ≥0)).2.ne')
          (coefR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
              (copyOldPoint p)) *
            ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (ENNReal.ofReal (Real.exp (ξ * (c - G))))⁻¹)
          (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
              budR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
                (copyOldPoint p)))) ∧
      (((coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
            (copyOldPoint p))).s09translate (zc i)).homothety (zc i)
            (dyadicScale (K : ℝ≥0)).2.ne').mass
          (fun x => ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) ≤
        ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
          (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
              (copyOldPoint p))).mass
              (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K)
                (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
                  (copyOldPoint p)) x)))) := by
  have hmp := measurePreserving_copyOldPoint (d := d) K Mb
  have hall : ∀ i, ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ c G : ℝ,
      (∀ u ∈ cbox (0 : Space d) (r₁ + η),
        |coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (copyOldPoint p))
            (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c| ≤ G) →
      NetAttaches (fun x => ENNReal.ofReal (Real.exp
          (ξ * coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) x))) (zc i)
          ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
          (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => zc i + x) '' s08Band (r₀ - η) (r₁ + η)))
          (((coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
            (copyOldPoint p))).s09translate (zc i)).homothety (zc i) (dyadicScale (K : ℝ≥0)).2.ne')
          (coefR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
              (copyOldPoint p)) *
            ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (ENNReal.ofReal (Real.exp (ξ * (c - G))))⁻¹)
          (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
              budR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
                (copyOldPoint p)))) ∧
      (((coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
            (copyOldPoint p))).s09translate (zc i)).homothety (zc i)
            (dyadicScale (K : ℝ≥0)).2.ne').mass
          (fun x => ENNReal.ofReal (Real.exp
            (ξ * coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) x))) ≤
        ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
          (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
              (copyOldPoint p))).mass
              (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K)
                (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) (zc i) K)
                  (copyOldPoint p)) x)))) := fun i =>
    ae_of_ae_map hmp.measurable.aemeasurable (by
      rw [hmp.map_eq]
      exact cell_net_realized (Mb := Mb) Kn ρ hKn (zc i) hξ hη hnet)
  filter_upwards [ae_all_iff.2 hall, ae_iff.2 (convActiveGood_full Kn ρ K Mb).2] with p hp hgood
  refine ⟨hgood, fun i c G hosc => ?_⟩
  have e1 : coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (copyOldPoint p) =
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)) :=
    coarse_field_indepG (cellSplit_spec d K Mb) Kn le_rfl _ _ _
  have e2 : (fun x => ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) =
      fun x => ENNReal.ofReal (Real.exp
        (ξ * coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) x)) := by
    rw [convOldFields_snd_eq hgood]
    rfl
  rw [e2]
  exact hp i c G (by rw [e1]; exact hosc)

end PositiveQMetric

#print axioms PositiveQMetric.s08_reference_net
#print axioms PositiveQMetric.cell_net_realized
#print axioms PositiveQMetric.measurePreserving_copyOldPoint
#print axioms PositiveQMetric.convOldFields_snd_eq
#print axioms PositiveQMetric.convOldFields_fst_eq
#print axioms PositiveQMetric.cell_net_copy
