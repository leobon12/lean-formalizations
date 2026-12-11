import PositiveQMetric.S09.BridgedNetRealized

/-!
# The §8 core budget of a cell as a function of the fine copies only (bridged)

§9's block data need the core budget `Fx S ω` of a cell to be a function of the fine copies `ω` alone,
while the reference core of `cell_net_copy` is read at the cell coordinates `y_S(h, ω)`, which also see the
coarse coordinate `h`. The fine remainder of (2.10) at the cell does not depend on `h` (its kernel lives
below the cutoff), so the reference core read at **any** good `h'` serves at `(h, ω)`; averaging over `h'`
gives an `h`-free budget:

* `convolutionVector_mem_coarseSub_orthogonal`: a fine-version kernel with cutoff `b` is orthogonal to
  `L²({t ≥ b})`;
* `coordLim_split_fine_indep`: such a vector reads only fine coordinates of a split basis;
* `lintegral_rpow_le_of_prob` (Jensen for `∫⁻`, `p > 1`);
* `ae_fineRemainder_eq_coordLim`, `ae_cell_ref_eq_remainder`: the realized fine remainder;
* `cellBudget` (`∫⁻ h', Y(y_S(h', ω)) dh'`), `measurable_cellBudget`, `lintegral_cellBudget_rpow_le`;
* **`cell_net_copy_budget`**: a.s. on the copy space, at every cell centre, §8's net for the old density
  with core budget `2^{-K} e^{ξ(c+G)} B · cellBudget ω`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **Fine-version kernels live below their cutoff.** -/
theorem convolutionVector_mem_coarseSub_orthogonal (Kn : NoiseKernel d) (b : Scale)
    (ρ : Mollifier d) (ε : Scale) (x : Space d) :
    convolutionVector Kn b ρ ε x ∈ (coarseSub d b.1)ᗮ := by
  rw [coarseSub_eq_regionSub]
  apply mem_regionSub_orthogonal
  filter_upwards [(KernelBand.memLp_wnsFn_fine Kn b.2 (mollifierTest ρ ε x)).coeFn_toLp] with p hp hpR
  change ((KernelBand.memLp_wnsFn_fine Kn b.2 (mollifierTest ρ ε x)).toLp _ :
    ℝ × Space d → ℝ) p = 0
  rw [hp, KernelBand.wnsFn, indicator_of_notMem]
  intro ht
  have hb : b.1 ≤ p.1 := hpR
  exact absurd ht.2 (not_lt.mpr hb)

omit [NeZero d] in
/-- **Vectors orthogonal to the coarse subspace read only fine coordinates.** -/
theorem coordLim_split_fine_indep {K : ℕ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec (cutoffScale K) bc bf) {v : WhiteNoiseIndex d}
    (hv : v ∈ (coarseSub d (cutoffScale K))ᗮ) (a a' f : Coord) :
    coordLim (splitBasis bc bf) v (splitEquiv.symm (a, f)) =
      coordLim (splitBasis bc bf) v (splitEquiv.symm (a', f)) := by
  apply coordLim_congr
  intro i
  rw [splitEquiv_symm_apply, splitEquiv_symm_apply]
  have hc : (splitIndex i).1 = 0 → coordCoeff (splitBasis bc bf) v i = 0 := by
    intro h0
    have hb : splitBasis bc bf i = bc (splitIndex i).2 := by
      simp [splitBasis, h0]
    rw [coordCoeff, hb]
    exact Submodule.inner_left_of_mem_orthogonal (hs.mem_c _) hv
  rcases hs' : splitIndex i with ⟨b, l⟩
  rw [hs'] at hc
  fin_cases b
  · rw [hc rfl, mul_zero, mul_zero]
  · rfl

/-- **Jensen for `∫⁻` on a probability space.** -/
theorem lintegral_rpow_le_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    (∫⁻ a, f a ∂μ) ^ p ≤ ∫⁻ a, f a ^ p ∂μ := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have hp0 : 0 < p := by linarith
  calc (∫⁻ a, f a ∂μ) ^ p ≤ ((∫⁻ a, f a ^ p ∂μ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = ∫⁻ a, f a ^ p ∂μ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

theorem dyadicScale_natCast_val (K : ℕ) : (dyadicScale (K : ℝ≥0)).1 = cutoffScale K := by
  change (2 : ℝ) ^ (-(((K : ℝ≥0)) : ℝ)) = (2 : ℝ) ^ (-(K : ℝ))
  rw [NNReal.coe_natCast]

/-- **The realized fine remainder** of (2.10) in the cell split basis. -/
theorem ae_fineRemainder_eq_coordLim (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb n : ℕ)
    (x : Space d) :
    ∀ᵐ y ∂stdP, coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y x -
        coarseMollification ρ (n : ℝ≥0) (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) y) x =
      coordLim (cellSplitBasis d K Mb)
        (convolutionVector Kn (dyadicScale (K : ℝ≥0)) ρ (dyadicScale (n : ℝ≥0)) x) y := by
  have hs := cellSplit_spec d K Mb
  obtain ⟨Fd, hF, hae⟩ := coordField_conv_eq_stationary hs.orth hs.complete Kn ρ
  have hHK := isSharpVersion_coordField hs.orth hs.complete Kn K
  have h1 := stationaryFine_ae_eq (isWhiteNoise_coordLim hs.orth hs.complete) Kn hF ρ (K : ℝ≥0)
    (n : ℝ≥0) hHK x
  filter_upwards [h1, hae] with y hy hyae
  have e : coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y = srcX ρ Fd n y := hyae n
  rw [e]
  have hsplit := stationaryField_split ρ (n : ℝ≥0) (Fd y)
    (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) y) x
  change stationaryField ρ (n : ℝ≥0) (Fd y) x - _ = _
  rw [hsplit, add_sub_cancel_left]
  exact hy

/-- The fine remainder of the old copy-space field, read at an `h`-free point. -/
def cellRemainder (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb n : ℕ) (x : Space d)
    (ω : CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  coordLim (cellSplitBasis d K Mb)
    (convolutionVector Kn (dyadicScale (K : ℝ≥0)) ρ (dyadicScale (n : ℝ≥0)) x)
    (splitEquiv.symm (0, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)))

/-- The old field minus the coarse convolution, on the copy space. -/
def copyDiff (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb n : ℕ)
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) (x : Space d) : ℝ :=
  coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) x -
    coarseMollification ρ (n : ℝ≥0)
      (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0))) x

theorem ae_copyDiff_eq_cellRemainder (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb n : ℕ)
    (x : Space d) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      copyDiff Kn ρ K Mb n p x = cellRemainder Kn ρ K Mb n x p.2 := by
  have hmp := measurePreserving_copyOldPoint (d := d) K Mb
  have h := ae_of_ae_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact ae_fineRemainder_eq_coordLim Kn ρ K Mb n x)
  filter_upwards [h] with p hp
  have hc : coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (copyOldPoint p) =
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)) :=
    coarse_field_indepG (cellSplit_spec d K Mb) Kn le_rfl _ _ _
  unfold copyDiff cellRemainder
  rw [← hc, hp]
  have hv := convolutionVector_mem_coarseSub_orthogonal Kn (dyadicScale (K : ℝ≥0)) ρ
    (dyadicScale (n : ℝ≥0)) x
  rw [dyadicScale_natCast_val] at hv
  exact coordLim_split_fine_indep (cellSplit_spec d K Mb) hv _ _ _

/-- The cell coordinates of the old configuration. -/
def cellPoint (K Mb : ℕ) (z : Space d) (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    Coord :=
  wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) (copyOldPoint p)

omit [NeZero d] in
theorem measurePreserving_cellPoint (K Mb : ℕ) (z : Space d) :
    MeasurePreserving (cellPoint K Mb z) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))
      stdP := by
  have hs := cellSplit_spec d K Mb
  exact (measurePreserving_wnCoordMap (isWhiteNoise_cellNoise
    (isWhiteNoise_coordLim hs.orth hs.complete) z K)).comp (measurePreserving_copyOldPoint K Mb)

/-- **The reference field at the cell coordinates is the remainder** (a.s., for all `u`). -/
theorem ae_cell_ref_eq_copyDiff (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    (z : Space d) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))), ∀ u,
      srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) u =
        copyDiff Kn ρ K Mb n p (z + (dyadicScale (K : ℝ≥0)).1 • u) := by
  have hs := cellSplit_spec d K Mb
  obtain ⟨Fd, hF, hae⟩ := coordField_conv_eq_stationary hs.orth hs.complete Kn ρ
  have hHK := isSharpVersion_coordField hs.orth hs.complete Kn K
  have hsplit := srcX_cell_split (isWhiteNoise_coordLim hs.orth hs.complete) Kn hF ρ hKn hHK z
  have h0 : ∀ᵐ y ∂stdP, ∀ u, srcX ρ (refFine Kn) (n - K)
      (wnCoordMap (cellNoise (coordLim (cellSplitBasis d K Mb)) z K) y) u =
      coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y
          (z + (dyadicScale (K : ℝ≥0)).1 • u) -
        coarseMollification ρ (n : ℝ≥0)
          (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) y)
          (z + (dyadicScale (K : ℝ≥0)).1 • u) := by
    filter_upwards [hsplit, hae] with y hy hyae u
    have e : coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y = srcX ρ Fd n y := hyae n
    rw [e, hy u]
    exact (add_sub_cancel_left _ _).symm
  have hmp := measurePreserving_copyOldPoint (d := d) K Mb
  have h := ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact h0)
  filter_upwards [h] with p hp u
  have hc : coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (copyOldPoint p) =
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)) :=
    coarse_field_indepG (cellSplit_spec d K Mb) Kn le_rfl _ _ _
  unfold cellPoint copyDiff
  rw [hp u, hc]

omit [NeZero d] in
theorem measurable_cellPoint (K Mb : ℕ) (z : Space d) : Measurable (cellPoint K Mb z) :=
  (measurePreserving_cellPoint K Mb z).measurable

/-- **The `h`-free core budget of a cell**: the reference core variable read at the cell coordinates,
averaged over the coarse coordinate. -/
def cellBudget (K Mb : ℕ) (z : Space d) (Y : Coord → ℝ≥0∞)
    (ω : CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ≥0∞ :=
  ∫⁻ h, Y (cellPoint K Mb z (h, ω)) ∂stdP

omit [NeZero d] in
theorem measurable_cellBudget (K Mb : ℕ) (z : Space d) {Y : Coord → ℝ≥0∞} (hY : Measurable Y) :
    Measurable (cellBudget K Mb z Y) :=
  (hY.comp (measurable_cellPoint K Mb z)).lintegral_prod_left'

omit [NeZero d] in
/-- **Moments of the cell budget are bounded by the reference moments.** -/
theorem lintegral_cellBudget_rpow_le (K Mb : ℕ) (z : Space d) {Y : Coord → ℝ≥0∞}
    (hY : Measurable Y) {q : ℝ} (hq : 1 < q) :
    ∫⁻ ω, cellBudget K Mb z Y ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
      ∫⁻ y, Y y ^ q ∂stdP := by
  have hm : Measurable fun p => Y (cellPoint K Mb z p) := hY.comp (measurable_cellPoint K Mb z)
  calc ∫⁻ ω, cellBudget K Mb z Y ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))
      ≤ ∫⁻ ω, ∫⁻ h, Y (cellPoint K Mb z (h, ω)) ^ q ∂stdP
          ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) :=
        lintegral_mono fun ω =>
          lintegral_rpow_le_of_prob (hm.comp measurable_prodMk_right).aemeasurable hq
    _ = ∫⁻ p, Y (cellPoint K Mb z p) ^ q
          ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) :=
        (lintegral_prod_symm' _ (hm.pow_const q)).symm
    _ = ∫⁻ y, Y y ^ q ∂stdP :=
        (measurePreserving_cellPoint K Mb z).lintegral_comp (hY.pow_const q)

omit [NeZero d] in
theorem NetAttaches.mono_budget {w : Space d → ℝ≥0∞} {v : Space d} {r₀ r₁ : ℝ} {A : Set (Space d)}
    {K : PolygonalTrace (Space d)} {coef B B' : ℝ≥0∞} (h : NetAttaches w v r₀ r₁ A K coef B)
    (hB : B ≤ B') : NetAttaches w v r₀ r₁ A K coef B' := by
  refine ⟨h.1, h.2.1, fun k P hP => ?_⟩
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := h.2.2 k P hP
  exact ⟨N, h1, h2, h3, h4, h5.trans (add_le_add le_rfl hB)⟩

/-- **§8's nets at the cells of the copy space, with `h`-free core budgets.** A.s. on the copy space,
`p ∈ convActiveGood` and at each of countably many centres `zc i`, whenever the coarse convolution stays
within `G` of `c` on the cell's working box, the old density has a net at the cell with coefficient
`coef · e^{2ξG}` and core budget `2^{-K} e^{ξ(c+G)} B · cellBudget ω` (a function of the copies only). -/
theorem cell_net_copy_budget (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    {ι : Type*} [Countable ι] (zc : ι → Space d) {ξ r₀ r₁ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {coreR : Coord → PolygonalTrace (Space d)} {coef Bk : ℝ≥0∞} {Y : Coord → ℝ≥0∞}
    (hY : Measurable Y)
    (hnet : ∀ y : Coord, NetAttaches
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x)))
      (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (coreR y) coef (Bk * Y y))
    (hmass : ∀ y : Coord, (coreR y).mass
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x))) ≤ Bk * Y y) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧ ∀ (i : ι) (c G : ℝ),
      (∀ u ∈ cbox (0 : Space d) (r₁ + η),
        |coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)))
            (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c| ≤ G) →
      ∃ core : PolygonalTrace (Space d),
        NetAttaches (fun x => ENNReal.ofReal
            ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) (zc i)
            ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
            (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
              ((fun x => zc i + x) '' s08Band (r₀ - η) (r₁ + η))) core
            (coef * ENNReal.ofReal (Real.exp (ξ * (c + G))) *
              (ENNReal.ofReal (Real.exp (ξ * (c - G))))⁻¹)
            (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
              (ENNReal.ofReal (Real.exp (ξ * (c + G))) * (Bk * cellBudget K Mb (zc i) Y p.2))) ∧
        core.mass (fun x => ENNReal.ofReal
            ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) ≤
          ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) * (Bk * cellBudget K Mb (zc i) Y p.2)) := by
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr : 0 < r := (dyadicScale (K : ℝ≥0)).2
  set μ := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)) with hμ
  have hgoodAE : ∀ᵐ p ∂μ, p ∈ convActiveGood Kn ρ K Mb :=
    ae_iff.2 (convActiveGood_full Kn ρ K Mb).2
  have key : ∀ i, ∀ᵐ p ∂μ, ∀ c G : ℝ,
      (∀ u ∈ cbox (0 : Space d) (r₁ + η),
        |coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)))
            (zc i + r • u) - c| ≤ G) →
      ∃ core : PolygonalTrace (Space d),
        NetAttaches (fun x => ENNReal.ofReal
            ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) (zc i)
            (r * r₀) (r * r₁)
            (blockHomothety (zc i) r '' ((fun x => zc i + x) '' s08Band (r₀ - η) (r₁ + η))) core
            (coef * ENNReal.ofReal (Real.exp (ξ * (c + G))) *
              (ENNReal.ofReal (Real.exp (ξ * (c - G))))⁻¹)
            (ENNReal.ofReal r *
              (ENNReal.ofReal (Real.exp (ξ * (c + G))) * (Bk * cellBudget K Mb (zc i) Y p.2))) ∧
        core.mass (fun x => ENNReal.ofReal
            ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) ≤
          ENNReal.ofReal r *
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) * (Bk * cellBudget K Mb (zc i) Y p.2)) := by
    intro i
    set z := zc i
    let Good : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → Prop := fun p =>
      (∀ u ∈ coordDense d, copyDiff Kn ρ K Mb n p (z + r • u) =
        cellRemainder Kn ρ K Mb n (z + r • u) p.2) ∧
      (∀ u, srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) u =
        copyDiff Kn ρ K Mb n p (z + r • u))
    have hGood : ∀ᵐ p ∂μ, Good p := by
      have h1 : ∀ᵐ p ∂μ, ∀ u ∈ coordDense d, copyDiff Kn ρ K Mb n p (z + r • u) =
          cellRemainder Kn ρ K Mb n (z + r • u) p.2 := by
        rw [ae_ball_iff (coordDense_countable (d := d))]
        intro u _
        exact ae_copyDiff_eq_cellRemainder Kn ρ K Mb n (z + r • u)
      filter_upwards [h1, ae_cell_ref_eq_copyDiff (Mb := Mb) Kn ρ hKn z] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    set N' := toMeasurable μ {p | ¬ Good p} with hN'
    have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
    have hN'0 : μ N' = 0 := by
      rw [hN', measure_toMeasurable]
      exact ae_iff.1 hGood
    have hslice : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
        stdP ((fun h => (h, ω)) ⁻¹' N') = 0 := by
      have h := Measure.prod_apply_symm (μ := stdP)
        (ν := copyLaw (fun _ : CellIdx d K Mb => stdP)) hN'm
      rw [← hμ, hN'0] at h
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hN'm)).1 h.symm
    have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
    have hslice' : ∀ᵐ p ∂μ, stdP ((fun h => (h, p.2)) ⁻¹' N') = 0 :=
      ae_of_ae_map hsnd.measurable.aemeasurable (by rw [hsnd.map_eq]; exact hslice)
    filter_upwards [hGood, hslice', hgoodAE] with p hp hsl hgood c G hosc
    have hAEm : AEMeasurable (fun h' => Y (cellPoint K Mb z (h', p.2))) stdP :=
      ((hY.comp (measurable_cellPoint K Mb z)).comp measurable_prodMk_right).aemeasurable
    obtain ⟨h', hh'N, hh'Y⟩ := exists_notMem_null_le_lintegral hAEm hsl
    have hp' : Good (h', p.2) := by
      by_contra hc
      exact hh'N (subset_toMeasurable μ {p | ¬ Good p} hc)
    -- the reference field at `h'` is the one at `h`
    have hX : srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z (h', p.2)) =
        srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) := by
      have heq : EqOn (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z (h', p.2)) : Space d → ℝ)
          (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p)) (coordDense d) := by
        intro u hu
        rw [hp'.2 u, hp'.1 u hu, ← hp.1 u hu, ← hp.2 u]
      exact ContinuousMap.ext fun u => congrFun
        ((srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z (h', p.2))).continuous.ext_on
          (coordDense_dense (d := d)) (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p)).continuous
          heq) u
    have hunit := hnet (cellPoint K Mb z (h', p.2))
    have hmass' := hmass (cellPoint K Mb z (h', p.2))
    rw [hX] at hunit hmass'
    -- the old field at the cell
    have hold : ∀ u, (convOldFields Kn ρ Mb n K p).2 (z + r • u) =
        coarseMollification ρ (n : ℝ≥0)
          (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)))
          (z + r • u) + srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) u := by
      intro u
      rw [convOldFields_snd_eq hgood, hp.2 u]
      unfold copyDiff
      ring
    have hband : s08Band (r₀ - η) (r₁ + η) ⊆ cbox (0 : Space d) (r₁ + η) := by
      intro x hx i
      simpa using (hx.1 i).le
    have hbandW : cbox (0 : Space d) r₁ \ obox (0 : Space d) r₀ ⊆ cbox (0 : Space d) (r₁ + η) := by
      intro x hx i
      exact (hx.1 i).trans (by linarith)
    have hlo : ∀ u ∈ cbox (0 : Space d) (r₁ + η),
        ENNReal.ofReal (Real.exp (ξ * (c - G))) *
            ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) u)) ≤
          ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val (z + r • u)) := by
      intro u hu
      change _ ≤ ENNReal.ofReal (Real.exp (ξ * (convOldFields Kn ρ Mb n K p).2 (z + r • u)))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hold u]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have := (abs_le.mp (hosc u hu)).1
      nlinarith
    have hhi : ∀ u ∈ cbox (0 : Space d) (r₁ + η),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val (z + r • u)) ≤
          ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) u)) := by
      intro u hu
      change ENNReal.ofReal (Real.exp (ξ * (convOldFields Kn ρ Mb n K p).2 (z + r • u))) ≤ _
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hold u]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have := (abs_le.mp (hosc u hu)).2
      nlinarith
    have hlo0 : ENNReal.ofReal (Real.exp (ξ * (c - G))) ≠ 0 := by
      simpa using Real.exp_pos (ξ * (c - G))
    obtain ⟨hnetc, hmassc⟩ := netAttaches_of_unit_affine
      (w := fun x => ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x))
      (lo := ENNReal.ofReal (Real.exp (ξ * (c - G))))
      (hi := ENNReal.ofReal (Real.exp (ξ * (c + G)))) z hr hunit hband hbandW hlo hhi
      hlo0 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hY' : Y (cellPoint K Mb z (h', p.2)) ≤ cellBudget K Mb z Y p.2 := hh'Y
    refine ⟨((coreR (cellPoint K Mb z (h', p.2))).s09translate z).homothety z hr.ne',
      hnetc.mono_budget ?_, hmassc.trans ?_⟩
    · gcongr
    · calc ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (cellPoint K Mb z (h', p.2))).mass (fun x => ENNReal.ofReal
              (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) x))))
          ≤ ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (Bk * Y (cellPoint K Mb z (h', p.2)))) := by gcongr
        _ ≤ _ := by gcongr
  filter_upwards [ae_all_iff.2 key, hgoodAE] with p hp hgood
  exact ⟨hgood, hp⟩

/-- **§8 at every cell of the copy space, uniform constants, `h`-free core budgets with all moments.**
Proposition 8.2 (`proposition_8_2_net_actual`, no named input) applied once on the reference space; at
every depth pair `K ≤ n`, every `L ≥ L₀` and countably many centres, a.s. on the copy space the old
convolution density has §8's net at the cell (scale `2^{-K}`, band `(r₀, r₁)`), coefficient
`3 C R_{n-K} 2^{-cL} e^{2ξG}`, core budget `2^{-K} e^{ξ(c+G)} B_{n-K} · cellBudget ω`, and
`∫ cellBudget^q ≤ e^{C_q L}` for every `q > 1`. -/
theorem s08_cell_nets (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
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
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L : ℕ), K ≤ n → L₀ ≤ L → ∀ {ι : Type} [Countable ι] (zc : ι → Space d),
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧ ∀ (i : ι) (c' G : ℝ),
        (∀ u ∈ cbox (0 : Space d) (r₁ + η),
          |coarseMollification ρ (n : ℝ≥0)
              (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
              (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c'| ≤ G) →
        ∃ core : PolygonalTrace (Space d),
          NetAttaches (fun x => ENNReal.ofReal
              ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q).2).val x)) (zc i)
              ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
              (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
                ((fun x => zc i + x) '' s08Band (r₀ - η) (r₁ + η))) core
              (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (c' + G))) *
                (ENNReal.ofReal (Real.exp (ξ * (c' - G))))⁻¹)
              (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (c' + G))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (zc i) (Y (n - K) L) q.2))) ∧
          core.mass (fun x => ENNReal.ofReal
              ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q).2).val x)) ≤
            ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
              (ENNReal.ofReal (Real.exp (ξ * (c' + G))) *
                (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                  cellBudget K Mb (zc i) (Y (n - K) L) q.2)) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, hω⟩ :=
    s08_reference_net hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall
      hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, fun q hq => ?_, fun K Mb n L hKn hL ι _ zc => ?_⟩
  · obtain ⟨Cq, hCq, hbound⟩ := hmom q (by linarith)
    exact ⟨Cq, hCq, fun K Mb N L z hL =>
      (lintegral_cellBudget_rpow_le K Mb z (hYm N L) hq).trans (hbound N L hL)⟩
  · exact cell_net_copy_budget Kn ρ hKn zc hξ.le hη.le (hYm _ _)
      (fun y => (hω (n - K) L y hL).2) (fun y => (hω (n - K) L y hL).1)

end PositiveQMetric

#print axioms PositiveQMetric.convolutionVector_mem_coarseSub_orthogonal
#print axioms PositiveQMetric.coordLim_split_fine_indep
#print axioms PositiveQMetric.lintegral_rpow_le_of_prob
#print axioms PositiveQMetric.ae_fineRemainder_eq_coordLim
#print axioms PositiveQMetric.ae_copyDiff_eq_cellRemainder
#print axioms PositiveQMetric.measurePreserving_cellPoint
#print axioms PositiveQMetric.ae_cell_ref_eq_copyDiff
#print axioms PositiveQMetric.measurable_cellBudget
#print axioms PositiveQMetric.lintegral_cellBudget_rpow_le
#print axioms PositiveQMetric.cell_net_copy_budget
#print axioms PositiveQMetric.s08_cell_nets
