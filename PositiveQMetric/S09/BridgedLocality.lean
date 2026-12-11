import PositiveQMetric.S09.BridgedSplitGen

/-!
# Refresh locality of the fine field per block (bridged, SV-09.1)

Refreshing the coordinates of one block `S` of the cell split changes the realized fields only on
the footprint of the block: if every point `(s, y)` of the block region with `s > 0` is at
distance at least `s R_κ` from `t` (`R_κ` a support radius of the kernel), the sharp kernel at `t`
is orthogonal to the block subspace (`sharpKernelMap_mem_regionSub_orthogonal`), so all the
coordinate partial sums at `t` are unchanged. On an open set of such points the continuous
realized fields of two good configurations that differ only in block `S` coincide
(`coordField_eqOn_of_orthogonal`, `cellRc_refresh_eqOn`).
-/

noncomputable section

open MeasureTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Every noise kernel has a support radius. -/
theorem exists_kernel_radius (Kn : NoiseKernel d) :
    ∃ Rk : ℝ, 0 < Rk ∧ ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0 := by
  obtain ⟨r, hr⟩ := Kn.2.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun v hv => ?_⟩
  by_contra h
  have hv' := hr (subset_tsupport _ h)
  rw [Metric.mem_closedBall, dist_zero_right] at hv'
  linarith [le_max_left r 0]

/-- **The sharp kernel at `t` does not see a region outside its footprint.** -/
theorem sharpKernelMap_mem_regionSub_orthogonal (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (k : ℕ) {t : Space d}
    {Rg : Set (ℝ × Space d)} (hfoot : ∀ p ∈ Rg, 0 < p.1 → p.1 * Rk ≤ ‖t - p.2‖) :
    sharpKernelMap Kn k t ∈ (regionSub d Rg)ᗮ := by
  rw [sharpKernelMap_eq_bandVec]
  apply mem_regionSub_orthogonal
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos two_pos _
  filter_upwards [HigherDimLFPP.coeFn_bandVec Kn.2 hpos 1 t] with p hp hpR
  rw [hp, HigherDimLFPP.bandKernel]
  by_cases hs : p.1 ∈ Ioo ((2 : ℝ) ^ (-(k : ℝ))) 1
  · rw [Set.indicator_of_mem hs, HigherDimLFPP.scaleKernel]
    have h1 : 0 < p.1 := hpos.trans hs.1
    have hz : Kn.1 (p.1⁻¹ • (t - p.2)) = 0 := by
      refine hK _ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, le_inv_mul_iff₀ h1]
      exact hfoot p hpR h1
    rw [hz, mul_zero]
  · rw [Set.indicator_of_notMem hs]

/-- **Field locality.** Two good configurations whose differing coordinates all carry vectors
orthogonal to the kernel at every point of an open set `V` give the same realized field on `V`. -/
theorem coordField_eqOn_of_orthogonal {v : ℕ → WhiteNoiseIndex d}
    {G : C(Space d, WhiteNoiseIndex d)} {y y' : Coord} (hy : CoordGood v G y)
    (hy' : CoordGood v G y') {V : Set (Space d)} (hV : IsOpen V)
    (h : ∀ i, y i ≠ y' i → ∀ t ∈ V, ⟪G t, v i⟫ = 0) :
    Set.EqOn (coordField v G y) (coordField v G y') V := by
  have hdense : Set.EqOn (coordField v G y) (coordField v G y') (V ∩ coordDense d) := by
    rintro x ⟨hxV, hxD⟩
    have e1 := coordExtend_apply_coe hy.2 ⟨x, hxD⟩
    have e2 := coordExtend_apply_coe hy'.2 ⟨x, hxD⟩
    change coordExtend _ ((⟨x, hxD⟩ : CoordPt d) : Space d) =
      coordExtend _ ((⟨x, hxD⟩ : CoordPt d) : Space d)
    rw [e1, e2]
    apply coordLim_congr
    intro i
    by_cases hi : y i = y' i
    · rw [hi]
    · rw [coordCoeff, h i hi x hxV, mul_zero, mul_zero]
  exact hdense.of_subset_closure (coordField v G y).continuous.continuousOn
    (coordField v G y').continuous.continuousOn Set.inter_subset_left
    (coordDense_dense.open_subset_closure_inter hV)

/-- The full coordinates of a cell-split configuration. -/
def cellConfig (d K Mb : ℕ) (h : Coord) (x : CellIdx d K Mb → Coord) : Coord :=
  splitEquiv.symm (h, blockMerge (cellEnum d K Mb) x)

/-- The full split sequence of the cell split. -/
def cellSplitBasis (d K Mb : ℕ) : ℕ → WhiteNoiseIndex d :=
  splitBasis (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb)

/-- Refreshing block `S` changes only coordinates carried by block-`S` vectors. -/
theorem cellConfig_update_ne {K Mb : ℕ} (h : Coord) (x : CellIdx d K Mb → Coord)
    (S : CellIdx d K Mb) (z' : Coord) (i : ℕ)
    (hi : cellConfig d K Mb h (Function.update x S z') i ≠ cellConfig d K Mb h x i) :
    cellSplitBasis d K Mb i ∈ regionSub d (cellRegion d K Mb S) := by
  classical
  simp only [cellConfig, splitEquiv_symm_apply] at hi
  rcases hs : splitIndex i with ⟨b, l⟩
  rw [hs] at hi
  fin_cases b
  · exact absurd rfl hi
  · have hS : (cellEnum d K Mb l).1 = S := by
      by_contra hne
      apply hi
      show Function.update x S z' (cellEnum d K Mb l).1 (cellEnum d K Mb l).2 =
        x (cellEnum d K Mb l).1 (cellEnum d K Mb l).2
      rw [Function.update_of_ne hne]
    have hb : cellSplitBasis d K Mb i = cellBasis d K Mb (cellEnum d K Mb l).1
        (cellEnum d K Mb l).2 := by
      simp [cellSplitBasis, splitBasis, hs, cellFineBasis]
    rw [hb, hS]
    exact (cellBasis_spec d K Mb).2.1 _ _

/-- **Refresh locality of the realized fields.** If the configurations before and after refreshing
block `S` are good, every realized field (`H_k` for all `k`, and the terminal field) is unchanged
on any open set `V` of points whose kernel footprint misses the block region. -/
theorem cellRc_refresh_eqOn (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) {K Mb n : ℕ} (h : Coord)
    (x : CellIdx d K Mb → Coord) (S : CellIdx d K Mb) (z' : Coord) {V : Set (Space d)}
    (hV : IsOpen V)
    (hfoot : ∀ t ∈ V, ∀ p ∈ cellRegion d K Mb S, 0 < p.1 → p.1 * Rk ≤ ‖t - p.2‖)
    (hgood : ∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k)
      (cellConfig d K Mb h x))
    (hgood' : ∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k)
      (cellConfig d K Mb h (Function.update x S z'))) :
    (∀ k, Set.EqOn ((cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update x S z'))).1 k)
      ((cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 k) V) ∧
    Set.EqOn (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))).2
      (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x)).2 V := by
  have horth : ∀ k, ∀ i, cellConfig d K Mb h (Function.update x S z') i ≠
      cellConfig d K Mb h x i → ∀ t ∈ V, ⟪sharpKernelMap Kn k t, cellSplitBasis d K Mb i⟫ = 0 :=
    fun k i hi t ht => Submodule.inner_left_of_mem_orthogonal (cellConfig_update_ne h x S z' i hi)
      (sharpKernelMap_mem_regionSub_orthogonal Kn hK k (hfoot t ht))
  exact ⟨fun k => coordField_eqOn_of_orthogonal (hgood' k) (hgood k) hV (horth k),
    coordField_eqOn_of_orthogonal (hgood' n) (hgood n) hV (horth n)⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_kernel_radius
#print axioms PositiveQMetric.sharpKernelMap_mem_regionSub_orthogonal
#print axioms PositiveQMetric.coordField_eqOn_of_orthogonal
#print axioms PositiveQMetric.cellRc_refresh_eqOn
