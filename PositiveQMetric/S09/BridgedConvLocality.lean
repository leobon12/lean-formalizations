import PositiveQMetric.S09.BridgedConvAssembly
import PositiveQMetric.S09.BridgedInactive

/-!
# Refresh locality and inactive cells for the convolution objective (bridged)

* `convKernelMap_mem_regionSub_orthogonal`: the convolution kernel at `t` is orthogonal to a region whose
  points `(s, y)` satisfy `s R_κ + 2^{-n} R_ρ ≤ |t − y|` (the test function of `Xₙ(t)` is supported in
  the ball of radius `2^{-n} R_ρ` about `t`).
* `convRc_refresh_eqOn`: refreshing one cell leaves every realized field (sharp and convolution)
  unchanged on any open set outside the cell's footprint, for good configurations.
* `conv_inactive_increment`: an inactive cell raises `log(F/Cₙ)` of the convolution objective by at
  most `log(1 + ε/(2Cₙ))`.
-/

noncomputable section

open MeasureTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **The convolution kernel does not see a region outside its footprint.** -/
theorem convKernelMap_mem_regionSub_orthogonal (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ) (n : ℕ) {t : Space d}
    {Rg : Set (ℝ × Space d)}
    (hfoot : ∀ p ∈ Rg, 0 < p.1 →
      p.1 * Rk + (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ ‖t - p.2‖) :
    convKernelMap Kn ρ n t ∈ (regionSub d Rg)ᗮ := by
  apply mem_regionSub_orthogonal
  set ε := dyadicScale (n : ℝ≥0) with hεdef
  have hε0 : 0 < ε.1 := ε.2
  filter_upwards [(KernelBand.memLp_wnsFn_fine Kn (zero_lt_one : (0 : ℝ) < 1)
    (mollifierTest ρ ε t)).coeFn_toLp] with p hp hpR
  change ((KernelBand.memLp_wnsFn_fine Kn (zero_lt_one : (0 : ℝ) < 1)
    (mollifierTest ρ ε t)).toLp _ : ℝ × Space d → ℝ) p = 0
  rw [hp, KernelBand.wnsFn]
  by_cases ht : p.1 ∈ Ioo 0 1
  · rw [indicator_of_mem ht, KernelBand.wnsConv]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    change HigherDimLFPP.scaleKernel Kn.1 p.1 (z - p.2) * mollifierTest ρ ε t z = 0
    by_cases hz : mollifierTest ρ ε t z = 0
    · rw [hz, mul_zero]
    · have hρz : (ρ.1 : Space d → ℝ) (ε.1⁻¹ • (t - z)) ≠ 0 := by
        intro h0
        apply hz
        rw [mollifierTest_apply, h0, mul_zero]
      have hmem := hρ (subset_tsupport _ hρz)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hε0, inv_mul_le_iff₀ hε0] at hmem
      have htri : ‖t - p.2‖ ≤ ‖t - z‖ + ‖z - p.2‖ := by
        have := norm_add_le (t - z) (z - p.2)
        rwa [sub_add_sub_cancel] at this
      have hf := hfoot p hpR ht.1
      have hfar : Rk * p.1 ≤ ‖z - p.2‖ := by
        nlinarith
      rw [HigherDimLFPP.scaleKernel_eq_zero_of_le hK ht.1 hfar, zero_mul]
  · rw [indicator_of_notMem ht]

/-- **Refresh locality of every realized field (convolution objective).** -/
theorem convRc_refresh_eqOn (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ) {K Mb n : ℕ} (h : Coord)
    (x : CellIdx d K Mb → Coord) (S : CellIdx d K Mb) (z' : Coord) {V : Set (Space d)}
    (hV : IsOpen V)
    (hfoot : ∀ t ∈ V, ∀ p ∈ cellRegion d K Mb S, 0 < p.1 →
      p.1 * Rk + (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ ‖t - p.2‖)
    (hgood : ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellConfig d K Mb h x))
    (hgood' : ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellConfig d K Mb h (Function.update x S z'))) :
    (∀ k, Set.EqOn ((convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update x S z'))).1 k)
      ((convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 k) V) ∧
    Set.EqOn (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))).2
      (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2 V := by
  have hεRρ : 0 ≤ (dyadicScale (n : ℝ≥0)).1 * Rρ := mul_nonneg (dyadicScale (n : ℝ≥0)).2.le hRρ
  have hsharp : ∀ k, ∀ i, cellConfig d K Mb h (Function.update x S z') i ≠
      cellConfig d K Mb h x i → ∀ t ∈ V, ⟪sharpKernelMap Kn k t, cellSplitBasis d K Mb i⟫ = 0 :=
    fun k i hi t ht => Submodule.inner_left_of_mem_orthogonal (cellConfig_update_ne h x S z' i hi)
      (sharpKernelMap_mem_regionSub_orthogonal Kn hK k
        (fun p hp hp0 => le_trans (le_add_of_nonneg_right hεRρ) (hfoot t ht p hp hp0)))
  have hconv : ∀ i, cellConfig d K Mb h (Function.update x S z') i ≠
      cellConfig d K Mb h x i → ∀ t ∈ V, ⟪convKernelMap Kn ρ n t, cellSplitBasis d K Mb i⟫ = 0 :=
    fun i hi t ht => Submodule.inner_left_of_mem_orthogonal (cellConfig_update_ne h x S z' i hi)
      (convKernelMap_mem_regionSub_orthogonal Kn hK ρ hρ n (hfoot t ht))
  exact ⟨fun k => coordField_eqOn_of_orthogonal (hgood' (Sum.inl k)) (hgood (Sum.inl k)) hV
      (hsharp k),
    coordField_eqOn_of_orthogonal (hgood' (Sum.inr n)) (hgood (Sum.inr n)) hV hconv⟩

/-- The coarse fields of the convolution split do not see the fine coordinates. -/
theorem convRc_coarse_eq (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n k : ℕ} (hk : k ≤ K)
    (h f f' : Coord) :
    (convRc Kn ρ Mb n K (h, f)).1 k = (convRc Kn ρ Mb n K (h, f')).1 k :=
  coarse_field_indepG (cellSplit_spec d K Mb) Kn hk h f f'

/-- **Inactive cell, convolution objective.** -/
theorem conv_inactive_increment (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ) {K Mb n m : ℕ} (hmK : m ≤ K)
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter)
    (h : Coord) (x : CellIdx d K Mb → Coord) (S : CellIdx d K Mb) (z' : Coord)
    {V : Set (Space d)} (hV : IsOpen V)
    (hfoot : ∀ t ∈ V, ∀ p ∈ cellRegion d K Mb S, 0 < p.1 →
      p.1 * Rk + (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ ‖t - p.2‖)
    (hgood : ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellConfig d K Mb h x))
    (hgood' : ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellConfig d K Mb h (Function.update x S z')))
    {ε : ℝ} (hε : 0 ≤ ε) (G : MarkedPolygonalNetwork T)
    (hnear : G.objective
      (s06_fieldDensity ξ (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
      (fun i => s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
        (T.center i) α) Cs lam ≤
      networkF T (s06_fieldDensity ξ (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
        (fun i => s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
          (T.center i) α) Cs lam + ε)
    (hGV : G.graph.trace ⊆ V) :
    max (s06_logRatioF T ξ α m n Cs lam
        (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))) -
      s06_logRatioF T ξ α m n Cs lam (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x))) 0 ≤
      Real.log (1 + ε / (2 * Cs.val)) := by
  obtain ⟨hHk, hXn⟩ := convRc_refresh_eqOn (n := n) Kn hK ρ hRρ hρ h x S z' hV hfoot hgood hgood'
  set HX := convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x) with hHX
  set HX' := convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))
    with hHX'
  have hwloc : ∀ y ∉ Vᶜ, (s06_fieldDensity ξ HX'.2).val y = (s06_fieldDensity ξ HX.2).val y := by
    intro y hy
    rw [Set.notMem_compl_iff] at hy
    change Real.exp (ξ * HX'.2 y) = Real.exp (ξ * HX.2 y)
    rw [hXn hy]
  have hZloc : ∀ i, ∀ y ∉ Vᶜ, (s06_fieldBarrier HX'.1 m n (T.center i) α).val y =
      (s06_fieldBarrier HX.1 m n (T.center i) α).val y := by
    intro i y hy
    rw [Set.notMem_compl_iff] at hy
    change s06_barrier (fun k => ⇑(HX'.1 k)) m n (T.center i) α y =
      s06_barrier (fun k => ⇑(HX.1 k)) m n (T.center i) α y
    unfold s06_barrier
    congr 1
    funext j
    have e1 : HX'.1 (m + j) y = HX.1 (m + j) y := hHk (m + j) hy
    have e2 : HX'.1 m (T.center i) = HX.1 m (T.center i) :=
      congrArg (fun F : C(Space d, ℝ) => F (T.center i)) (convRc_coarse_eq Kn ρ hmK h _ _)
    show max (HX'.1 (m + j) y - HX'.1 m (T.center i) - α * (j : ℝ) * Real.log 2) 0 =
      max (HX.1 (m + j) y - HX.1 m (T.center i) - α * (j : ℝ) * Real.log 2) 0
    rw [e1, e2]
  have hdisj : Disjoint G.graph.trace Vᶜ := Set.disjoint_compl_right_iff_subset.2 hGV
  have hinc := inactive_block_increment_le G (s06_fieldDensity ξ HX.2) (s06_fieldDensity ξ HX'.2)
    (fun i => s06_fieldBarrier HX.1 m n (T.center i) α)
    (fun i => s06_fieldBarrier HX'.1 m n (T.center i) α) Cs lam hε hnear hdisj hwloc hZloc
  rw [s06_logRatioF_sub]
  exact hinc

end PositiveQMetric

#print axioms PositiveQMetric.convKernelMap_mem_regionSub_orthogonal
#print axioms PositiveQMetric.convRc_refresh_eqOn
#print axioms PositiveQMetric.conv_inactive_increment
