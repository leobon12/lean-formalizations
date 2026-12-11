import PositiveQMetric.S09.BridgedCellReg
import PositiveQMetric.S09.BridgedPointwise

/-!
# Inactive cells on the actual configurations (bridged, SV-09.19, per-ε clause, part)

For the cell split, refreshing the coordinates of one cell `S` changes the realized fields only on the
cell's kernel footprint (`cellRc_refresh_eqOn`), and never changes the coarse fields `H_k`, `k ≤ K`
(`coarse_field_indepG`). The barriers of (5.9) read `H_{m+j}` on the network and `H_m` at the two
centers, with `m ≤ K`; so on any open set `V` outside the footprint, the density and both barriers of
the refreshed configuration equal the old ones. If an `ε`-near-minimizing marked network of the old
configuration lies in `V`, the refresh increases `log(F/Cₙ)` by at most `log(1 + ε/(2Cₙ))`
(`cell_inactive_increment`, from `inactive_block_increment_le`).
-/

noncomputable section

open MeasureTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The coarse fields of the cell split do not see the fine coordinates. -/
theorem cellRc_coarse_eq (Kn : NoiseKernel d) {K Mb n k : ℕ} (hk : k ≤ K) (h f f' : Coord) :
    (cellRc Kn Mb n K (h, f)).1 k = (cellRc Kn Mb n K (h, f')).1 k :=
  coarse_field_indepG (cellSplit_spec d K Mb) Kn hk h f f'

theorem s06_logRatioF_sub (T : NetworkGeometry d) (ξ α : ℝ) (m n : ℕ) (C : Scale)
    (lam : NetworkPenaltyParameter) (HX HX' : (ℕ → C(Space d, ℝ)) × C(Space d, ℝ)) :
    s06_logRatioF T ξ α m n C lam HX' - s06_logRatioF T ξ α m n C lam HX =
      Real.log (s06_fieldF T ξ α HX'.1 HX'.2 m n C lam) -
        Real.log (s06_fieldF T ξ α HX.1 HX.2 m n C lam) := by
  have hC : 0 < C.val := C.property
  have h1 := networkF_pos T (s06_fieldDensity ξ HX.2)
    (fun i => s06_fieldBarrier HX.1 m n (T.center i) α) C lam
  have h2 := networkF_pos T (s06_fieldDensity ξ HX'.2)
    (fun i => s06_fieldBarrier HX'.1 m n (T.center i) α) C lam
  unfold s06_logRatioF s06_fieldF
  rw [Real.log_div h2.ne' hC.ne', Real.log_div h1.ne' hC.ne']
  ring

/-- **Inactive cell.** If the old configuration and the configuration with cell `S` refreshed are
good, `V` is an open set outside the kernel footprint of the cell, and an `ε`-near-minimizing marked
network of the old configuration lies in `V`, the refresh raises `log(F/Cₙ)` by at most
`log(1 + ε/(2Cₙ))`. -/
theorem cell_inactive_increment (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) {K Mb n m : ℕ} (hmK : m ≤ K)
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter)
    (h : Coord) (x : CellIdx d K Mb → Coord) (S : CellIdx d K Mb) (z' : Coord)
    {V : Set (Space d)} (hV : IsOpen V)
    (hfoot : ∀ t ∈ V, ∀ p ∈ cellRegion d K Mb S, 0 < p.1 → p.1 * Rk ≤ ‖t - p.2‖)
    (hgood : ∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k)
      (cellConfig d K Mb h x))
    (hgood' : ∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k)
      (cellConfig d K Mb h (Function.update x S z')))
    {ε : ℝ} (hε : 0 ≤ ε) (G : MarkedPolygonalNetwork T)
    (hnear : G.objective (s06_fieldDensity ξ (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
      (fun i => s06_fieldBarrier (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
        (T.center i) α) Cs lam ≤
      networkF T (s06_fieldDensity ξ (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
        (fun i => s06_fieldBarrier (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
          (T.center i) α) Cs lam + ε)
    (hGV : G.graph.trace ⊆ V) :
    max (s06_logRatioF T ξ α m n Cs lam
        (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))) -
      s06_logRatioF T ξ α m n Cs lam (cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x))) 0 ≤
      Real.log (1 + ε / (2 * Cs.val)) := by
  set HX := cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) x) with hHX
  set HX' := cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))
    with hHX'
  obtain ⟨hHk, hXn⟩ := cellRc_refresh_eqOn (n := n) Kn hK h x S z' hV hfoot hgood hgood'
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
      congrArg (fun F : C(Space d, ℝ) => F (T.center i)) (cellRc_coarse_eq Kn hmK h _ _)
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

#print axioms PositiveQMetric.cell_inactive_increment
