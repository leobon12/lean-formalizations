import PositiveQMetric.S09.BridgedNetIncrement
import PositiveQMetric.S09.BridgedConvActiveAE
import PositiveQMetric.S09.BridgedNetFubini

/-!
# One refresh at an active cell, convolution objective, with §8's cell net (bridged, SV-09.19)

`conv_active_increment_net`: the convolution analogue of `conv_inactive_increment` at an **active** cell:
refresh locality (`convRc_refresh_eqOn`) outside an open set `V` whose complement lies in the inner box
`obox v r₀`, the global surgery from a §8 net (`NetAttaches`, e.g. `cell_net_copy_budget`) through
`surgeryOut_of_netAttaches`, and `network_refresh_log_increment_gen`. The marks and the penalty sections
are passed through unchanged (they are the remaining inputs of SV-09.8–09.10 at a cell).
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **SV-09.19 at an active cell of the convolution objective, global surgery from a §8 net.** -/
theorem conv_active_increment_net (Kn : NoiseKernel d) {Rk : ℝ}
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
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) (hU : Vᶜ ⊆ obox v r₀)
    {A : Set (Space d)} {core : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hnet : NetAttaches (fun y => ENNReal.ofReal ((s06_fieldDensity ξ
      (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)) v r₀ r₁ A core coef Kmass)
    (hBg : coef * ∫⁻ y in G.graph.trace ∩ (cbox v r₁ \ obox v r₀), ENNReal.ofReal ((s06_fieldDensity ξ
      (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)
        ∂(Measure.hausdorffMeasure 1) + Kmass ≠ ⊤)
    (hA : A ⊆ T.ambient) (hAU : Disjoint A Vᶜ)
    (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞)
    (hB : ∀ i, B i ≠ ⊤)
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (SurgeryOut (G.mark i) v r₀ r₁ (A' i) (K' i).trace (fun y => ENNReal.ofReal ((s06_fieldDensity ξ
        (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)) (B i) ∧
        A' i ⊆ T.target i ∧ Disjoint (A' i) Vᶜ ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ⊆ T.coord i '' (K' i).trace))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i)
    (xs : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ) (hN : ∀ i, volume (Nset i) = 0)
    (hx : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → xs i t ∈ (G.mark i).trace ∧
      T.coord i (xs i t) = t ∧
      ∀ y ∈ (G.mark i).trace, T.coord i y = t →
        (s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
          (T.center i) α).val (xs i t) ≤
        (s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m n
          (T.center i) α).val y)
    (Eset J : Fin 2 → Set ℝ)
    (hEset : ∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧ xs i t ∈ obox v r₁})
    (hEm : ∀ i, MeasurableSet (Eset i)) (hEJ : ∀ i, Eset i ⊆ J i)
    (hJ : ∀ i, MeasurableSet (J i)) (hJfin : ∀ i, volume (J i) < ⊤)
    (hJpos : ∀ i, 0 < volume.real (J i)) {δ : ℝ}
    (hJδ : ∀ i, volume.real (J i) ≤ δ * (T.right i - T.left i))
    (Zc : Fin 2 → ℝ → ℝ) (hZcm : ∀ i, Measurable (Zc i)) (hZc0 : ∀ i, ∀ t ∈ J i, 0 ≤ Zc i t)
    (Aamp : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) (hAamp : ∀ i, 1 ≤ Aamp i)
    (htail : ∀ i, ∀ u ≥ 0, volume.real {t | t ∈ J i ∧ u < Zc i t} ≤
      volume.real (J i) * min 1 (Aamp i * Real.exp (-c * u)))
    (hcrossK : ∀ i, ∀ t ∈ J i, ∃ y ∈ (K' i).trace, T.coord i y = t ∧
      (s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update x S z'))).1 m n (T.center i) α).val y ≤ Zc i t) :
    ∃ dpen : Fin 2 → ℝ,
      (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
        (0 < volume.real (Eset i) / (T.right i - T.left i) →
          dpen i ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
            ((1 + Real.log (Aamp i)) +
              Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
        volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
      max (s06_logRatioF T ξ α m n Cs lam
          (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (Function.update x S z'))) -
        s06_logRatioF T ξ α m n Cs lam (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x))) 0 ≤
        Real.log (1 + ((coef * ∫⁻ y in G.graph.trace ∩ (cbox v r₁ \ obox v r₀),
            ENNReal.ofReal ((s06_fieldDensity ξ
              (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)
              ∂(Measure.hausdorffMeasure 1) + Kmass) + (B 0 + B 1)).toReal /
            networkF T (s06_fieldDensity ξ (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2)
              (fun i => s06_fieldBarrier (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).1 m
                n (T.center i) α) Cs lam) +
          lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val)) := by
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
  have hglob := surgeryOut_of_netAttaches G.graph G.graph_connected v hr _ hnet
  have hinc := network_refresh_log_increment_gen G (s06_fieldDensity ξ HX.2)
    (s06_fieldDensity ξ HX'.2) (fun i => s06_fieldBarrier HX.1 m n (T.center i) α)
    (fun i => s06_fieldBarrier HX'.1 m n (T.center i) α) Cs lam hε hnear v hr hU hwloc hZloc hBg
    hglob hA hAU A' K' B hB hmark hlong xs Nset hN hx Eset J hEset hEm hEJ hJ hJfin hJpos hJδ Zc hZcm
    hZc0 Aamp hc hAamp htail hcrossK
  obtain ⟨dpen, hd, hmain⟩ := hinc
  refine ⟨dpen, hd, ?_⟩
  rw [s06_logRatioF_sub]
  exact hmain

end PositiveQMetric

#print axioms PositiveQMetric.conv_active_increment_net
