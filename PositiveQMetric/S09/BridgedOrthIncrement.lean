import PositiveQMetric.S09.BridgedConvActiveS08
import PositiveQMetric.S09.BridgedOrthCells

/-!
# SV-09.19 at active cells near the boundary: clipped-orthant cores (bridged, item 3)

`conv_active_increment_net_in`: `conv_active_increment_net` with §8's net attaching only arms inside a
region `O` (`NetAttachesIn`), given that the graph's band part lies in `O` (`surgeryOut_of_netAttachesIn`).

`conv_active_increment_s08_orth`: `conv_active_increment_s08` for the clipped-orthant §8 core
(`s08_cell_nets_orth`, from `proposition_8_2_orthant_borel_actual`, no named input), at a moved centre
(SV-08.11's face reduction) and with the band required in the ambient domain only inside the orthant.

`mark_surgery_of_netIn`: the mark surgery from an orthant net (item 1(a): the net region is
`band ∩ orthant`, which lies in `T.target i` when the orthant is the one of the target box's faces).
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **SV-09.19 at an active cell, global surgery from a §8 net attaching arms inside `O`.** -/
theorem conv_active_increment_net_in (Kn : NoiseKernel d) {Rk : ℝ}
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
    {A O : Set (Space d)} {core : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hnet : NetAttachesIn O (fun y => ENNReal.ofReal ((s06_fieldDensity ξ
      (convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x)).2).val y)) v r₀ r₁ A core coef Kmass)
    (hGO : G.graph.trace ∩ (cbox v r₁ \ obox v r₀) ⊆ O)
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
  have hglob := surgeryOut_of_netAttachesIn G.graph G.graph_connected v hr _ hnet hGO
  have hinc := network_refresh_log_increment_gen G (s06_fieldDensity ξ HX.2)
    (s06_fieldDensity ξ HX'.2) (fun i => s06_fieldBarrier HX.1 m n (T.center i) α)
    (fun i => s06_fieldBarrier HX'.1 m n (T.center i) α) Cs lam hε hnear v hr hU hwloc hZloc hBg
    hglob hA hAU A' K' B hB hmark hlong xs Nset hN hx Eset J hEset hEm hEJ hJ hJfin hJpos hJδ Zc hZcm
    hZc0 Aamp hc hAamp htail hcrossK
  obtain ⟨dpen, hd, hmain⟩ := hinc
  refine ⟨dpen, hd, ?_⟩
  rw [s06_logRatioF_sub]
  exact hmain


/-- **SV-09.19 at every active cell, clipped-orthant form (SV-08.11's ambient-face reduction).** Same as
`conv_active_increment_s08`, but the §8 net is the clipped-orthant one (`s08_cell_nets_orth`), the working
centre `vc z` of a cell may be moved off the cell centre by `≤ 2^{-K} sh` (the face reduction moves it onto
the face), and the band need only lie in the ambient domain inside the orthant: `band ∩ orthant ⊆ ambient`
and `ambient ∩ cbox(vc z, 2^{-K} r₁) ⊆ orthant`. The centres `vc` are chosen before the almost-sure
statement (countably many), the orthant `(clipped, sg)` is fixed.

*Caveat.* §8's net lies in the **closed** orthant and `T.ambient` is open: at a face of an open box the two
geometric hypotheses cannot both hold for a nonempty clipped set. Use `conv_active_increment_s08_face`
(`BridgedOrthFace.lean`, open orthant, net pushed off the face) there. -/
theorem conv_active_increment_s08_orth (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {sh : ℝ} (hbig : sh + (1 / 2 + RK + Rρ) < r₀ - η)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L m : ℕ), m ≤ K → K ≤ n → L₀ ≤ L →
      ∀ (x₀ : Space d) (Sbox Rosc : ℝ), r₁ + η + Rρ ≤ Rosc →
      ∀ (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d),
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧
        ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}), vc z ∈ Osc.box x₀ Sbox →
        (∀ j, |vc z j - cellCenter K z.1 j| ≤ (dyadicScale (K : ℝ≥0)).1 * sh) →
        ∀ (T : NetworkGeometry d) (α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
        0 ≤ ε → ∀ (G : MarkedPolygonalNetwork T),
        G.objective (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam ≤
          networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam + ε →
        blockHomothety (vc z) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => vc z + x) '' (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)) ⊆ T.ambient →
        T.ambient ∩ cbox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁) ⊆
          blockHomothety (vc z) (dyadicScale (K : ℝ≥0)).1 '' ((fun x => vc z + x) '' s08Orthant clipped sg) →
        ∀ (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞),
        (∀ i, B i ≠ ⊤) →
        (∀ i, (G.mark i).trace ∩ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀) = ∅ ∨
          (SurgeryOut (G.mark i) (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀)
              ((dyadicScale (K : ℝ≥0)).1 * r₁) (A' i) (K' i).trace
              (fun y => ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)) (B i) ∧
            A' i ⊆ T.target i ∧
            Disjoint (A' i) (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ∧
            Ioo ((vc z) (T.coordinate i) - (dyadicScale (K : ℝ≥0)).1 * r₁)
                ((vc z) (T.coordinate i) + (dyadicScale (K : ℝ≥0)).1 * r₁) ⊆
              T.coord i '' (K' i).trace)) →
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * r₁) ≤ T.right i - T.left i) →
        ∀ (xs : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ), (∀ i, volume (Nset i) = 0) →
        (∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → xs i t ∈ (G.mark i).trace ∧
          T.coord i (xs i t) = t ∧
          ∀ y ∈ (G.mark i).trace, T.coord i y = t →
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val (xs i t) ≤
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val y) →
        ∀ (Eset J : Fin 2 → Set ℝ),
        (∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧
          xs i t ∈ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁)}) →
        (∀ i, MeasurableSet (Eset i)) → (∀ i, Eset i ⊆ J i) →
        (∀ i, MeasurableSet (J i)) → (∀ i, volume (J i) < ⊤) →
        (∀ i, 0 < volume.real (J i)) → ∀ {δ : ℝ},
        (∀ i, volume.real (J i) ≤ δ * (T.right i - T.left i)) →
        ∀ (Zc : Fin 2 → ℝ → ℝ), (∀ i, Measurable (Zc i)) → (∀ i, ∀ t ∈ J i, 0 ≤ Zc i t) →
        ∀ (Aamp : Fin 2 → ℝ) {cp : ℝ}, 0 < cp → (∀ i, 1 ≤ Aamp i) →
        (∀ i, ∀ u ≥ 0, volume.real {t | t ∈ J i ∧ u < Zc i t} ≤
          volume.real (J i) * min 1 (Aamp i * Real.exp (-cp * u))) →
        (∀ i, ∀ t ∈ J i, ∃ y ∈ (K' i).trace, T.coord i y = t ∧
          (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val y ≤
            Zc i t) →
        ∃ dpen : Fin 2 → ℝ,
          (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
            (0 < volume.real (Eset i) / (T.right i - T.left i) →
              dpen i ≤ cp⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
                ((1 + Real.log (Aamp i)) +
                  Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
            volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
          max (s06_logRatioF T ξ α m n Cs lam (convNew Kn ρ Mb n K (some z) q) -
            s06_logRatioF T ξ α m n Cs lam (convOld Kn ρ Mb n K q)) 0 ≤
            Real.log (1 + ((ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 -
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))))⁻¹ *
                ∫⁻ y in G.graph.trace ∩ (cbox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
                    obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀)),
                  ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
                  ∂(Measure.hausdorffMeasure 1) +
              ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (vc z) (Y (n - K) L) q.2))) + (B 0 + B 1)).toReal /
              networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
                (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam) +
              lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val)) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hnets⟩ :=
    s08_cell_nets_orth hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall hr₀ hr
      hη hηr hsg
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, ?_⟩
  intro K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc vc
  -- finiteness of the cell budgets
  obtain ⟨C2, _, hm2⟩ := hmom 2 one_lt_two
  have hfin : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
        cellBudget K Mb (vc z) (Y (n - K) L) ω < ⊤ := by
    intro z
    have hmeas := measurable_cellBudget K Mb (vc z) (hYm (n - K) L)
    have hlt : ∫⁻ ω, cellBudget K Mb (vc z) (Y (n - K) L) ω ^ (2 : ℝ)
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm2 K Mb (n - K) L (vc z) hL)
    filter_upwards [ae_lt_top (hmeas.pow_const (2 : ℝ)) hlt] with ω hω
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos two_pos] at hω
    exact lt_irrefl _ hω
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hfin' : ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
        cellBudget K Mb (vc z) (Y (n - K) L) q.2 < ⊤ :=
    ae_of_ae_map hsnd.measurable.aemeasurable (by
      rw [hsnd.map_eq]; exact ae_all_iff.2 hfin)
  filter_upwards [hnets K Mb n L hKn hL vc, hfin'] with q hq hqfin
  obtain ⟨hgood, hnet⟩ := hq
  refine ⟨hgood, ?_⟩
  intro z hz hvc T α Cs lam ε hε G hnear hA hAO A' K' B hB hmark hlong xs Nset hN hx Eset J hEset hEm
    hEJ hJ hJfin hJpos δ hJδ Zc hZcm hZc0 Aamp cp hcp hAamp htail hcrossK
  set v := vc z with hv
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr0 : 0 < r := (dyadicScale (K : ℝ≥0)).2
  have hrK : r = rscale K := dyadicScale_nat K
  have hnK : (dyadicScale (n : ℝ≥0)).1 ≤ rscale K := by
    rw [dyadicScale_nat, rscale, rscale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
  set Xc := cellCoarseField Kn K Mb v q.1
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1
  have hosc := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn x₀ hRosc (by linarith) hz q.1
  obtain ⟨core, hcore, -⟩ := hnet z Xc Gq hosc
  -- the old density of the regularized realization is the one of `convRc`
  have e2 : (convOldFields Kn ρ Mb n K q).2 = (convOld Kn ρ Mb n K q).2 :=
    congrArg Prod.snd (convRcR_of_mem (n := n) _ hgood.2.1)
  rw [e2] at hcore
  -- the footprint lies in the inner boxes around the cell centre, hence around the moved centre
  have hfoot_in : ∀ {ρ' : ℝ}, r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < ρ' →
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox (cellCenter K z.1) ρ' := by
    intro ρ' h'
    rw [hrK] at h'
    exact convFree_compl_subset_obox hRK z h'
  have hsmallfoot : r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < r * (r₀ - η) - r * sh := by
    have h1 : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ r * Rρ := by
      rw [hrK]; exact mul_le_mul_of_nonneg_right hnK hRρ
    have h2 : r * (sh + (1 / 2 + RK + Rρ)) < r * (r₀ - η) := mul_lt_mul_of_pos_left hbig hr0
    nlinarith
  have hfoot' : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆
      obox v (r * (r₀ - η)) := by
    intro t ht j
    have h1 : |t j - cellCenter K z.1 j| < r * (r₀ - η) - r * sh := hfoot_in hsmallfoot ht j
    have h2 : |v j - cellCenter K z.1 j| ≤ r * sh := hvc j
    have h3 := abs_sub_le (t j) (cellCenter K z.1 j) (v j)
    rw [abs_sub_comm (cellCenter K z.1 j) (v j)] at h3
    linarith
  have hU : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox v (r * r₀) :=
    fun t ht i => lt_of_lt_of_le (hfoot' ht i)
      (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
  have hAU : Disjoint (blockHomothety v r '' ((fun x => v + x) ''
        (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)))
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ :=
    ((band_disjoint_obox v hr0).mono_left
      (Set.image_mono (Set.image_mono Set.inter_subset_left))).mono_right hfoot'
  have hGO : G.graph.trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)) ⊆
      blockHomothety v r '' ((fun x => v + x) '' s08Orthant clipped sg) :=
    fun y hy => hAO ⟨G.graph_subset hy.1, hy.2.1⟩
  have hBg : ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
        Real.exp (-(c * Real.log 2) * L)) *
      ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) * (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ *
      ∫⁻ y in G.graph.trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
        ∂(Measure.hausdorffMeasure 1) +
      ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) *
        (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
          cellBudget K Mb v (Y (n - K) L) q.2)) ≠ ⊤ := by
    have hinv : (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (by simpa using Real.exp_pos (ξ * (Xc - Gq)))
    have hband : ∫⁻ y in G.graph.trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
        ∂(Measure.hausdorffMeasure 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (G.density_mass_lt_top (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)).ne
        (lintegral_mono_set inter_subset_left)
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hinv) hband, ?_⟩
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hqfin z).ne))
  exact conv_active_increment_net_in Kn hK ρ hRρ hρ hmK T ξ α Cs lam q.1 (fun j => copyZ j q.2)
    (some z) (copyZ' (some z) q.2) (isOpen_convFree d K Mb RK _ (some z))
    (fun t ht => convFree_foot ht) hgood.1.1 (hgood.1.2 (some z)) hε G hnear v
    (mul_lt_mul_of_pos_left hr hr0) hU hcore hGO hBg hA hAU A' K' B hB hmark hlong xs Nset hN hx Eset J
    hEset hEm hEJ hJ hJfin hJpos hJδ Zc hZcm hZc0 Aamp hcp hAamp htail hcrossK

omit [NeZero d] in
/-- **Mark surgery from an orthant net (item 1(a)).** If the mark's band part lies in the net's arm
region `O` (e.g. `T.target i ∩ cbox ⊆ O` near a face of the target box), §8's orthant net gives the
mark's `SurgeryOut`, with cost dominated by the graph's band mass. At a face of the open target box
use `mark_surgery_push` (`BridgedOrthMarks.lean`) instead (closed-orthant net, see the caveat above). -/
theorem mark_surgery_of_netIn {T : NetworkGeometry d} (G : MarkedPolygonalNetwork T) (i : Fin 2)
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) (w : Space d → ℝ≥0∞) {A O : Set (Space d)}
    {Kc : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hnet : NetAttachesIn O w v r₀ r₁ A Kc coef Kmass)
    (hMO : T.target i ∩ cbox v r₁ ⊆ O) :
    SurgeryOut (G.mark i) v r₀ r₁ A Kc.trace w
        (coef * ∫⁻ x in (G.mark i).trace ∩ (cbox v r₁ \ obox v r₀), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass) ∧
      coef * ∫⁻ x in (G.mark i).trace ∩ (cbox v r₁ \ obox v r₀), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass ≤
        coef * ∫⁻ x in G.graph.trace ∩ (cbox v r₁ \ obox v r₀), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass :=
  ⟨surgeryOut_of_netAttachesIn _ (G.mark_connected i) v hr w hnet
      (fun _ hy => hMO ⟨G.mark_subset_target i hy.1, hy.2.1⟩),
    add_le_add (mul_le_mul' le_rfl (lintegral_mono_set
      (Set.inter_subset_inter_left _ (G.mark_subset_graph i)))) le_rfl⟩

end PositiveQMetric

#print axioms PositiveQMetric.conv_active_increment_net_in
#print axioms PositiveQMetric.conv_active_increment_s08_orth
#print axioms PositiveQMetric.mark_surgery_of_netIn
