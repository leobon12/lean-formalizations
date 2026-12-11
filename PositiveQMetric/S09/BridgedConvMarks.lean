import PositiveQMetric.S09.BridgedConvCross

/-!
# SV-09.19 at active cells with the marks' surgeries built in (bridged; named §8 input)

`conv_active_increment_cross`: `conv_active_increment_s08` with the §8 input
`S08RefCrossNetInput` (Proposition 8.2 with a prescribed coordinate crossing). The surgery data of the two
marks are no longer hypotheses: each mark meeting the cell's inner box is operated on with the cell's net
in its own coordinate direction (`mark_surgery_of_net`), whose core covers the cell's window
(`s08_cell_nets_cross`); the budgets are `B_i = coef·(mark band mass) + Kmass`. What remains as hypotheses
at a cell: the band inside `T.ambient` and inside `T.target i` for each mark meeting the inner box
(clipped-orthant cases), and the penalty-section data for the produced cores `K'`.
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

/-- **SV-09.19 at every active cell, marks' surgeries built in** (named §8 input
`S08RefCrossNetInput`). -/
theorem conv_active_increment_cross (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} {R : ℕ} {η₇ p₀ : ℝ}
    {r₀ r₁ η : ℝ} (hr : r₀ < r₁) (hη : 0 < η)
    (hbig : 1 / 2 + RK + Rρ < r₀ - η)
    (hin : S08RefCrossNetInput Kn ρ ξ p R η₇ p₀ r₀ r₁ η) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L m : ℕ), m ≤ K → K ≤ n → L₀ ≤ L →
      ∀ (x₀ : Space d) (Sbox Rosc : ℝ), r₁ + η + Rρ ≤ Rosc →
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧
        ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}), cellCenter K z.1 ∈ Osc.box x₀ Sbox →
        ∀ (T : NetworkGeometry d) (α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
        0 ≤ ε → ∀ (G : MarkedPolygonalNetwork T),
        G.objective (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam ≤
          networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam + ε →
        blockHomothety (cellCenter K z.1) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => cellCenter K z.1 + x) '' s08Band (r₀ - η) (r₁ + η)) ⊆ T.ambient →
        (∀ i, ((G.mark i).trace ∩ obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)).Nonempty →
          blockHomothety (cellCenter K z.1) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => cellCenter K z.1 + x) '' s08Band (r₀ - η) (r₁ + η)) ⊆ T.target i) →
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * r₁) ≤ T.right i - T.left i) →
        ∃ K' : Fin 2 → PolygonalTrace (Space d),
        (∀ i, Ioo ((cellCenter K z.1) (T.coordinate i) - (dyadicScale (K : ℝ≥0)).1 * r₁)
            ((cellCenter K z.1) (T.coordinate i) + (dyadicScale (K : ℝ≥0)).1 * r₁) ⊆
          T.coord i '' (K' i).trace) ∧
        (∀ i, (K' i).trace ⊆ blockHomothety (cellCenter K z.1) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => cellCenter K z.1 + x) '' s08Band (r₀ - η) (r₁ + η))) ∧
        ∀ (xs : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ), (∀ i, volume (Nset i) = 0) →
        (∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → xs i t ∈ (G.mark i).trace ∧
          T.coord i (xs i t) = t ∧
          ∀ y ∈ (G.mark i).trace, T.coord i y = t →
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val (xs i t) ≤
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val y) →
        ∀ (Eset J : Fin 2 → Set ℝ),
        (∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧
          xs i t ∈ obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁)}) →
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
                ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 -
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))))⁻¹ *
                ∫⁻ y in G.graph.trace ∩ (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
                    obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)),
                  ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
                  ∂(Measure.hausdorffMeasure 1) +
              ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (cellCenter K z.1) (Y (n - K) L) q.2))) + ((ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 -
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))))⁻¹ *
                ∫⁻ y in (G.mark 0).trace ∩ (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
                    obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)),
                  ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
                  ∂(Measure.hausdorffMeasure 1) +
              ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (cellCenter K z.1) (Y (n - K) L) q.2))) + (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 -
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))))⁻¹ *
                ∫⁻ y in (G.mark 1).trace ∩ (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
                    obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)),
                  ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
                  ∂(Measure.hausdorffMeasure 1) +
              ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (cellCenter K z.1) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (cellCenter K z.1) (Y (n - K) L) q.2))))).toReal /
              networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
                (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam) +
              lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val)) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hnets⟩ := s08_cell_nets_cross Kn ρ hξ hη.le hin
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, ?_⟩
  intro K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc
  -- finiteness of the cell budgets
  obtain ⟨C2, _, hm2⟩ := hmom 2 one_lt_two
  have hfin : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
        cellBudget K Mb (cellCenter K z.1) (Y (n - K) L) ω < ⊤ := by
    intro z
    have hmeas := measurable_cellBudget K Mb (cellCenter K z.1) (hYm (n - K) L)
    have hlt : ∫⁻ ω, cellBudget K Mb (cellCenter K z.1) (Y (n - K) L) ω ^ (2 : ℝ)
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm2 K Mb (n - K) L (cellCenter K z.1) hL)
    filter_upwards [ae_lt_top (hmeas.pow_const (2 : ℝ)) hlt] with ω hω
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos two_pos] at hω
    exact lt_irrefl _ hω
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hfin' : ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
        cellBudget K Mb (cellCenter K z.1) (Y (n - K) L) q.2 < ⊤ :=
    ae_of_ae_map hsnd.measurable.aemeasurable (by
      rw [hsnd.map_eq]; exact ae_all_iff.2 hfin)
  filter_upwards [hnets K Mb n L hKn hL (fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} =>
    cellCenter K z.1), hfin'] with q hq hqfin
  obtain ⟨hgood, hnet⟩ := hq
  refine ⟨hgood, ?_⟩
  intro z hz T α Cs lam ε hε G hnear hA hAt hlong
  set v := cellCenter K z.1 with hv
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr0 : 0 < r := (dyadicScale (K : ℝ≥0)).2
  have hrK : r = rscale K := dyadicScale_nat K
  have hnK : (dyadicScale (n : ℝ≥0)).1 ≤ rscale K := by
    rw [dyadicScale_nat, rscale, rscale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
  set Xc := cellCoarseField Kn K Mb v q.1
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1
  have hosc := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn x₀ hRosc (by linarith) hz q.1
  choose cores hcoreN hcoreM hcoreW using fun j : Fin d => hnet z j Xc Gq hosc
  have hcore := hcoreN (T.coordinate 0)
  -- the old density of the regularized realization is the one of `convRc`
  have e2 : (convOldFields Kn ρ Mb n K q).2 = (convOld Kn ρ Mb n K q).2 :=
    congrArg Prod.snd (convRcR_of_mem (n := n) _ hgood.2.1)
  rw [e2] at hcore hcoreN
  -- the footprint lies in the inner boxes
  have hfoot_in : ∀ {ρ' : ℝ}, r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < ρ' →
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox v ρ' := by
    intro ρ' h'
    rw [hrK] at h'
    exact convFree_compl_subset_obox hRK z h'
  have hsmallfoot : r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < r * (r₀ - η) := by
    have h1 : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ r * Rρ := by
      rw [hrK]; exact mul_le_mul_of_nonneg_right hnK hRρ
    have h2 : r * (1 / 2 + RK + Rρ) < r * (r₀ - η) := mul_lt_mul_of_pos_left hbig hr0
    nlinarith
  have hU : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox v (r * r₀) :=
    fun t ht i => lt_of_lt_of_le (hfoot_in hsmallfoot ht i)
      (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
  have hAU : Disjoint (blockHomothety v r '' ((fun x => v + x) '' s08Band (r₀ - η) (r₁ + η)))
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ :=
    (band_disjoint_obox v hr0).mono_right (hfoot_in hsmallfoot)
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
  set A := blockHomothety v r '' ((fun x => v + x) '' s08Band (r₀ - η) (r₁ + η)) with hAdef
  set w : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
    with hw
  have hcoef_ne : ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
        Real.exp (-(c * Real.log 2) * L)) *
      ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) * (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (by simpa using Real.exp_pos (ξ * (Xc - Gq))))
  have hKm_ne : ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) *
        (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
          cellBudget K Mb v (Y (n - K) L) q.2)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hqfin z).ne))
  have hBfin : ∀ i : Fin 2, ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
        Real.exp (-(c * Real.log 2) * L)) *
      ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) * (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ *
      ∫⁻ y in (G.mark i).trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)), w y
        ∂(Measure.hausdorffMeasure 1) +
      ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) *
        (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
          cellBudget K Mb v (Y (n - K) L) q.2)) ≠ ⊤ := by
    intro i
    have hband : ∫⁻ y in (G.mark i).trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)), w y
        ∂(Measure.hausdorffMeasure 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (G.density_mass_lt_top (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)).ne
        (lintegral_mono_set (inter_subset_left.trans (G.mark_subset_graph i)))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hcoef_ne hband, hKm_ne⟩
  have hmark : ∀ i : Fin 2, (G.mark i).trace ∩ obox v (r * r₀) = ∅ ∨
      (SurgeryOut (G.mark i) v (r * r₀) (r * r₁) A (cores (T.coordinate i)).trace w
        (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
            Real.exp (-(c * Real.log 2) * L)) *
          ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) * (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ *
          ∫⁻ y in (G.mark i).trace ∩ (cbox v (r * r₁) \ obox v (r * r₀)), w y
            ∂(Measure.hausdorffMeasure 1) +
          ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) *
            (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
              cellBudget K Mb v (Y (n - K) L) q.2))) ∧
        A ⊆ T.target i ∧
        Disjoint A (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ∧
        Ioo (v (T.coordinate i) - r * r₁) (v (T.coordinate i) + r * r₁) ⊆
          T.coord i '' (cores (T.coordinate i)).trace) := by
    intro i
    by_cases hne : ((G.mark i).trace ∩ obox v (r * r₀)).Nonempty
    · exact Or.inr ⟨(mark_surgery_of_net G i v (mul_lt_mul_of_pos_left hr hr0) w
        (hcoreN (T.coordinate i))).1, hAt i hne, hAU, hcoreW (T.coordinate i)⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
  refine ⟨fun i => cores (T.coordinate i), fun i => hcoreW (T.coordinate i),
    fun i => (hcoreN (T.coordinate i)).2.1, ?_⟩
  intro xs Nset hN hx Eset J hEset hEm hEJ hJ hJfin hJpos δ hJδ Zc hZcm hZc0 Aamp cp hcp hAamp htail
    hcrossK
  exact conv_active_increment_net Kn hK ρ hRρ hρ hmK T ξ α Cs lam q.1 (fun j => copyZ j q.2)
    (some z) (copyZ' (some z) q.2) (isOpen_convFree d K Mb RK _ (some z))
    (fun t ht => convFree_foot ht) hgood.1.1 (hgood.1.2 (some z)) hε G hnear v
    (mul_lt_mul_of_pos_left hr hr0) hU hcore hBg hA hAU (fun _ => A)
    (fun i => cores (T.coordinate i)) _ hBfin hmark hlong xs Nset hN hx Eset J
    hEset hEm hEJ hJ hJfin hJpos hJδ Zc hZcm hZc0 Aamp hcp hAamp htail hcrossK

end PositiveQMetric

#print axioms PositiveQMetric.conv_active_increment_cross
