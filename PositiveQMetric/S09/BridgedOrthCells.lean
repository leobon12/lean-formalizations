import PositiveQMetric.S09.BridgedOrthNet
import PositiveQMetric.S09.BridgedNetFubini

/-!
# §8's clipped-orthant nets at every cell of the copy space (bridged)

The orthant analogues of `s08_reference_net`, `cell_net_copy_budget` and `s08_cell_nets`:
`proposition_8_2_orthant_borel_actual` (no named input) once on the reference space gives, for a fixed
signed orthant `O = s08Orthant clipped sg`, reference cores in `band ∩ O` with `NetAttachesIn O`
(`s08_reference_net_orth`); transported to the cells of the copy space at countably many centres `zc i`
(`cell_net_copy_budget_in`, `s08_cell_nets_orth`): working region `zc i + 2^{-K}(band ∩ O)`, arms in
`zc i + 2^{-K} O`, same coefficient and `h`-free core budgets as the interior case.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem NetAttachesIn.mono_budget {O : Set (Space d)} {w : Space d → ℝ≥0∞} {v : Space d}
    {r₀ r₁ : ℝ} {A : Set (Space d)} {K : PolygonalTrace (Space d)} {coef B B' : ℝ≥0∞}
    (h : NetAttachesIn O w v r₀ r₁ A K coef B) (hB : B ≤ B') :
    NetAttachesIn O w v r₀ r₁ A K coef B' := by
  refine ⟨h.1, h.2.1, fun k P hP hPO => ?_⟩
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := h.2.2 k P hP hPO
  exact ⟨N, h1, h2, h3, h4, h5.trans (add_le_add le_rfl hB)⟩

/-- **Proposition 8.2 for a clipped orthant, once, on the reference space.** -/
theorem s08_reference_net_orth (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ℕ → ℕ → Coord → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Coord → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ y, Y N L y ^ q ∂stdP ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L y, L₀ ≤ L →
        (core N L y).mass (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x))) ≤
          ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y ∧
        NetAttachesIn (s08Orthant clipped sg)
          (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x)))
          (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg) (core N L y)
          (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ N * Real.exp (-(c * Real.log 2) * L)))
          (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, _, core, Y, _, _, _, _, hYm, hmom, hω⟩ :=
    proposition_8_2_orthant_borel_actual hd stdP isWhiteNoise_canonical Kn (refFine_spec Kn) ρ
      (refSharp_spec Kn) hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall hr₀ hr
      hη hηr hsg
  refine ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, fun N L y hL => ?_⟩
  obtain ⟨hcc, hcband, hcm, _, hnet, _⟩ := hω N L y hL
  exact ⟨hcm, netAttachesIn_of_s08 (s08PrelimitMetric ξ ρ (refFine Kn) N y)
    (sourceStationary ρ (refFine Kn) (N : ℝ≥0) y).continuous
    (s08PrelimitMetric_le_lfppDistOn ξ ρ (refFine Kn) N y) hcc hcband hnet⟩

/-- **§8's nets at the cells of the copy space, arms in a region (`NetAttachesIn`).** A.s. on the copy space,
`p ∈ convActiveGood` and at each of countably many centres `zc i`, whenever the coarse convolution stays
within `G` of `c` on the cell's working box, the old density has a net at the cell with coefficient
`coef · e^{2ξG}` and core budget `2^{-K} e^{ξ(c+G)} B · cellBudget ω` (a function of the copies only). -/
theorem cell_net_copy_budget_in (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    {ι : Type*} [Countable ι] (zc : ι → Space d) {ξ r₀ r₁ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {Ou : Set (Space d)} {coreR : Coord → PolygonalTrace (Space d)} {coef Bk : ℝ≥0∞}
    {Y : Coord → ℝ≥0∞}
    (hY : Measurable Y)
    (hnet : ∀ y : Coord, NetAttachesIn Ou
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x)))
      (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η) ∩ Ou) (coreR y) coef (Bk * Y y))
    (hmass : ∀ y : Coord, (coreR y).mass
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x))) ≤ Bk * Y y) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb ∧ ∀ (i : ι) (c G : ℝ),
      (∀ u ∈ cbox (0 : Space d) (r₁ + η),
        |coarseMollification ρ (n : ℝ≥0)
            (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)))
            (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c| ≤ G) →
      ∃ core : PolygonalTrace (Space d),
        NetAttachesIn (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 '' ((fun x => zc i + x) '' Ou))
            (fun x => ENNReal.ofReal
            ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) (zc i)
            ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
            (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
              ((fun x => zc i + x) '' (s08Band (r₀ - η) (r₁ + η) ∩ Ou))) core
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
        NetAttachesIn (blockHomothety (zc i) r '' ((fun x => zc i + x) '' Ou)) (fun x => ENNReal.ofReal
            ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x)) (zc i)
            (r * r₀) (r * r₁)
            (blockHomothety (zc i) r '' ((fun x => zc i + x) '' (s08Band (r₀ - η) (r₁ + η) ∩ Ou)))
            core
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
    have hband : s08Band (r₀ - η) (r₁ + η) ∩ Ou ⊆ cbox (0 : Space d) (r₁ + η) := by
      intro x hx i
      simpa using (hx.1.1 i).le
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
    obtain ⟨hnetc, hmassc⟩ := netAttachesIn_of_unit_affine
      (w := fun x => ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val x))
      (lo := ENNReal.ofReal (Real.exp (ξ * (c - G))))
      (hi := ENNReal.ofReal (Real.exp (ξ * (c + G)))) z hr hunit hband hbandW hlo hhi
      hlo0 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hY' : Y (cellPoint K Mb z (h', p.2)) ≤ cellBudget K Mb z Y p.2 := hh'Y
    refine ⟨((coreR (cellPoint K Mb z (h', p.2))).s09translate z).homothety z hr.ne',
      NetAttachesIn.mono_budget hnetc ?_, hmassc.trans ?_⟩
    · gcongr
    · calc ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (cellPoint K Mb z (h', p.2))).mass (fun x => ENNReal.ofReal
              (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) x))))
          ≤ ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (Bk * Y (cellPoint K Mb z (h', p.2)))) := by gcongr
        _ ≤ _ := by gcongr
  filter_upwards [ae_all_iff.2 key, hgoodAE] with p hp hgood
  exact ⟨hgood, hp⟩

/-- **§8 for a clipped orthant at every cell of the copy space, uniform constants, `h`-free core budgets with all moments.**
Proposition 8.2 (`proposition_8_2_net_actual`, no named input) applied once on the reference space; at
every depth pair `K ≤ n`, every `L ≥ L₀` and countably many centres, a.s. on the copy space the old
convolution density has §8's net at the cell (scale `2^{-K}`, band `(r₀, r₁)`), coefficient
`3 C R_{n-K} 2^{-cL} e^{2ξG}`, core budget `2^{-K} e^{ξ(c+G)} B_{n-K} · cellBudget ω`, and
`∫ cellBudget^q ≤ e^{C_q L}` for every `q > 1`. -/
theorem s08_cell_nets_orth (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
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
          NetAttachesIn (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
                ((fun x => zc i + x) '' s08Orthant clipped sg)) (fun x => ENNReal.ofReal
              ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q).2).val x)) (zc i)
              ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
              (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
                ((fun x => zc i + x) '' (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg))) core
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
    s08_reference_net_orth hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall
      hr₀ hr hη hηr hsg
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, fun q hq => ?_, fun K Mb n L hKn hL ι _ zc => ?_⟩
  · obtain ⟨Cq, hCq, hbound⟩ := hmom q (by linarith)
    exact ⟨Cq, hCq, fun K Mb N L z hL =>
      (lintegral_cellBudget_rpow_le K Mb z (hYm N L) hq).trans (hbound N L hL)⟩
  · exact cell_net_copy_budget_in Kn ρ hKn zc hξ.le hη.le (hYm _ _)
      (fun y => (hω (n - K) L y hL).2) (fun y => (hω (n - K) L y hL).1)

end PositiveQMetric

#print axioms PositiveQMetric.s08_reference_net_orth
#print axioms PositiveQMetric.cell_net_copy_budget_in
#print axioms PositiveQMetric.s08_cell_nets_orth
