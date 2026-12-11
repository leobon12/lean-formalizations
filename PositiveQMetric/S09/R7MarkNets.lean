import PositiveQMetric.S08.RefCrossOrthInput
import PositiveQMetric.S09.BridgedConvCross
import PositiveQMetric.S09.BridgedOrthUnif

/-!
# Round 7: §8's orthant nets at the cells **with the coordinate window** (mark nets at target faces)

The mark surgery at a cell needs a kept core whose `j`-projection (`j` the mark's coordinate) covers the
window `(v_j − r₁, v_j + r₁)` (refined: on `[left, right]`). `s08_cell_nets_orth_unif` drops §8's window
clause. Here it is carried:

* `cell_net_copy_budget_in_prop`: `cell_net_copy_budget_in` exporting that the cell core is the
  transported reference core (any property `Q` of the reference cores is kept), as
  `cell_net_copy_budget_prop` does for `NetAttaches`;
* `s08_reference_net_orth_unif_win`: PR-SV-08-d's `s08RefCrossOrthNetInput_holds` for finitely many
  templates and all signed orthants, uniform constants, one core per direction `j` with the window
  `(−r₁, r₁)` for `j ∉ clipped`;
* `s08_cell_nets_orth_unif_win`: the same at countably many cell centres of the copy space, window
  `(zc_j − 2^{-K} r₁, zc_j + 2^{-K} r₁)` for `j ∉ clipped`.

Since `T.target i` is the **closed** box `Osc.box`, these closed-orthant nets fit a target face directly
(`mark_surgery_of_netIn` with `O = zc + 2^{-K}·closed orthant`); no push is needed for marks.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **`cell_net_copy_budget_in` keeping a property of the reference core.** -/
theorem cell_net_copy_budget_in_prop (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    {ι : Type*} [Countable ι] (zc : ι → Space d) {ξ r₀ r₁ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {Ou : Set (Space d)} {coreR : Coord → PolygonalTrace (Space d)} {coef Bk : ℝ≥0∞}
    {Y : Coord → ℝ≥0∞}
    (hY : Measurable Y)
    (hnet : ∀ y : Coord, NetAttachesIn Ou
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x)))
      (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η) ∩ Ou) (coreR y) coef (Bk * Y y))
    (hmass : ∀ y : Coord, (coreR y).mass
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x))) ≤ Bk * Y y)
    {Q : PolygonalTrace (Space d) → Prop} (hQ : ∀ y, Q (coreR y)) :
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
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) * (Bk * cellBudget K Mb (zc i) Y p.2)) ∧
        ∃ c0 : PolygonalTrace (Space d), Q c0 ∧
          core = (c0.s09translate (zc i)).homothety (zc i) (dyadicScale (K : ℝ≥0)).2.ne' := by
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
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) * (Bk * cellBudget K Mb (zc i) Y p.2)) ∧
        ∃ c0 : PolygonalTrace (Space d), Q c0 ∧ core = (c0.s09translate (zc i)).homothety (zc i) hr.ne' := by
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
      NetAttachesIn.mono_budget hnetc ?_, hmassc.trans ?_, coreR (cellPoint K Mb z (h', p.2)), hQ _, rfl⟩
    · gcongr
    · calc ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (cellPoint K Mb z (h', p.2))).mass (fun x => ENNReal.ofReal
              (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) x))))
          ≤ ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (Bk * Y (cellPoint K Mb z (h', p.2)))) := by gcongr
        _ ≤ _ := by gcongr
  filter_upwards [ae_all_iff.2 key, hgoodAE] with p hp hgood
  exact ⟨hgood, hp⟩

/-- **PR-SV-08-d's orthant nets with window for finitely many templates and all orthants, uniform
constants (reference space).** -/
theorem s08_reference_net_orth_unif_win (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ιT : Type} [Fintype ιT] [Nonempty ιT] (r₀ r₁ η : ιT → ℝ) (hr₀ : ∀ t, 0 < r₀ t)
    (hr : ∀ t, r₀ t < r₁ t) (hη : ∀ t, 0 < η t) (hηr : ∀ t, η t ≤ r₀ t) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ιT → Finset (Fin d) → (Fin d → Bool) → Fin d → ℕ → ℕ → Coord →
        PolygonalTrace (Space d))
      (Y : ℕ → ℕ → Coord → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ y, Y N L y ^ q ∂stdP ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ t clipped sb j N L y, L₀ ≤ L →
        (core t clipped sb j N L y).mass
            (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x))) ≤
          ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y ∧
        NetAttachesIn (s08Orthant clipped (sgOf sb))
          (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x)))
          (0 : Space d) (r₀ t) (r₁ t)
          (s08Band (r₀ t - η t) (r₁ t + η t) ∩ s08Orthant clipped (sgOf sb))
          (core t clipped sb j N L y)
          (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ N * Real.exp (-(c * Real.log 2) * L)))
          (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y) ∧
        (j ∉ clipped → Ioo (-r₁ t) (r₁ t) ⊆ (fun x : Space d => x j) '' (core t clipped sb j N L y).trace) := by
  classical
  have H : ∀ o : ιT × Finset (Fin d) × (Fin d → Bool),
      S08RefCrossOrthNetInput Kn ρ ξ p R η₇ p₀ (r₀ o.1) (r₁ o.1) (η o.1) o.2.1 (sgOf o.2.2) :=
    fun o => s08RefCrossOrthNetInput_holds hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall (hr₀ o.1) (hr o.1) (hη o.1) (hηr o.1) (isSignVec_sgOf o.2.1 o.2.2)
  unfold S08RefCrossOrthNetInput at H
  choose L₀f Cf cf hL₀f hCf hcf coref Yf hYmf hmomf hωf using H
  obtain ⟨o₀⟩ : Nonempty (ιT × Finset (Fin d) × (Fin d → Bool)) := inferInstance
  set L₀ := Finset.univ.sup L₀f with hL₀def
  have hL₀le : ∀ o, L₀f o ≤ L₀ := fun o => Finset.le_sup (Finset.mem_univ o)
  set C := ∑ o, Cf o with hCdef
  have hCle : ∀ o, Cf o ≤ C := fun o =>
    Finset.single_le_sum (fun o _ => (hCf o).le) (Finset.mem_univ o)
  set c := Finset.univ.inf' Finset.univ_nonempty cf with hcdef
  have hcle : ∀ o, c ≤ cf o := fun o => Finset.inf'_le _ (Finset.mem_univ o)
  have hcpos : 0 < c := (Finset.lt_inf'_iff _).2 fun o _ => hcf o
  refine ⟨L₀, C, c, (hL₀f o₀).trans (hL₀le o₀), lt_of_lt_of_le (hCf o₀) (hCle o₀), hcpos,
    fun t clipped sb => coref (t, clipped, sb), fun N L y => ⨆ o, Yf o N L y,
    fun N L => Measurable.iSup fun o => hYmf o N L, ?_, ?_⟩
  · -- moments of the maximum
    intro q hq
    choose Cqf hCqf hbound using fun o => hmomf o q hq
    set S := ∑ o, Cqf o
    have hSle : ∀ o, Cqf o ≤ S := fun o =>
      Finset.single_le_sum (fun o _ => (hCqf o).le) (Finset.mem_univ o)
    have hcard : (0 : ℝ) < Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool)) := by
      exact_mod_cast Fintype.card_pos
    have hlog : 0 ≤ Real.log (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool))) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
    refine ⟨S + Real.log (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool))),
      by linarith [lt_of_lt_of_le (hCqf o₀) (hSle o₀)], fun N L hL => ?_⟩
    have hpt : ∀ y, (⨆ o, Yf o N L y) ^ q ≤ ∑ o, Yf o N L y ^ q := by
      intro y
      obtain ⟨o', ho'⟩ := Finite.exists_max (fun o => Yf o N L y)
      have : (⨆ o, Yf o N L y) = Yf o' N L y :=
        le_antisymm (iSup_le ho') (le_iSup (fun o => Yf o N L y) o')
      rw [this]
      exact Finset.single_le_sum (f := fun o => Yf o N L y ^ q) (fun _ _ => bot_le)
        (Finset.mem_univ o')
    have hL1 : (1 : ℝ) ≤ L := by
      have := (hL₀f o₀).trans ((hL₀le o₀).trans hL)
      exact_mod_cast this
    calc ∫⁻ y, (⨆ o, Yf o N L y) ^ q ∂stdP
        ≤ ∫⁻ y, ∑ o, Yf o N L y ^ q ∂stdP := lintegral_mono hpt
      _ = ∑ o, ∫⁻ y, Yf o N L y ^ q ∂stdP :=
          lintegral_finsetSum _ fun o _ => (hYmf o N L).pow_const q
      _ ≤ ∑ _o : (ιT × Finset (Fin d) × (Fin d → Bool)), ENNReal.ofReal (Real.exp (S * L)) := by
          refine Finset.sum_le_sum fun o _ => (hbound o N L ((hL₀le o).trans hL)).trans ?_
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (hSle o) (by positivity)
      _ = ENNReal.ofReal (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool)) * Real.exp (S * L)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp ((S + Real.log (Fintype.card
            (ιT × Finset (Fin d) × (Fin d → Bool)))) * L)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool)) : ℝ) * Real.exp (S * L) =
              Real.exp (Real.log (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool))) + S * L) := by
            rw [Real.exp_add, Real.exp_log hcard]
          rw [h1]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg hlog (sub_nonneg.2 hL1)]
  · intro t clipped sb j N L y hL
    obtain ⟨hm, hnet, hwin⟩ := hωf (t, clipped, sb) j N L y ((hL₀le _).trans hL)
    have hY : ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Yf (t, clipped, sb) N L y ≤
        ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * ⨆ o, Yf o N L y :=
      mul_le_mul_right (le_iSup (fun o => Yf o N L y) (t, clipped, sb)) _
    exact ⟨hm.trans hY, (NetAttachesIn.mono_budget hnet hY).mono_coef
      (coef_mono (hCle _) (hcle _) (hCf _).le), hwin⟩

/-- **§8's orthant nets with window at the cells, uniform over finitely many templates, all orthants and
directions.** -/
theorem s08_cell_nets_orth_unif_win (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ιT : Type} [Fintype ιT] [Nonempty ιT] (r₀ r₁ η : ιT → ℝ) (hr₀ : ∀ t, 0 < r₀ t)
    (hr : ∀ t, r₀ t < r₁ t) (hη : ∀ t, 0 < η t) (hηr : ∀ t, η t ≤ r₀ t) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L : ℕ), K ≤ n → L₀ ≤ L → ∀ {ι : Type} [Countable ι] (zc : ι → Space d),
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧ ∀ (t : ιT) (clipped : Finset (Fin d)) (sb : Fin d → Bool)
          (j : Fin d) (i : ι) (c' G : ℝ),
        (∀ u ∈ cbox (0 : Space d) (r₁ t + η t),
          |coarseMollification ρ (n : ℝ≥0)
              (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
              (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c'| ≤ G) →
        ∃ core : PolygonalTrace (Space d),
          NetAttachesIn (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
                ((fun x => zc i + x) '' s08Orthant clipped (sgOf sb))) (fun x => ENNReal.ofReal
              ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q).2).val x)) (zc i)
              ((dyadicScale (K : ℝ≥0)).1 * r₀ t) ((dyadicScale (K : ℝ≥0)).1 * r₁ t)
              (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
                ((fun x => zc i + x) '' (s08Band (r₀ t - η t) (r₁ t + η t) ∩
                  s08Orthant clipped (sgOf sb)))) core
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
                  cellBudget K Mb (zc i) (Y (n - K) L) q.2)) ∧
          (j ∉ clipped → Ioo (zc i j - (dyadicScale (K : ℝ≥0)).1 * r₁ t)
              (zc i j + (dyadicScale (K : ℝ≥0)).1 * r₁ t) ⊆
            (fun x : Space d => x j) '' core.trace) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, hω⟩ :=
    s08_reference_net_orth_unif_win hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall r₀ r₁ η hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, fun q hq => ?_, fun K Mb n L hKn hL ι _ zc => ?_⟩
  · obtain ⟨Cq, hCq, hbound⟩ := hmom q (by linarith)
    exact ⟨Cq, hCq, fun K Mb N L z hL =>
      (lintegral_cellBudget_rpow_le K Mb z (hYm N L) hq).trans (hbound N L hL)⟩
  · have hj : ∀ o : ιT × Finset (Fin d) × (Fin d → Bool) × Fin d,
        ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))), _ := fun o =>
      cell_net_copy_budget_in_prop Kn ρ hKn zc hξ.le (hη o.1).le (hYm _ _)
        (fun y => (hω o.1 o.2.1 o.2.2.1 o.2.2.2 (n - K) L y hL).2.1)
        (fun y => (hω o.1 o.2.1 o.2.2.1 o.2.2.2 (n - K) L y hL).1)
        (Q := fun c0 => o.2.2.2 ∉ o.2.1 →
          Ioo (-r₁ o.1) (r₁ o.1) ⊆ (fun x : Space d => x o.2.2.2) '' c0.trace)
        (fun y => (hω o.1 o.2.1 o.2.2.1 o.2.2.2 (n - K) L y hL).2.2)
    obtain ⟨t₀⟩ : Nonempty ιT := inferInstance
    filter_upwards [ae_all_iff.2 hj] with q hq
    refine ⟨(hq (t₀, ∅, fun _ => true, 0)).1, fun t clipped sb j i c' G hosc => ?_⟩
    obtain ⟨core', hnet, hm, c0, hQ, rfl⟩ := (hq (t, clipped, sb, j)).2 i c' G hosc
    exact ⟨_, hnet, hm, fun hjc => window_cell_core (zc i) (dyadicScale (K : ℝ≥0)).2 (hQ hjc)⟩

end PositiveQMetric

#print axioms PositiveQMetric.cell_net_copy_budget_in_prop
#print axioms PositiveQMetric.s08_reference_net_orth_unif_win
#print axioms PositiveQMetric.s08_cell_nets_orth_unif_win
