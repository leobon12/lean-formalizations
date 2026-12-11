import PositiveQMetric.S09.BridgedConvUSel

/-!
# §8's cell nets with a prescribed coordinate crossing (bridged; one named §8 input)

SV-09.8 needs, at a cell meeting a mark, a local core whose coordinate projection covers the window
`(v_j − 2^{-K} r₁, v_j + 2^{-K} r₁)` (blueprint: "Require the local core from Proposition 8.2 to contain this
crossing"). The landed §8 statement gives only `η/4`-density in the test band, so this file takes the
crossing as a named input at the unit scale of the reference model and transports it to every cell:

* `cell_net_copy_budget_prop`: `cell_net_copy_budget`, and the cell core is the affine image of a unit core
  having any property `Q` that all unit cores have;
* `window_cell_core`: the window transfers under `x ↦ v + 2^{-K}x`;
* `S08RefCrossNetInput` (**named input, owner §8**): `s08_reference_net` with one core per coordinate
  direction `j` containing a crossing `Ioo(−r₁, r₁) ⊆ (· j) '' core.trace`;
* **`s08_cell_nets_cross`**: `s08_cell_nets` with, at every cell and for every direction `j`, a net core
  covering the cell's window in direction `j`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **`cell_net_copy_budget` with a transported property of the unit cores.** -/
theorem cell_net_copy_budget_prop (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    {ι : Type*} [Countable ι] (zc : ι → Space d) {ξ r₀ r₁ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {coreR : Coord → PolygonalTrace (Space d)} {coef Bk : ℝ≥0∞} {Y : Coord → ℝ≥0∞}
    (hY : Measurable Y)
    (hnet : ∀ y : Coord, NetAttaches
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x)))
      (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (coreR y) coef (Bk * Y y))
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
      hnetc.mono_budget ?_, hmassc.trans ?_, ⟨_, hQ _, rfl⟩⟩
    · gcongr
    · calc ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (cellPoint K Mb z (h', p.2))).mass (fun x => ENNReal.ofReal
              (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) x))))
          ≤ ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (Bk * Y (cellPoint K Mb z (h', p.2)))) := by gcongr
        _ ≤ _ := by gcongr
  filter_upwards [ae_all_iff.2 key, hgoodAE] with p hp hgood
  exact ⟨hgood, hp⟩

omit [NeZero d] in
/-- **The window transfers to the cell.** -/
theorem window_cell_core {c0 : PolygonalTrace (Space d)} (z : Space d) {r : ℝ} (hr : 0 < r)
    {r₁ : ℝ} {j : Fin d} (hw : Ioo (-r₁) r₁ ⊆ (fun x : Space d => x j) '' c0.trace) :
    Ioo (z j - r * r₁) (z j + r * r₁) ⊆
      (fun x : Space d => x j) '' ((c0.s09translate z).homothety z hr.ne').trace := by
  intro t ht
  have hs : (t - z j) / r ∈ Ioo (-r₁) r₁ := by
    constructor
    · rw [lt_div_iff₀ hr]; linarith [ht.1]
    · rw [div_lt_iff₀ hr]; linarith [ht.2]
  obtain ⟨x, hx, hxs⟩ := hw hs
  refine ⟨blockHomothety z r (z + x), ?_, ?_⟩
  · rw [PolygonalTrace.trace_homothety, PolygonalTrace.trace_s09translate]
    exact ⟨z + x, ⟨x, hx, rfl⟩, rfl⟩
  · simp only at hxs ⊢
    rw [blockHomothety_apply]
    have : (z + x) j - z j = x j := by simp
    rw [this, hxs]
    field_simp
    ring

/-- **Named input (owner §8): Proposition 8.2 for the reference convolution model with a prescribed
coordinate crossing** (blueprint SV-09 "Inputs", item 7: "a prescribed buffered coordinate crossing";
SV-09.8: "Require the local core from Proposition 8.2 to contain this crossing … in the full interval").
It is `s08_reference_net`'s conclusion with one core per coordinate direction `j`, each containing a path
whose `j`-th coordinate covers `(−r₁, r₁)`. The landed statement has every clause except the last
(`η/4`-density only). -/
def S08RefCrossNetInput (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p : ℝ) (R : ℕ) (η₇ p₀ r₀ r₁ η : ℝ) :
    Prop :=
  ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
  ∃ (core : Fin d → ℕ → ℕ → Coord → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Coord → ℝ≥0∞),
    (∀ N L, Measurable (Y N L)) ∧
    (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
      ∫⁻ y, Y N L y ^ q ∂stdP ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
    ∀ (j : Fin d) (N L : ℕ) (y : Coord), L₀ ≤ L →
      (core j N L y).mass (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x))) ≤
        ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y ∧
      NetAttaches (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x)))
        (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (core j N L y)
        (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ N * Real.exp (-(c * Real.log 2) * L)))
        (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y) ∧
      Ioo (-r₁) r₁ ⊆ (fun x : Space d => x j) '' (core j N L y).trace

/-- **§8's cell nets with the prescribed crossing** (from `S08RefCrossNetInput`): `s08_cell_nets`, and at
every cell and for every direction `j`, the net core covers the cell's window
`(c_j − 2^{-K} r₁, c_j + 2^{-K} r₁)` in direction `j`. -/
theorem s08_cell_nets_cross (Kn : NoiseKernel d) (ρ : Mollifier d) {ξ p : ℝ} (hξ : 0 < ξ) {R : ℕ}
    {η₇ p₀ r₀ r₁ η : ℝ} (hη : 0 ≤ η) (hin : S08RefCrossNetInput Kn ρ ξ p R η₇ p₀ r₀ r₁ η) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L : ℕ), K ≤ n → L₀ ≤ L → ∀ {ι : Type} [Countable ι] (zc : ι → Space d),
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧ ∀ (i : ι) (j : Fin d) (c' G : ℝ),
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
                  cellBudget K Mb (zc i) (Y (n - K) L) q.2)) ∧
          Ioo (zc i j - (dyadicScale (K : ℝ≥0)).1 * r₁) (zc i j + (dyadicScale (K : ℝ≥0)).1 * r₁) ⊆
            (fun x : Space d => x j) '' core.trace := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, hω⟩ := hin
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, fun q hq => ?_, fun K Mb n L hKn hL ι _ zc => ?_⟩
  · obtain ⟨Cq, hCq, hbound⟩ := hmom q (by linarith)
    exact ⟨Cq, hCq, fun K Mb N L z hL =>
      (lintegral_cellBudget_rpow_le K Mb z (hYm N L) hq).trans (hbound N L hL)⟩
  · have hj : ∀ j : Fin d, ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))), _ :=
      fun j => cell_net_copy_budget_prop Kn ρ hKn zc hξ.le hη (hYm _ _)
        (fun y => (hω j (n - K) L y hL).2.1) (fun y => (hω j (n - K) L y hL).1)
        (Q := fun c0 => Ioo (-r₁) r₁ ⊆ (fun x : Space d => x j) '' c0.trace)
        (fun y => (hω j (n - K) L y hL).2.2)
    filter_upwards [ae_all_iff.2 hj] with q hq
    refine ⟨(hq ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩).1, fun i j c' G hosc => ?_⟩
    obtain ⟨core', hnet, hmass, c0, hQ, rfl⟩ := (hq j).2 i c' G hosc
    exact ⟨_, hnet, hmass, window_cell_core (zc i) (dyadicScale (K : ℝ≥0)).2 hQ⟩

end PositiveQMetric

#print axioms PositiveQMetric.cell_net_copy_budget_prop
#print axioms PositiveQMetric.window_cell_core
#print axioms PositiveQMetric.s08_cell_nets_cross
