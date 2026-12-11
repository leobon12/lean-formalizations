import PositiveQMetric.S09.BridgedConvMarks

/-!
# The crossing-barrier data of a penalty section at an active cell (bridged)

For the penalty-section hypotheses of `conv_active_increment_net` at a cell whose core `K'` covers the
cell window `J = (v_j − w, v_j + w)` (`conv_active_increment_cross`), a **constant** crossing barrier works:
`Zc ≡ M := sup_{K'} (new barrier) ≥ 0`, `Aamp = e^{M}`, `cp = 1`, `δ ≥ 2w/|I|`.

* `penalty_data_const`: all of `hJ, hJfin, hJpos, hJδ, hZcm, hZc0, hAamp, htail, hcrossK` for this choice;
* `eset_subset_window`: `Eset ⊆ J` when the section has `coord (xs t) = t` on `I`.

The penalty is then `d ≤ x((1 + M) + log(δ/x))`, `x = |Eset|/|I|`; what item 2 still needs is the
measurable minimizing section `xs` and the moments of `M` (the coefficient `P_S ≥ 1 + M`).
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **Constant crossing-barrier data.** -/
theorem penalty_data_const {d : ℕ} {T : NetworkGeometry d} (i : Fin 2) (Kc : PolygonalTrace (Space d))
    (f : Space d → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {a w δ : ℝ} (hw : 0 < w)
    (hwin : Ioo (a - w) (a + w) ⊆ T.coord i '' Kc.trace)
    (hδ : 2 * w ≤ δ * (T.right i - T.left i)) :
    MeasurableSet (Ioo (a - w) (a + w)) ∧ volume (Ioo (a - w) (a + w)) < ⊤ ∧
      0 < volume.real (Ioo (a - w) (a + w)) ∧
      volume.real (Ioo (a - w) (a + w)) ≤ δ * (T.right i - T.left i) ∧
      Measurable (fun _ : ℝ => sSup (f '' Kc.trace)) ∧
      (∀ t ∈ Ioo (a - w) (a + w), 0 ≤ sSup (f '' Kc.trace)) ∧
      1 ≤ Real.exp (sSup (f '' Kc.trace)) ∧
      (∀ u ≥ 0, volume.real {t | t ∈ Ioo (a - w) (a + w) ∧ u < sSup (f '' Kc.trace)} ≤
        volume.real (Ioo (a - w) (a + w)) *
          min 1 (Real.exp (sSup (f '' Kc.trace)) * Real.exp (-1 * u))) ∧
      (∀ t ∈ Ioo (a - w) (a + w), ∃ y ∈ Kc.trace, T.coord i y = t ∧ f y ≤ sSup (f '' Kc.trace)) := by
  have hbdd : BddAbove (f '' Kc.trace) := (Kc.isCompact_trace.image hf).bddAbove
  have hne : (Kc.trace).Nonempty := by
    obtain ⟨y, hy, -⟩ := hwin (show a ∈ Ioo (a - w) (a + w) from ⟨by linarith, by linarith⟩)
    exact ⟨y, hy⟩
  have hM0 : 0 ≤ sSup (f '' Kc.trace) := by
    obtain ⟨y, hy⟩ := hne
    exact (hf0 y).trans (le_csSup hbdd ⟨y, hy, rfl⟩)
  have hvol : volume.real (Ioo (a - w) (a + w)) = 2 * w := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
  refine ⟨measurableSet_Ioo, measure_Ioo_lt_top, by rw [hvol]; linarith, by rw [hvol]; exact hδ,
    measurable_const, fun _ _ => hM0, Real.one_le_exp hM0, ?_, ?_⟩
  · intro u hu
    by_cases hlt : u < sSup (f '' Kc.trace)
    · have hset : {t | t ∈ Ioo (a - w) (a + w) ∧ u < sSup (f '' Kc.trace)} = Ioo (a - w) (a + w) := by
        ext t; simp [hlt]
      rw [hset]
      have h1 : 1 ≤ Real.exp (sSup (f '' Kc.trace)) * Real.exp (-1 * u) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      rw [min_eq_left h1, mul_one]
    · have hset : {t | t ∈ Ioo (a - w) (a + w) ∧ u < sSup (f '' Kc.trace)} = ∅ := by
        ext t; simp [hlt]
      rw [hset, measureReal_empty]
      exact mul_nonneg measureReal_nonneg (le_min zero_le_one (by positivity))
  · intro t ht
    obtain ⟨y, hy, hyt⟩ := hwin ht
    exact ⟨y, hy, hyt, le_csSup hbdd ⟨y, hy, rfl⟩⟩

/-- **The section's exceptional set lies in the window.** -/
theorem eset_subset_window {d : ℕ} {T : NetworkGeometry d} (i : Fin 2) (xs : ℝ → Space d)
    (v : Space d) {w : ℝ} (hxs : ∀ t ∈ Icc (T.left i) (T.right i), T.coord i (xs t) = t) :
    {t | t ∈ Icc (T.left i) (T.right i) ∧ xs t ∈ HigherDimLFPP.DGZ.obox v w} ⊆
      Ioo (v (T.coordinate i) - w) (v (T.coordinate i) + w) := by
  rintro t ⟨ht, hx⟩
  have h := abs_lt.mp (hx (T.coordinate i))
  have hc : xs t (T.coordinate i) = t := hxs t ht
  rw [hc] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

variable {d : ℕ} [NeZero d]

/-- **SV-09.19 at every active cell from the named §8 input, marks and crossing barriers built in.**
Remaining cell data: the band inside `T.ambient` and inside `T.target i` (clipped orthants), and a section
`xs` of each mark minimizing the old barrier off a null set with `coord (xs t) = t`. The penalty bound is
`d_i ≤ x_i((1 + M_i) + log(δ/x_i))`, `M_i = sup_{K'_i}` (new barrier). -/
theorem conv_active_increment_sec (Kn : NoiseKernel d) (ρ : Mollifier d)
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
        (∀ i, ∀ t ∈ Icc (T.left i) (T.right i), T.coord i (xs i t) = t) →
        ∀ (Eset : Fin 2 → Set ℝ),
        (∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧
          xs i t ∈ obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁)}) →
        (∀ i, MeasurableSet (Eset i)) → ∀ {δ : ℝ},
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * r₁) ≤ δ * (T.right i - T.left i)) →
        ∃ dpen : Fin 2 → ℝ,
          (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
            (0 < volume.real (Eset i) / (T.right i - T.left i) →
              dpen i ≤ (1 : ℝ)⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
                ((1 + Real.log (Real.exp (sSup ((fun y =>
                  (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val y) ''
                    (K' i).trace)))) +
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
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hmain⟩ :=
    conv_active_increment_cross Kn ρ hK hRK hRρ hρ hξ hr hη hbig hin
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, ?_⟩
  intro K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc
  filter_upwards [hmain K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc] with q hq
  refine ⟨hq.1, ?_⟩
  intro z hz T α Cs lam ε hε G hnear hA hAt hlong
  obtain ⟨K', hwin, hsub, hrest⟩ := hq.2 z hz T α Cs lam hε G hnear hA hAt hlong
  refine ⟨K', hwin, hsub, ?_⟩
  intro xs Nset hN hx hxc Eset hEset hEm δ hδ
  have hr1 : 0 < r₁ := by linarith
  have hw : 0 < (dyadicScale (K : ℝ≥0)).1 * r₁ := mul_pos (dyadicScale (K : ℝ≥0)).2 hr1
  have hP := fun i : Fin 2 => penalty_data_const (T := T) i (K' i)
    (fun y => (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val y)
    (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val.continuous
    (fun x => (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).property x)
    hw (hwin i) (hδ i)
  exact hrest xs Nset hN hx Eset
    (fun i => Ioo ((cellCenter K z.1) (T.coordinate i) - (dyadicScale (K : ℝ≥0)).1 * r₁)
      ((cellCenter K z.1) (T.coordinate i) + (dyadicScale (K : ℝ≥0)).1 * r₁)) hEset hEm
    (fun i => by rw [hEset i]; exact eset_subset_window i (xs i) _ (hxc i))
    (fun i => (hP i).1) (fun i => (hP i).2.1) (fun i => (hP i).2.2.1) (fun i => (hP i).2.2.2.1)
    (fun i _ => sSup ((fun y =>
      (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val y) ''
        (K' i).trace))
    (fun i => (hP i).2.2.2.2.1) (fun i => (hP i).2.2.2.2.2.1)
    (fun i => Real.exp (sSup ((fun y =>
      (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val y) ''
        (K' i).trace))) one_pos
    (fun i => (hP i).2.2.2.2.2.2.1) (fun i => (hP i).2.2.2.2.2.2.2.1)
    (fun i => (hP i).2.2.2.2.2.2.2.2)

end PositiveQMetric

#print axioms PositiveQMetric.penalty_data_const
#print axioms PositiveQMetric.eset_subset_window
#print axioms PositiveQMetric.conv_active_increment_sec
