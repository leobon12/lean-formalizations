import PositiveQMetric.S09.T092iiCell
import PositiveQMetric.S09.BridgedConvActiveS08
import PositiveQMetric.S09.BridgedConvLocality
import PositiveQMetric.S09.BridgedConvLaw

/-!
# T09-2ii (9): the penalty-section data of active cells (consumer form)

* `t092ii_new_barrier_eq`: on the active good set, the barrier of the configuration with cell `S = some z`
  refreshed equals the old barrier at every point of the cell's band (refresh locality
  `convRc_refresh_eqOn` on `convFree`, the coarse fields `H_m`, `m ≤ K`, unchanged: `convRc_coarse_eq`).
* `t092iiAmp`: the amplitude `A = (1 + C0 e^{2ξG} L/C_{n-K}) e^{cZ*} e^{cB₁}`.
* `t092ii_log_amp_le`: `1 + log A ≤ c₁ (1 + log⁺(L/C_{n-K}) + Z* + (2ξG + B₁))`, `c₁ = C0 + c + 3`;
  `t092ii_posLog_refB_le`: for §8's core bound `L = refB_{n-K} Y`, `log⁺(L/C_{n-K}) ≤ log⁺ refRR_{n-K} + log⁺ Y`.
* `t092ii_penalty_section`: **the inputs of `penalty_data_section` at every active cell and every mark
  coordinate**, almost surely and simultaneously: for every connected polygonal core `K'` in the cell's band
  covering the cell's window with §8's mass bound, a section `s` of the window in `K'` with
  `|{t ∈ J : u < Z^{new}(s t)}| ≤ |J| min(1, A e^{-cu})` for the **new** barrier
  `(s06_fieldBarrier (convNew …).1 m n c₀ α).val`, with `1 ≤ A` and the logarithmic bound above.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **The refreshed barrier is the old barrier on the cell's band.** -/
theorem t092ii_new_barrier_eq (Kn : NoiseKernel d) {RK : ℝ}
    (hK : ∀ v : Space d, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (ρ : Mollifier d) {Rρ : ℝ}
    (hRρ : 0 ≤ Rρ) (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ)
    {K Mb n m : ℕ} (hmK : m ≤ K) (hKn : K ≤ n) {r₀ r₁ η : ℝ} (hbig : 1 / 2 + RK + Rρ < r₀ - η)
    {q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hq : q ∈ convActiveGood Kn ρ K Mb)
    (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) (c₀ : Space d) (α : ℝ) {x : Space d}
    (hx : x ∈ blockHomothety (cellCenter K z.1) (dyadicScale (K : ℝ≥0)).1 ''
      ((fun y => cellCenter K z.1 + y) '' s08Band (r₀ - η) (r₁ + η))) :
    (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n c₀ α).val x =
      s06_barrier (fun k x => t092iiOldH Kn K Mb k x q) m n c₀ α x := by
  set v := cellCenter K z.1 with hv
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr0 : 0 < r := (dyadicScale (K : ℝ≥0)).2
  have hrK : r = rscale K := dyadicScale_nat K
  have hnK : (dyadicScale (n : ℝ≥0)).1 ≤ rscale K := by
    rw [dyadicScale_nat, rscale, rscale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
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
  have hAU : Disjoint (blockHomothety v r '' ((fun x => v + x) '' s08Band (r₀ - η) (r₁ + η)))
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ :=
    (band_disjoint_obox v hr0).mono_right (hfoot_in hsmallfoot)
  have hxV : x ∈ convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z) := by
    by_contra hno
    exact Set.disjoint_left.mp hAU hx hno
  obtain ⟨hHk, -⟩ := convRc_refresh_eqOn (n := n) Kn hK ρ hRρ hρ q.1 (fun j => copyZ j q.2)
    (some z) (copyZ' (some z) q.2) (isOpen_convFree d K Mb RK _ (some z))
    (fun t ht => convFree_foot ht) hq.1.1 (hq.1.2 (some z))
  show s06_barrier (fun k => (convNew Kn ρ Mb n K (some z) q).1 k) m n c₀ α x = _
  unfold s06_barrier
  refine Finset.sup'_congr Finset.nonempty_range_add_one rfl (fun j _ => ?_)
  have e1 : (convNew Kn ρ Mb n K (some z) q).1 (m + j) x = t092iiOldH Kn K Mb (m + j) x q :=
    hHk (m + j) hxV
  have e2 : (convNew Kn ρ Mb n K (some z) q).1 m c₀ = t092iiOldH Kn K Mb m c₀ q := by
    have h := convRc_coarse_eq (Mb := Mb) (n := n) Kn ρ hmK q.1
      (blockMerge (cellEnum d K Mb)
        (Function.update (fun j => copyZ j q.2) (some z) (copyZ' (some z) q.2)))
      (blockMerge (cellEnum d K Mb) (fun j => copyZ j q.2))
    exact DFunLike.congr_fun h c₀
  simp only
  rw [e1, e2]

/-- The amplitude of the penalty section. -/
def t092iiAmp (C0 c xi G L Cenv Zs B₁ : ℝ) : ℝ :=
  crossingBarrierAmplitude C0 c (Real.exp (2 * xi * G) * L / Cenv) Zs * Real.exp (c * B₁)

theorem one_le_t092iiAmp {C0 c xi G L Cenv Zs B₁ : ℝ} (hC0 : 0 ≤ C0) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hCenv : 0 < Cenv) (hZ : 0 ≤ Zs) (hB : 0 ≤ B₁) : 1 ≤ t092iiAmp C0 c xi G L Cenv Zs B₁ := by
  unfold t092iiAmp
  have h1 := one_le_crossingBarrierAmplitude (r := Real.exp (2 * xi * G) * L / Cenv) hC0 hc
    (div_nonneg (mul_nonneg (Real.exp_pos _).le hL) hCenv.le) hZ
  have h2 : 1 ≤ Real.exp (c * B₁) := Real.one_le_exp_iff.mpr (mul_nonneg hc hB)
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- **The logarithmic amplitude bound** `1 + log A ≤ c₁(1 + log⁺(L/C) + Z* + (2ξG + B₁))`. -/
theorem t092ii_log_amp_le {C0 c xi G L Cenv Zs B₁ : ℝ} (hC0 : 0 ≤ C0) (hc : 0 ≤ c) (hxi : 0 ≤ xi)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hCenv : 0 < Cenv) (hZ : 0 ≤ Zs) (hB : 0 ≤ B₁) :
    1 + Real.log (t092iiAmp C0 c xi G L Cenv Zs B₁) ≤
      (C0 + c + 3) * (1 + Real.posLog (L / Cenv) + Zs + (2 * xi * G + B₁)) := by
  have hr : 0 ≤ Real.exp (2 * xi * G) * L / Cenv := div_nonneg (by positivity) hCenv.le
  have hA := one_le_crossingBarrierAmplitude hC0 hc hr hZ
  unfold t092iiAmp
  rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hlog := log_crossingBarrierAmplitude_le hC0 hc hr hZ
  have hpos : Real.posLog (Real.exp (2 * xi * G) * L / Cenv) ≤
      2 * xi * G + Real.posLog (L / Cenv) := by
    rw [mul_div_assoc]
    have h1 : Real.posLog (Real.exp (2 * xi * G) * (L / Cenv)) ≤
        Real.posLog (Real.exp (2 * xi * G)) + Real.posLog (L / Cenv) := Real.posLog_mul
    have hge : 1 ≤ |Real.exp (2 * xi * G)| := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_le_exp_iff.mpr (by positivity)
    have h2 : Real.posLog (Real.exp (2 * xi * G)) = 2 * xi * G := by
      rw [Real.posLog_eq_log hge, Real.log_exp]
    linarith
  have hp0 : 0 ≤ Real.posLog (L / Cenv) := Real.posLog_nonneg
  have hxG : 0 ≤ 2 * xi * G := by positivity
  have key : Real.log (crossingBarrierAmplitude C0 c (Real.exp (2 * xi * G) * L / Cenv) Zs) ≤
      (C0 + c + 2) * (1 + (2 * xi * G + Real.posLog (L / Cenv)) + Zs) :=
    hlog.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hcB : c * B₁ ≤ (C0 + c + 3) * B₁ := mul_le_mul_of_nonneg_right (by linarith) hB
  nlinarith [key, hcB, hp0, hZ, hxG]

/-- For §8's core bound `L = refB_{n-K} · Y`: `log⁺(L/C_{n-K}) ≤ log⁺ refRR_{n-K} + log⁺ Y`. -/
theorem t092ii_posLog_refB_le (Kn : NoiseKernel d) (ρ : Mollifier d) {xi : ℝ} (p : ℝ) {R : ℕ}
    (hR : 0 < R) (η₇ : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (N : ℕ) (Y : ℝ) :
    Real.posLog (refB Kn ρ xi p R η₇ p₀ N * Y / t092iiEnv Kn ρ xi p₀ R η₇ N) ≤
      Real.posLog (refRR Kn ρ xi p R η₇ p₀ N) + Real.posLog Y := by
  rw [mul_div_right_comm]
  have e := refB_div_env Kn ρ (ξ := xi) p hR η₇ hp₀ hp₁ N
  rw [show t092iiEnv Kn ρ xi p₀ R η₇ N = crossingEnvelope
      (lowCrossingQuantile stdP (convField ρ (refFine Kn)) xi p₀ R)
      ((1 - xi * annularQ Kn xi) - η₇) N by rw [t092iiEnv, sub_sub], e]
  exact Real.posLog_mul

/-- **The inputs of `penalty_data_section` at every active cell (consumer form).** -/
theorem t092ii_penalty_section (Kn : NoiseKernel d) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {Rρ' : ℝ} (hRρ'0 : 0 ≤ Rρ') (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ')
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₁ : 0 < r₁) (hη : 0 ≤ η) (hbig : 1 / 2 + R_K + Rρ' < r₀ - η)
    {delta alpha η₇ c : ℝ} (hdelta : 0 < delta) (hα : 0 ≤ alpha)
    (hγ : 0 < 1 + xi * alpha - xi * annularQ Kn xi - delta) (hη₇ : 0 < η₇)
    (hη₇δ : η₇ ≤ delta / 3) (hc : 0 < c) (hcξ : c ≤ xi) :
    ∃ (Mdep : ℕ → Coord → ℕ) (C0 : ℝ), 1 ≤ C0 ∧
      (∀ N, Measurable (t092iiRefZ Kn Mdep (r₁ + η) N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
        Integrable (fun y => Real.exp (q * t092iiRefZ Kn Mdep (r₁ + η) N y)) stdP ∧
        (∫ y, Real.exp (q * t092iiRefZ Kn Mdep (r₁ + η) N y) ∂stdP) ≤ Dq) ∧
      ∀ (K Mb n m : ℕ), m ≤ K → K ≤ n →
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧
        ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) (c₀ : Space d) (Sb : ℝ) (j : Fin d)
          (c' G Lref : ℝ) (K' : PolygonalTrace (Space d)),
        c₀ ∈ Osc.box (0 : Space d) Sb → K'.trace ⊆ Osc.box (0 : Space d) Sb → 0 ≤ Lref → 0 ≤ G →
        (∀ u ∈ cbox (0 : Space d) (r₁ + η),
          |coarseMollification ρ (n : ℝ≥0)
              (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
              (cellCenter K z.1 + (dyadicScale (K : ℝ≥0)).1 • u) - c'| ≤ G) →
        IsPreconnected K'.trace →
        K'.trace ⊆ blockHomothety (cellCenter K z.1) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => cellCenter K z.1 + x) '' s08Band (r₀ - η) (r₁ + η)) →
        Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
            (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁) ⊆
          (fun x : Space d => x j) '' K'.trace →
        K'.mass (fun x => ENNReal.ofReal
            ((s06_fieldDensity xi (convOldFields Kn ρ Mb n K q).2).val x)) ≤
          ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (xi * (c' + G))) * ENNReal.ofReal Lref) →
        let A := t092iiAmp C0 c xi G Lref (t092iiEnv Kn ρ xi p₀ R η₇ (n - K))
          (t092iiRefZ Kn Mdep (r₁ + η) (n - K) (cellPoint K Mb (cellCenter K z.1) q))
          (2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K q)
        1 ≤ A ∧
        1 + Real.log A ≤ (C0 + c + 3) * (1 + Real.posLog (Lref / t092iiEnv Kn ρ xi p₀ R η₇ (n - K)) +
          t092iiRefZ Kn Mdep (r₁ + η) (n - K) (cellPoint K Mb (cellCenter K z.1) q) +
          (2 * xi * G + 2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K q)) ∧
        ∃ s : ℝ → Space d,
          (∀ t ∈ Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
              (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁), s t ∈ K'.trace ∧ s t j = t) ∧
          ∀ u : ℝ, 0 ≤ u →
            volume.real {t | t ∈ Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
                (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁) ∧
                u < (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n c₀ alpha).val (s t)} ≤
              volume.real (Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
                (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁)) *
                min 1 (A * Real.exp (-c * u)) := by
  obtain ⟨Mdep, C0, hC0, hZm, hZmom, hcell⟩ := t092ii_cell_level_tail Kn ρ hRK0 hK hRρ0 hRρ hxi hR
    hp₀ hp₁ htheta hcount hsmall (r₀ := r₀) hr₁ hη hdelta hα hγ hη₇ hη₇δ hc hcξ
  refine ⟨Mdep, C0, hC0, hZm, hZmom, ?_⟩
  intro K Mb n m hmK hKn
  have hgood := (convActiveGood_full Kn ρ K Mb).2
  filter_upwards [hcell K Mb n m hmK hKn (fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} =>
    cellCenter K z.1), measure_eq_zero_iff_ae_notMem.1 hgood] with q hq hqg
  have hqg' : q ∈ convActiveGood Kn ρ K Mb := by simpa using hqg
  refine ⟨hqg', ?_⟩
  intro z c₀ Sb j c' G Lref K' hc₀ hKb hL hG hosc hpre hband hcov hmass
  have hCenv : 0 < t092iiEnv Kn ρ xi p₀ R η₇ (n - K) :=
    crossingEnvelope_pos (fun n => lowCrossingQuantile_pos (Nat.pos_of_ne_zero (NeZero.ne d)) stdP _
      (measurable_convField (refFine_spec Kn) ρ) xi hp₀ hp₁ hR n) _ _
  have hZ0 := t092iiRefZ_nonneg Kn Mdep (r₁ + η) (n - K) (cellPoint K Mb (cellCenter K z.1) q)
  have hHc : ∀ k (q' : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)),
      Continuous fun x => t092iiOldH Kn K Mb k x q' :=
    fun k q' => (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (copyOldPoint q')).continuous
  have hB0 : 0 ≤ 2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K q := by
    have := t092ii_abs_le_depthSupMax hHc 0 Sb n K q (k := m)
      (by rw [min_eq_left hKn]; exact hmK) hc₀
    linarith [abs_nonneg (t092iiOldH Kn K Mb m c₀ q)]
  refine ⟨one_le_t092iiAmp (by linarith) hc.le hL hCenv hZ0 hB0,
    t092ii_log_amp_le (by linarith) hc.le hxi.le hG hL hCenv hZ0 hB0, ?_⟩
  -- the old density on the active good set
  have e2 : (convOldFields Kn ρ Mb n K q).2 =
      coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint q) :=
    convOldFields_snd_eq hqg'
  have hmass' : K'.mass (fun x => ENNReal.ofReal (Real.exp (xi *
      coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint q) x))) ≤
      ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
        (ENNReal.ofReal (Real.exp (xi * (c' + G))) * ENNReal.ofReal Lref) := by
    rw [← e2]
    exact hmass
  obtain ⟨s, hs, htail⟩ := hq z c₀ Sb j c' G Lref K' hc₀ hKb hL hosc hpre hband hcov hmass'
  refine ⟨s, hs, fun u hu => ?_⟩
  have hset : {t | t ∈ Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
      (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁) ∧
      u < (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n c₀ alpha).val (s t)} =
      {t | t ∈ Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
      (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁) ∧
      u < s06_barrier (fun k x => t092iiOldH Kn K Mb k x q) m n c₀ alpha (s t)} := by
    ext t
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨ht, hlt⟩
      refine ⟨ht, ?_⟩
      rwa [t092ii_new_barrier_eq Kn hK hRK0 ρ hRρ'0 hρ hmK hKn hbig hqg' z c₀ alpha
        (hband (hs t ht).1)] at hlt
    · rintro ⟨ht, hlt⟩
      refine ⟨ht, ?_⟩
      rwa [t092ii_new_barrier_eq Kn hK hRK0 ρ hRρ'0 hρ hmK hKn hbig hqg' z c₀ alpha
        (hband (hs t ht).1)]
  rw [hset]
  refine (htail u hu).trans (le_of_eq ?_)
  unfold t092iiAmp
  ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_new_barrier_eq
#print axioms PositiveQMetric.t092ii_log_amp_le
#print axioms PositiveQMetric.t092ii_posLog_refB_le
#print axioms PositiveQMetric.t092ii_penalty_section
