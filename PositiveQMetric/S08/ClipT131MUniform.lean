import PositiveQMetric.S08.ClipT131M

/-!
# Uniform moments of T13-1M's buffered core over all centred clips, white-noise model
(PR-SV-08, round 5)

The white-noise, integer-cutoff analogue of round 5's blocked target `T131MPrelimitCoreMoments`, on
the explicit class of *centred* clips, given a bounded record ratio (`R_N ≤ K_R`, §10's Theorem 10.3):

* the finite template family `(r₀, r₁, η) = (k, k + 1/2, 1/4)`, `k = 2, …, 62`, all inside the unit
  annulus `1 ≤ ‖x‖_∞ ≤ 64`;
* **`s08_t131mBufCore_centred_moments`**: one measurable `Ŷ_N` (the sum of the 61 template budgets at
  one depth `L`) with every moment bounded uniformly in `N`, such that for every clip `(z, R)` whose
  capped annulus contains one template's enlarged band (`|z|_∞ + R/4 ≤ k - 1/4` and
  `k + 3/4 + |z|_∞ ≤ 4R` for some `k`), every buffer level `j` and every cutoff `N`,
  `t131mBufCore(D_N) ≤ B_N Ŷ_N`.

So, for these clips, the §8 content of the target holds in the white-noise model: the
`m`-th moment of the buffered core over `B_N` is bounded uniformly in the clip, the buffer and the
cutoff. Not covered: non-centred clips, the pinned law and real cutoffs, and the normalization by
`a p s` (see the report).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

theorem t131mBuf_le_one (j : ℕ) : t131mBuf j ≤ 1 := by
  unfold t131mBuf
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- `y^q ≤ 1 + y^{q'}` for `0 ≤ q ≤ q'`. -/
theorem s08_rpow_le_one_add_rpow {y : ℝ≥0∞} {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q') :
    y ^ q ≤ 1 + y ^ q' := by
  rcases le_total y 1 with hy | hy
  · exact (ENNReal.rpow_le_one hy hq).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hy hqq).trans le_add_self

/-- **T13-1M's buffered core over centred clips: uniform moments, white-noise model.** -/
theorem s08_t131mBufCore_centred_moments [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ε : ℝ} (hε : 0 < ε) {KR : ℝ}
    (hRR : ∀ N, recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N ≤ KR) :
    ∃ Yh : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂P ≤ Mq) ∧
      ∀ (z : Space d) (Rc : ℝ) (k : ℕ), 2 ≤ k → k ≤ 62 →
        cubicalRadius z + Rc / 4 ≤ (k : ℝ) - 1 / 4 → (k : ℝ) + 3 / 4 + cubicalRadius z ≤ 4 * Rc →
        ∀ (j N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Yh N ω := by
  classical
  set RRf := recordRatio (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) with hRRf
  set Bf := combinedEnvelope (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) with hBf
  -- one template per `k`, with dummy data outside `2 ≤ k ≤ 62`
  have hk : ∀ k : ℕ, ∃ (L₀ : ℕ) (C c : ℝ) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      0 < C ∧ 0 < c ∧ (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      (2 ≤ k → k ≤ 62 → ∀ (z : Space d) (Rc : ℝ), cubicalRadius z + Rc / 4 ≤ (k : ℝ) - 1 / 4 →
        (k : ℝ) + 3 / 4 + cubicalRadius z ≤ 4 * Rc → ∀ (j N L : ℕ) (ω : Ω), L₀ ≤ L →
        2 * (C * RRf N * Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
            (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
          ENNReal.ofReal (Bf N) * Y N L ω) := by
    intro k
    by_cases hk : 2 ≤ k ∧ k ≤ 62
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hk62 : (k : ℝ) ≤ 62 := by exact_mod_cast hk.2
      obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hY⟩ :=
        s08_t131mBufCore_centred_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀
          hp₁ hθ1 hθ hpSmall hsmall (r₀ := k) (r₁ := k + 1 / 2) (η := 1 / 4) (by linarith)
          (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith) (ε := ε)
      refine ⟨L₀, C, c, Y, hC, hc, hYm, fun q hq => ?_, fun _ _ z Rc hin hout j N L ω hL hco => ?_⟩
      · obtain ⟨Cq, -, h⟩ := hmom q hq
        exact ⟨Cq, h⟩
      · have hb := t131mBuf_le_one j
        have hb0 := (t131mBuf_pos j).le
        exact hY z Rc hin (by linarith) j (by linarith) (by linarith) N L ω hL hco
    · refine ⟨1, 1, 1, fun _ _ _ => 0, one_pos, one_pos, fun _ _ => measurable_const,
        fun q hq => ⟨0, fun N L _ => ?_⟩, fun h2 h62 => absurd ⟨h2, h62⟩ hk⟩
      simp [ENNReal.zero_rpow_of_pos hq]
  choose L₀f Cf cf Yf hCf hcf hYm hmom hY using hk
  -- one depth for all 61 templates
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKR0 : 0 ≤ KR := le_trans zero_le_one ((one_le_recordRatio _ _ 0).trans (hRR 0))
  have hev : ∀ k : ℕ, ∃ Lk : ℕ, ∀ L ≥ Lk,
      2 * (Cf k * KR * Real.exp (-(cf k * Real.log 2) * L)) < ε := by
    intro k
    have h1 : Tendsto (fun L : ℕ => Real.exp (-(cf k * Real.log 2) * L)) atTop (𝓝 0) := by
      have : Tendsto (fun L : ℕ => -(cf k * Real.log 2) * (L : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith [hcf k])
      exact Real.tendsto_exp_atBot.comp this
    have h2 := (h1.const_mul (Cf k * KR)).const_mul 2
    simp only [mul_zero] at h2
    exact eventually_atTop.mp (h2.eventually (gt_mem_nhds hε))
  choose Lk hLk using hev
  set Lst : ℕ := (Finset.range 63).sup fun k => max (L₀f k) (Lk k) with hLst
  have hLst_ge : ∀ k ∈ Finset.range 63, L₀f k ≤ Lst ∧ Lk k ≤ Lst := fun k hk => by
    have := Finset.le_sup (f := fun k => max (L₀f k) (Lk k)) hk
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  refine ⟨fun N ω => ∑ k ∈ Finset.range 63, Yf k N Lst ω,
    fun N => Finset.measurable_sum _ fun k _ => hYm k N Lst, fun q hq => ?_,
    fun z Rc k hk2 hk62 hin hout j N ω => ?_⟩
  · -- moments of the sum
    set q' := max q 1 with hq'
    have hq'1 : 1 ≤ q' := le_max_right _ _
    have hq'0 : 0 < q' := lt_of_lt_of_le one_pos hq'1
    have hC := fun k => hmom k q' hq'0
    choose Cq hCq using hC
    refine ⟨1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
        ∑ k ∈ Finset.range 63, ENNReal.ofReal (Real.exp (Cq k * Lst)), ?_, fun N => ?_⟩
    · refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ?_ ?_⟩
      · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
      · exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
    · calc ∫⁻ ω, (∑ k ∈ Finset.range 63, Yf k N Lst ω) ^ q ∂P
          ≤ ∫⁻ ω, (1 + (∑ k ∈ Finset.range 63, Yf k N Lst ω) ^ q') ∂P :=
            lintegral_mono fun ω => s08_rpow_le_one_add_rpow hq.le (le_max_left _ _)
        _ ≤ ∫⁻ ω, (1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
              ∑ k ∈ Finset.range 63, Yf k N Lst ω ^ q') ∂P :=
            lintegral_mono fun ω => add_le_add le_rfl
              (ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.range 63) (f := fun k => Yf k N Lst ω) hq'1)
        _ = 1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
              ∑ k ∈ Finset.range 63, ∫⁻ ω, Yf k N Lst ω ^ q' ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
                (hYm k N Lst).pow_const _),
              lintegral_finsetSum _ fun k _ => (hYm k N Lst).pow_const _]
        _ ≤ 1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
              ∑ k ∈ Finset.range 63, ENNReal.ofReal (Real.exp (Cq k * Lst)) := by
            gcongr with k hk
            exact hCq k N Lst (hLst_ge k hk).1
  · -- the template `k` dominates
    have hkr : k ∈ Finset.range 63 := Finset.mem_range.mpr (by omega)
    have hco : 2 * (Cf k * RRf N * Real.exp (-(cf k * Real.log 2) * Lst)) ≤ ε := by
      have h := (hLk k Lst (hLst_ge k hkr).2).le
      have hmono : Cf k * RRf N * Real.exp (-(cf k * Real.log 2) * Lst) ≤
          Cf k * KR * Real.exp (-(cf k * Real.log 2) * Lst) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRR N) (hCf k).le)
          (Real.exp_pos _).le
      linarith
    refine (hY k hk2 hk62 z Rc hin hout j N Lst ω (hLst_ge k hkr).1 hco).trans ?_
    exact mul_le_mul' le_rfl (Finset.single_le_sum (f := fun k => Yf k N Lst ω)
      (fun _ _ => zero_le) hkr)

end PositiveQMetric

#print axioms PositiveQMetric.s08_t131mBufCore_centred_moments
