import LBMHigherDim.GMC.Moments.NegBounds

/-!
# NEG: negative moments of the clock at fixed times (blueprint L1B, Theorem L1B.10; GMC-14)

`negStatement : NEGStatement d γ` for every subcritical `γ` (`d ≥ 2`): for every normalized LGF, every `β < Q`, `t > 0`,
`q > 0`, `E ⊗ E_0[F̄_t^{−q}] < ∞`, `F̄` the clock of `µ_{h − β log|·|, α}` (`gmcLog α β 0 h`).

Proof (blueprint): with `N = min{n : τ_{2^{−n}} ≤ t}` (`negEvent`), `F̄_t ≥ c_N Δ_N` (`GoodAnn.ofReal_mul_annClock_le`),
so `F̄_t^{−q} ≤ Σ_n 1_{E_n} c_n^{−q} Δ_n^{−q}`; Cauchy–Schwarz, Lemma L1B.9 (a) (`E Δ_n^{−2q} ≤ K₀ K₁^n`) and
Lemma L1B.9 (b) (`P_0(E_{m+1}) ≤ P_0(τ_{2^{−m}} > t) ≤ 2^{−k}` whenever `k 4^{−m} ≤ t`) give a convergent series.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A series in `[0, ∞]` with finite terms that is eventually dominated by `D 2^{−n}` converges. -/
theorem tsum_lt_top_of_eventually_le_geom {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≠ ⊤) {D : ℝ≥0∞} (hD : D ≠ ⊤) {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → a n ≤ D * (1 / 2) ^ n) : ∑' n, a n < ⊤ := by
  set C : ℝ≥0∞ := D + ∑ k ∈ Finset.range n₀, a k * 2 ^ k with hC
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hD, ENNReal.sum_ne_top.2 fun k _ =>
    ENNReal.mul_ne_top (ha k) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩
  have h2 : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n * (1 / 2) ^ n = 1 := fun n => by
    rw [← mul_pow, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hall : ∀ n, a n ≤ C * (1 / 2) ^ n := by
    intro n
    rcases le_or_gt n₀ n with hn | hn
    · exact (h n hn).trans (by gcongr; exact le_self_add)
    · calc a n = a n * 2 ^ n * (1 / 2) ^ n := by rw [mul_assoc, h2, mul_one]
        _ ≤ C * (1 / 2) ^ n := by
          gcongr
          refine le_trans ?_ le_add_self
          exact Finset.single_le_sum (f := fun k => a k * 2 ^ k) (fun k _ => zero_le) (Finset.mem_range.2 hn)
  calc ∑' n, a n ≤ ∑' n, C * (1 / 2) ^ n := ENNReal.tsum_le_tsum hall
    _ = C * (1 - 1 / 2)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top hCt.lt_top (by
        rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]; norm_num)

/-- The events `E_n = {τ_{2^{−n}} ≤ t < τ_{2^{−(n−1)}}}` (`E_0 = {τ_1 ≤ t}`). -/
def negEvent (t : ℝ≥0) : ℕ → Set (BrownianPath d)
  | 0 => {b | exitBall ((1 / 2) ^ 0) b ≤ t}
  | n + 1 => {b | exitBall ((1 / 2) ^ (n + 1)) b ≤ t} ∩ {b | (t : ℝ≥0∞) < exitBall ((1 / 2) ^ n) b}

theorem measurableSet_negEvent (t : ℝ≥0) (n : ℕ) : MeasurableSet (negEvent (d := d) t n) := by
  cases n with
  | zero => exact measurableSet_le (PCAF.measurable_exitBall _) measurable_const
  | succ n =>
    exact MeasurableSet.inter (measurableSet_le (PCAF.measurable_exitBall _) measurable_const)
      (measurableSet_lt measurable_const (PCAF.measurable_exitBall _))

theorem exitBall_le_of_mem_negEvent {t : ℝ≥0} {n : ℕ} {b : BrownianPath d} (hb : b ∈ negEvent t n) :
    exitBall ((1 / 2) ^ n) b ≤ t := by
  cases n with
  | zero => exact hb
  | succ n => exact hb.1

/-- The first index with `τ_{2^{−n}} ≤ t` gives an event `E_N` containing `b`. -/
theorem mem_negEvent_find {t : ℝ≥0} {b : BrownianPath d} (h : ∃ n, exitBall ((1 / 2) ^ n) b ≤ t) :
    b ∈ negEvent t (Nat.find h) := by
  have hs := Nat.find_spec h
  rcases hN : Nat.find h with _ | m
  · rw [hN] at hs; exact hs
  · rw [hN] at hs
    refine ⟨hs, ?_⟩
    have hm : ¬ exitBall ((1 / 2) ^ m) b ≤ t := Nat.find_min h (by omega)
    exact lt_of_not_ge hm

/-- **Lemma L1B.9 (b) for `E_{m+1}`**: `P_0(E_{m+1}) ≤ 2^{−k}` if `k 4^{−m} ≤ t`. -/
theorem bm_negEvent_succ_le (hd : 2 ≤ d) (t : ℝ≥0) (m k : ℕ) (hk : (k : ℝ≥0) * ((1 / 2) ^ m) ^ 2 ≤ t) :
    bm (0 : Euc d) (negEvent t (m + 1)) ≤ (1 / 2) ^ k := by
  have h := bm_exitBall_gt_le (d := d) hd (r := (1 / 2) ^ m) (by positivity) k 0
  have e : (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ m := by push_cast; ring
  rw [e] at h
  refine (measure_mono fun b hb => ?_).trans h
  have hb2 : (t : ℝ≥0∞) < exitBall ((1 / 2) ^ m) b := hb.2
  have hk' : (((k : ℝ≥0) * ((1 / 2) ^ m) ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ t := by exact_mod_cast hk
  exact lt_of_le_of_lt hk' hb2

/-- `P_0`-a.s. some `τ_{2^{−n}}` is `≤ t` (`t > 0`). -/
theorem ae_exists_exitBall_le (hd : 2 ≤ d) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ b ∂(bm (0 : Euc d)), ∃ n, exitBall ((1 / 2) ^ n) b ≤ t := by
  rw [ae_iff]
  push_neg
  set S := {b : BrownianPath d | ∀ n, (t : ℝ≥0∞) < exitBall ((1 / 2) ^ n) b}
  have hk : ∀ n : ℕ, bm (0 : Euc d) S ≤ (1 / 2) ^ ⌊(t : ℝ) * 4 ^ n⌋₊ := by
    intro n
    have h := bm_exitBall_gt_le (d := d) hd (r := (1 / 2) ^ n) (by positivity) ⌊(t : ℝ) * 4 ^ n⌋₊ 0
    have e : (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ n := by push_cast; ring
    rw [e] at h
    refine (measure_mono fun b hb => ?_).trans h
    refine lt_of_le_of_lt ?_ (hb n)
    have h4 : (((⌊(t : ℝ) * 4 ^ n⌋₊ : ℕ) : ℝ≥0) * ((1 / 2) ^ n) ^ 2 : ℝ≥0) ≤ t := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have hf := Nat.floor_le (show (0 : ℝ) ≤ t * 4 ^ n by positivity)
      have : ((1 : ℝ) / 2) ^ n * (1 / 2) ^ n * 4 ^ n = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n]
    exact_mod_cast h4
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ≥0∞) / 2) ^ ⌊(t : ℝ) * 4 ^ n⌋₊) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp ?_
    refine tendsto_nat_floor_atTop.comp ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).const_mul_atTop (by exact_mod_cast ht)
  exact le_antisymm (ge_of_tendsto' hlim hk) zero_le

/-! ### The pointwise bound -/

/-- **The pointwise bound** (blueprint L1B, proof of Theorem L1B.10): on a good path,
`F̄_t^{−q} ≤ Σ_n 1_{E_n} c_n^{−q} Δ_n^{−q}`, `c_n = (2^{−n}/2)^{|a|}`. -/
theorem rpow_neg_pcafClock_le_tsum {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (a : ℝ)
    [IsLocallyFiniteMeasure (ν.withDensity (logDens d a))] {b : BrownianPath d} (hgood : ∀ n, GoodAnn n b)
    (hex : GMCTilings.ClockExists ν b) {t : ℝ≥0} (hfin : ∃ n, exitBall ((1 / 2) ^ n) b ≤ t) {q : ℝ} (hq : 0 < q) :
    pcafClock (ν.withDensity (logDens d a)) b t ^ (-q) ≤ ∑' n, (negEvent t n).indicator 1 b *
      (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) * ENNReal.ofReal (annClock ν n b) ^ (-q)) := by
  set N := Nat.find hfin
  have hmem := mem_negEvent_find hfin
  have hle := exitBall_le_of_mem_negEvent hmem
  have ht' : (exitBall ((1 / 2) ^ N) b).toNNReal ≤ t := by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
    rwa [ENNReal.toNNReal_coe] at this
  have h1 := (hgood N).ofReal_mul_annClock_le a hex ht'
  have hc : 0 ≤ ((1 / 2 : ℝ) ^ N / 2) ^ |a| := by positivity
  calc pcafClock (ν.withDensity (logDens d a)) b t ^ (-q)
      ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ N / 2) ^ |a| * annClock ν N b) ^ (-q) := ennreal_rpow_neg_anti h1 hq.le
    _ = (negEvent t N).indicator 1 b *
        (ENNReal.ofReal (((1 / 2 : ℝ) ^ N / 2) ^ |a|) ^ (-q) * ENNReal.ofReal (annClock ν N b) ^ (-q)) := by
        rw [indicator_of_mem hmem, Pi.one_apply, one_mul, ENNReal.ofReal_mul hc,
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    _ ≤ _ := ENNReal.le_tsum (f := fun n => (negEvent t n).indicator 1 b *
        (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) * ENNReal.ofReal (annClock ν n b) ^ (-q))) N

/-! ### Cauchy–Schwarz for one term -/

section LBM

variable {γ : ℝ}

/-- `E[1_{E_n}(B) Δ_n^{−q}] ≤ P_0(E_n)^{1/2} (E Δ_n^{−2q})^{1/2}`. -/
theorem lintegral_indicator_mul_annClock_le (hγ : Subcritical d γ) (t : ℝ≥0) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ z, (negEvent t n).indicator 1 z.2 * ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)
      ∂((normLGFLaw d).prod (bm (0 : Euc d))) ≤
      bm (0 : Euc d) (negEvent t n) ^ (1 / 2 : ℝ) *
        (∫⁻ z, ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-(2 * q))
          ∂((normLGFLaw d).prod (bm (0 : Euc d)))) ^ (1 / 2 : ℝ) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  have hE := measurableSet_negEvent (d := d) t n
  have hXm : Measurable fun z : DistRd d × BrownianPath d => ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q) :=
    (measurable_annClock_family (measurable_lbmGMC d γ) hlf n).ennreal_ofReal.pow_const _
  have hIm : Measurable fun z : DistRd d × BrownianPath d => (negEvent t n).indicator (1 : BrownianPath d → ℝ≥0∞) z.2 :=
    (measurable_one.indicator hE).comp measurable_snd
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ((normLGFLaw d).prod (bm (0 : Euc d))) Real.HolderConjugate.two_two
    hIm.aemeasurable hXm.aemeasurable
  refine h.trans (le_of_eq ?_)
  congr 2
  · have e : ∀ z : DistRd d × BrownianPath d,
        (negEvent t n).indicator (1 : BrownianPath d → ℝ≥0∞) z.2 ^ (2 : ℝ) =
          (Prod.snd ⁻¹' negEvent t n).indicator 1 z := fun z => by
      by_cases hz : z.2 ∈ negEvent t n
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Prod.snd ⁻¹' negEvent t n from hz)]; simp
      · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Prod.snd ⁻¹' negEvent t n from hz)]; simp
    simp_rw [e]
    rw [lintegral_indicator_one (measurable_snd hE), ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
  · refine lintegral_congr fun z => ?_
    rw [← ENNReal.rpow_mul]; congr 1; ring

/-- The series `Σ_n G^{n+1} P_0(E_n)^{1/2} K₀^{1/2} (K₁^{1/2})^n` converges (Lemma L1B.9 (b)). -/
theorem tsum_negA_lt_top (hd : 2 ≤ d) {t : ℝ≥0} (ht : 0 < t) {G K₀ K₁ : ℝ≥0∞} (hGt : G ≠ ⊤) (hK₀ : K₀ ≠ ⊤)
    (hK₁ : K₁ ≠ ⊤) :
    ∑' n, G ^ (n + 1) * bm (0 : Euc d) (negEvent t n) ^ (1 / 2 : ℝ) * (K₀ ^ (1 / 2 : ℝ) * (K₁ ^ (1 / 2 : ℝ)) ^ n) < ⊤ := by
  set A : ℕ → ℝ≥0∞ := fun n => G ^ (n + 1) * bm (0 : Euc d) (negEvent t n) ^ (1 / 2 : ℝ) *
    (K₀ ^ (1 / 2 : ℝ) * (K₁ ^ (1 / 2 : ℝ)) ^ n) with hA
  show ∑' n, A n < ⊤
  have hK₀' : K₀ ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK₀
  have hK₁' : K₁ ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK₁
  have hAt : ∀ n, A n ≠ ⊤ := fun n => by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hGt) ?_)
      (ENNReal.mul_ne_top hK₀' (ENNReal.pow_ne_top hK₁'))
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hsplit : ∑' n, A n = A 0 + ∑' m, A (m + 1) := tsum_eq_zero_add' ENNReal.summable
  rw [hsplit]
  refine ENNReal.add_lt_top.2 ⟨(hAt 0).lt_top, ?_⟩
  set x : ℝ≥0∞ := G * K₁ ^ (1 / 2 : ℝ) with hx_def
  have hx : x ≠ ⊤ := ENNReal.mul_ne_top hGt hK₁'
  -- `L` with `x 2^{−L} < 1/2`
  have hlim : Tendsto (fun L : ℕ => x * (1 / 2 : ℝ≥0∞) ^ L) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) (Or.inr hx)
    simpa using this
  obtain ⟨L, hL⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))).exists
  -- `m₀` with `2 L m 4^{−m} ≤ t`
  have h1 : Tendsto (fun m : ℕ => (2 * L : ℝ) * ((m : ℝ) * (1 / 4 : ℝ) ^ m)) atTop (𝓝 0) := by
    have := (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul
      (2 * L : ℝ)
    simpa using this
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (show (0 : ℝ) < t by exact_mod_cast ht)))
  refine tsum_lt_top_of_eventually_le_geom (a := fun m => A (m + 1)) (fun m => hAt _)
    (D := G ^ 2 * K₀ ^ (1 / 2 : ℝ) * K₁ ^ (1 / 2 : ℝ))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hGt) hK₀') hK₁') (n₀ := m₀) fun m hm => ?_
  have hk : ((2 * L * m : ℕ) : ℝ≥0) * ((1 / 2) ^ m) ^ 2 ≤ t := by
    rw [← NNReal.coe_le_coe]
    have := (hm₀ m hm).le
    have e : (((1 : ℝ≥0) / 2) ^ m : ℝ≥0) ^ 2 = (1 / 4 : ℝ≥0) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    push_cast
    calc (2 : ℝ) * L * m * (1 / 4) ^ m = 2 * L * (m * (1 / 4) ^ m) := by ring
      _ ≤ t := this
  have hE := bm_negEvent_succ_le hd t m (2 * L * m) hk
  have hs : bm (0 : Euc d) (negEvent t (m + 1)) ^ (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ≥0∞) ^ L) ^ m := by
    refine (ENNReal.rpow_le_rpow hE (by norm_num)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← pow_mul, ← ENNReal.rpow_natCast]
    congr 1
    push_cast; ring
  calc A (m + 1) = G ^ (m + 2) * bm (0 : Euc d) (negEvent t (m + 1)) ^ (1 / 2 : ℝ) *
        (K₀ ^ (1 / 2 : ℝ) * (K₁ ^ (1 / 2 : ℝ)) ^ (m + 1)) := rfl
    _ ≤ G ^ (m + 2) * ((1 / 2 : ℝ≥0∞) ^ L) ^ m * (K₀ ^ (1 / 2 : ℝ) * (K₁ ^ (1 / 2 : ℝ)) ^ (m + 1)) := by
        gcongr
    _ = G ^ 2 * K₀ ^ (1 / 2 : ℝ) * K₁ ^ (1 / 2 : ℝ) * (x * (1 / 2) ^ L) ^ m := by
        rw [hx_def]; ring
    _ ≤ G ^ 2 * K₀ ^ (1 / 2 : ℝ) * K₁ ^ (1 / 2 : ℝ) * (1 / 2) ^ m := by
        gcongr

theorem ofReal_c_rpow_neg (a q : ℝ) (n : ℕ) :
    ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) = ENNReal.ofReal ((2 : ℝ) ^ (|a| * q)) ^ (n + 1) := by
  have hx : 0 < ((1 / 2 : ℝ) ^ n / 2) := by positivity
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [← Real.rpow_mul hx.le, show ((1 / 2 : ℝ) ^ n / 2) = (1 / 2) ^ (n + 1) by rw [pow_succ]; ring,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  congr 1
  push_cast; ring

/-- **The series of the proof of Theorem L1B.10 converges**, on the canonical field. -/
theorem lintegral_negSum_lt_top (hγ : Subcritical d γ) (a : ℝ) {t : ℝ≥0} (ht : 0 < t) {q : ℝ} (hq : 0 < q) :
    ∫⁻ z, ∑' n, (negEvent t n).indicator 1 z.2 * (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) *
      ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)) ∂((normLGFLaw d).prod (bm (0 : Euc d))) < ⊤ := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  obtain ⟨K₀, K₁, hK₀, hK₁, hK⟩ := lintegral_annClock_rpow_neg_le_geom hγ (p := 2 * q) (by positivity)
  have hXm : ∀ n, Measurable fun z : DistRd d × BrownianPath d =>
      ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q) := fun n =>
    (measurable_annClock_family (measurable_lbmGMC d γ) hlf n).ennreal_ofReal.pow_const _
  have hIm : ∀ n, Measurable fun z : DistRd d × BrownianPath d =>
      (negEvent t n).indicator (1 : BrownianPath d → ℝ≥0∞) z.2 := fun n =>
    (measurable_one.indicator (measurableSet_negEvent t n)).comp measurable_snd
  rw [lintegral_tsum (f := fun n (z : DistRd d × BrownianPath d) => (negEvent t n).indicator 1 z.2 *
      (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) * ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)))
    fun n => ((hIm n).mul (measurable_const.mul (hXm n))).aemeasurable]
  set G : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (|a| * q)) with hG
  have hGt : G ≠ ⊤ := ENNReal.ofReal_ne_top
  set A : ℕ → ℝ≥0∞ := fun n => G ^ (n + 1) * bm (0 : Euc d) (negEvent t n) ^ (1 / 2 : ℝ) *
    (K₀ ^ (1 / 2 : ℝ) * (K₁ ^ (1 / 2 : ℝ)) ^ n) with hA
  have hterm : ∀ n, ∫⁻ z, (negEvent t n).indicator 1 z.2 * (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) *
      ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)) ∂((normLGFLaw d).prod (bm (0 : Euc d))) ≤ A n := by
    intro n
    have e : ∀ z : DistRd d × BrownianPath d, (negEvent t n).indicator (1 : BrownianPath d → ℝ≥0∞) z.2 *
        (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) * ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)) =
        ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) * ((negEvent t n).indicator 1 z.2 *
          ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)) := fun z => by ring
    simp_rw [e]
    have hm : Measurable fun z : DistRd d × BrownianPath d => (negEvent t n).indicator (1 : BrownianPath d → ℝ≥0∞) z.2 *
        ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q) := (hIm n).mul (hXm n)
    rw [lintegral_const_mul _ hm, ofReal_c_rpow_neg]
    have h1 := lintegral_indicator_mul_annClock_le hγ t n hq
    have h2 : (∫⁻ z, ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-(2 * q))
        ∂((normLGFLaw d).prod (bm (0 : Euc d)))) ^ (1 / 2 : ℝ) ≤ K₀ ^ (1 / 2 : ℝ) * (K₁ ^ (1 / 2 : ℝ)) ^ n := by
      refine (ENNReal.rpow_le_rpow (hK n) (by norm_num)).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_natCast (K₁ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul, mul_comm (n : ℝ)]
    calc G ^ (n + 1) * ∫⁻ z, (negEvent t n).indicator 1 z.2 * ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)
          ∂((normLGFLaw d).prod (bm (0 : Euc d)))
        ≤ G ^ (n + 1) * (bm (0 : Euc d) (negEvent t n) ^ (1 / 2 : ℝ) *
          (K₀ ^ (1 / 2 : ℝ) * (K₁ ^ (1 / 2 : ℝ)) ^ n)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = A n := by rw [hA]; ring
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  exact tsum_negA_lt_top hd ht hGt hK₀ hK₁

/-- **NEG** (blueprint L1B, Theorem L1B.10; GMC-14): for every subcritical `γ` (`d ≥ 2`), the statement `NEGStatement d γ`:
for every normalized LGF `h`, `β < Q`, `t > 0`, `q > 0`, `E ⊗ E_0[F̄_t^{−q}] < ∞`, `F̄` the clock of
`µ_{h − β log|·|, α}` from `0`. No input. -/
theorem negStatement (hγ : Subcritical d γ) : NEGStatement d γ := by
  intro Ω _ P _ h hh β hβ t ht q hq
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  set a := GMCTilings.alpha d γ * β with ha
  have hgood_g : ∀ᵐ g ∂(normLGFLaw d), IsLocallyFiniteMeasure ((lbmGMC d γ g).withDensity (logDens d a)) ∧
      ∀ᵐ b ∂(bm (0 : Euc d)), GMCTilings.ClockExists (lbmGMC d γ g) b :=
    (ae_isLocallyFiniteMeasure_gmcLog hγ hβ).and (Measure.ae_ae_of_ae_prod (ae_clockExists_lbmGMC_prod hγ))
  have hgood_ω := ae_of_normLGFLaw hd hh hgood_g
  have hpath : ∀ᵐ b ∂(bm (0 : Euc d)), (∀ n, GoodAnn n b) ∧ ∃ n, exitBall ((1 / 2) ^ n) b ≤ t :=
    (ae_goodAnn hd).and (ae_exists_exitBall_le hd ht)
  have hXm : ∀ n, Measurable fun z : DistRd d × BrownianPath d =>
      ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q) := fun n =>
    (measurable_annClock_family (measurable_lbmGMC d γ) hlf n).ennreal_ofReal.pow_const _
  have hIm : ∀ n, Measurable fun z : DistRd d × BrownianPath d =>
      (negEvent t n).indicator (1 : BrownianPath d → ℝ≥0∞) z.2 := fun n =>
    (measurable_one.indicator (measurableSet_negEvent t n)).comp measurable_snd
  have hHm : Measurable fun z : DistRd d × BrownianPath d => ∑' n, (negEvent t n).indicator 1 z.2 *
      (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) * ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)) :=
    Measurable.ennreal_tsum fun n => (hIm n).mul (measurable_const.mul (hXm n))
  calc ∫⁻ ω, ∫⁻ b, pcafClock (gmcLog (GMCTilings.alpha d γ) β 0 (h ω)) b t ^ (-q) ∂(bm 0) ∂P
      ≤ ∫⁻ ω, ∫⁻ b, ∑' n, (negEvent t n).indicator 1 b * (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) *
          ENNReal.ofReal (annClock (lbmGMC d γ (h ω)) n b) ^ (-q)) ∂(bm 0) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgood_ω] with ω hω
        obtain ⟨hlfω, hexω⟩ := hω
        refine lintegral_mono_ae ?_
        filter_upwards [hpath, hexω] with b hb hex
        haveI := hlf (h ω)
        exact rpow_neg_pcafClock_le_tsum a hb.1 hex hb.2 hq
    _ = ∫⁻ g, ∫⁻ b, ∑' n, (negEvent t n).indicator 1 b * (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) *
          ENNReal.ofReal (annClock (lbmGMC d γ g) n b) ^ (-q)) ∂(bm 0) ∂(normLGFLaw d) := by
        rw [← hh.map_eq_normLGFLaw hd, lintegral_map hHm.lintegral_prod_right' hh.1.measurable]
    _ = ∫⁻ z, ∑' n, (negEvent t n).indicator 1 z.2 * (ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a|) ^ (-q) *
          ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-q)) ∂((normLGFLaw d).prod (bm (0 : Euc d))) :=
        (lintegral_prod _ hHm.aemeasurable).symm
    _ < ⊤ := lintegral_negSum_lt_top hγ a ht hq

end LBM

end LBMHigherDim
