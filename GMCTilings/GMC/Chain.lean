import Mathlib

/-!
# Chaining: `L²`-Lipschitz increments give an almost sure limit through all real `δ`

`Y : ℝ → Ω → ℝ` is continuous in `δ > 0` for every `ω`, and `E (Y_s - Y_t)² ≤ A² (s-t)²` for `t ≤ s ≤ 2t ≤ 2δ₀`. Then almost surely `lim_{δ ↓ 0} Y_δ` exists through all real
`δ`, and the limit `L` satisfies `E (Y_δ - L)² ≤ A² δ²` for `δ ≤ δ₀` (`exists_ae_tendsto_of_sq_incr_le`).

This replaces T3's pathwise `δ`-derivative of `Λ_δ` in the proof of Lemma 4.C.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The dyadic points of `[a, 2a]`. -/
noncomputable def dyPt (a : ℝ) (k i : ℕ) : ℝ := a + (i : ℝ) * a / 2 ^ k

theorem dyPt_zero (a : ℝ) (k : ℕ) : dyPt a k 0 = a := by simp [dyPt]

theorem dyPt_succ_two_mul (a : ℝ) (k j : ℕ) : dyPt a (k + 1) (2 * j) = dyPt a k j := by
  unfold dyPt
  push_cast
  field_simp
  ring

theorem dyPt_mem {a : ℝ} (ha : 0 < a) {k i : ℕ} (hi : i ≤ 2 ^ k) : dyPt a k i ∈ Icc a (2 * a) := by
  unfold dyPt
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hi' : (i : ℝ) ≤ 2 ^ k := by exact_mod_cast hi
  constructor
  · have : 0 ≤ (i : ℝ) * a / 2 ^ k := by positivity
    linarith
  · have : (i : ℝ) * a / 2 ^ k ≤ a := by
      rw [div_le_iff₀ h2]
      nlinarith
    linarith

theorem dyPt_step (a : ℝ) (k i : ℕ) : dyPt a k (i + 1) - dyPt a k i = a / 2 ^ k := by
  unfold dyPt
  push_cast
  ring

/-- The dyadic square sum. -/
noncomputable def dyV (Y : ℝ → Ω → ℝ) (a : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ k), (Y (dyPt a k (i + 1)) ω - Y (dyPt a k i) ω) ^ 2

omit [MeasurableSpace Ω] in
theorem dyV_nonneg (Y : ℝ → Ω → ℝ) (a : ℝ) (k : ℕ) (ω : Ω) : 0 ≤ dyV Y a k ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace Ω] in
theorem abs_incr_le_sqrt_dyV (Y : ℝ → Ω → ℝ) (a : ℝ) (k : ℕ) (ω : Ω) {i : ℕ} (hi : i < 2 ^ k) :
    |Y (dyPt a k (i + 1)) ω - Y (dyPt a k i) ω| ≤ Real.sqrt (dyV Y a k ω) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => (Y (dyPt a k (i + 1)) ω - Y (dyPt a k i) ω) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 hi)

omit [MeasurableSpace Ω] in
/-- The chain: from `a` to a dyadic point through the levels. -/
theorem abs_chain_le (Y : ℝ → Ω → ℝ) (a : ℝ) (ω : Ω) (K : ℕ) :
    ∀ i ≤ 2 ^ K, |Y (dyPt a K i) ω - Y a ω| ≤ ∑ k ∈ Finset.range (K + 1), Real.sqrt (dyV Y a k ω) := by
  induction K with
  | zero =>
    intro i hi
    have hi' : i ≤ 1 := by simpa using hi
    interval_cases i
    · simp only [dyPt_zero, sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    · have h := abs_incr_le_sqrt_dyV Y a 0 ω (i := 0) (by norm_num)
      rw [dyPt_zero] at h
      simpa using h
  | succ K ih =>
    intro i hi
    rw [Finset.sum_range_succ]
    have hnn : 0 ≤ Real.sqrt (dyV Y a (K + 1) ω) := Real.sqrt_nonneg _
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have hj : j ≤ 2 ^ K := by
        rw [pow_succ] at hi
        omega
      rw [dyPt_succ_two_mul]
      have := ih j hj
      linarith
    · have hj : j < 2 ^ K := by
        rw [pow_succ] at hi
        omega
      have h1 := ih j hj.le
      have h2 := abs_incr_le_sqrt_dyV Y a (K + 1) ω (i := 2 * j) (by rw [pow_succ]; omega)
      rw [dyPt_succ_two_mul] at h2
      have h3 := abs_sub_le (Y (dyPt a (K + 1) (2 * j + 1)) ω) (Y (dyPt a K j) ω) (Y a ω)
      linarith

/-- The tail variable of a block. -/
noncomputable def dyT (Y : ℝ → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (Real.sqrt (dyV Y a k ω))

omit [MeasurableSpace Ω] in
theorem ofReal_abs_chain_le (Y : ℝ → Ω → ℝ) (a : ℝ) (ω : Ω) {K i : ℕ} (hi : i ≤ 2 ^ K) :
    ENNReal.ofReal |Y (dyPt a K i) ω - Y a ω| ≤ dyT Y a ω := by
  refine (ENNReal.ofReal_le_ofReal (abs_chain_le Y a ω K i hi)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _]
  exact ENNReal.sum_le_tsum _

omit [MeasurableSpace Ω] in
/-- Off the dyadic points, by continuity. -/
theorem ofReal_abs_le_dyT {Y : ℝ → Ω → ℝ} {a : ℝ} (ha : 0 < a) {ω : Ω} (hc : ContinuousOn (fun δ => Y δ ω) (Ioi 0))
    {δ : ℝ} (hδ : δ ∈ Icc a (2 * a)) : ENNReal.ofReal |Y δ ω - Y a ω| ≤ dyT Y a ω := by
  -- the dyadic approximation from below
  let i : ℕ → ℕ := fun K => ⌊(δ - a) / a * 2 ^ K⌋₊
  have hδa : 0 ≤ (δ - a) / a := div_nonneg (by linarith [hδ.1]) ha.le
  have hδ1 : (δ - a) / a ≤ 1 := by
    rw [div_le_one ha]
    linarith [hδ.2]
  have hi : ∀ K, i K ≤ 2 ^ K := by
    intro K
    have h1 : (i K : ℝ) ≤ (δ - a) / a * 2 ^ K := Nat.floor_le (by positivity)
    have h2 : (δ - a) / a * 2 ^ K ≤ 2 ^ K := by
      have : (0 : ℝ) < 2 ^ K := by positivity
      nlinarith
    exact_mod_cast h1.trans h2
  have hlim : Tendsto (fun K => dyPt a K (i K)) atTop (𝓝 δ) := by
    have hdiff : ∀ K, |dyPt a K (i K) - δ| ≤ a * (1 / 2) ^ K := by
      intro K
      have h1 : (i K : ℝ) ≤ (δ - a) / a * 2 ^ K := Nat.floor_le (by positivity)
      have h2 : (δ - a) / a * 2 ^ K < (i K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (0 : ℝ) < 2 ^ K := by positivity
      have e : dyPt a K (i K) - δ = a * (((i K : ℝ) - (δ - a) / a * 2 ^ K) / 2 ^ K) := by
        unfold dyPt
        field_simp
        ring
      rw [e, abs_mul, abs_of_pos ha]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      rw [abs_div, abs_of_pos h3, div_pow, one_pow]
      refine div_le_div_of_nonneg_right ?_ h3.le
      rw [abs_le]
      constructor <;> linarith
    have hgeo : Tendsto (fun K : ℕ => a * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul a
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun K => ?_) hgeo
    rw [Real.dist_eq]
    exact hdiff K
  have hδ0 : δ ∈ Ioi (0 : ℝ) := lt_of_lt_of_le ha hδ.1
  have hcts := (hc δ hδ0).continuousAt (Ioi_mem_nhds hδ0)
  have hY : Tendsto (fun K => Y (dyPt a K (i K)) ω) atTop (𝓝 (Y δ ω)) := hcts.tendsto.comp hlim
  have hlim2 : Tendsto (fun K => ENNReal.ofReal |Y (dyPt a K (i K)) ω - Y a ω|) atTop (𝓝 (ENNReal.ofReal |Y δ ω - Y a ω|)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hY.sub_const _).abs)
  exact le_of_tendsto' hlim2 fun K => ofReal_abs_chain_le Y a ω (hi K)

section Prob

variable [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {δ₀ A : ℝ}

/-- The block estimate: `E T_a ≤ 4 A a`. -/
theorem lintegral_dyT_le (hA : 0 < A) {a : ℝ} (ha : 0 < a) (hm : ∀ δ, 0 < δ → Measurable (Y δ))
    (hint : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ 2 * a → Integrable (fun ω => (Y s ω - Y t ω) ^ 2) P)
    (hinc : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ 2 * a → ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P ≤ A ^ 2 * (s - t) ^ 2) :
    ∫⁻ ω, dyT Y a ω ∂P ≤ ENNReal.ofReal (4 * (A * a)) := by
  have hmV : ∀ k, Measurable (dyV Y a k) := by
    intro k
    refine Finset.measurable_sum _ fun i hi => ?_
    have h1 := dyPt_mem ha (k := k) (i := i + 1) (Finset.mem_range.1 hi)
    have h2 := dyPt_mem ha (k := k) (i := i) (Finset.mem_range.1 hi).le
    exact ((hm _ (ha.trans_le h1.1)).sub (hm _ (ha.trans_le h2.1))).pow_const 2
  have hstep : ∀ k i, i < 2 ^ k → Integrable (fun ω => (Y (dyPt a k (i + 1)) ω - Y (dyPt a k i) ω) ^ 2) P ∧
      ∫ ω, (Y (dyPt a k (i + 1)) ω - Y (dyPt a k i) ω) ^ 2 ∂P ≤ A ^ 2 * (a / 2 ^ k) ^ 2 := by
    intro k i hi
    have h1 := dyPt_mem ha (k := k) (i := i + 1) hi
    have h2 := dyPt_mem ha (k := k) (i := i) hi.le
    have hs := dyPt_step a k i
    have ht0 : 0 < dyPt a k i := ha.trans_le h2.1
    have hstep0 : 0 < a / 2 ^ k := by positivity
    have hle1 : dyPt a k i ≤ dyPt a k (i + 1) := by linarith
    have hle2 : dyPt a k (i + 1) ≤ 2 * dyPt a k i := by
      have : a / 2 ^ k ≤ a := div_le_self ha.le (one_le_pow₀ (by norm_num))
      have := h2.1
      linarith
    refine ⟨hint _ _ ht0 hle1 hle2 h1.2, ?_⟩
    have := hinc _ _ ht0 hle1 hle2 h1.2
    rwa [hs] at this
  have hVint : ∀ k, Integrable (dyV Y a k) P := fun k =>
    integrable_finsetSum _ fun i hi => (hstep k i (Finset.mem_range.1 hi)).1
  have hVle : ∀ k, ∫ ω, dyV Y a k ω ∂P ≤ (A * a * (3 / 4) ^ k) ^ 2 := by
    intro k
    unfold dyV
    rw [integral_finsetSum _ fun i hi => (hstep k i (Finset.mem_range.1 hi)).1]
    calc ∑ i ∈ Finset.range (2 ^ k), ∫ ω, (Y (dyPt a k (i + 1)) ω - Y (dyPt a k i) ω) ^ 2 ∂P
        ≤ ∑ _i ∈ Finset.range (2 ^ k), A ^ 2 * (a / 2 ^ k) ^ 2 :=
          Finset.sum_le_sum fun i hi => (hstep k i (Finset.mem_range.1 hi)).2
      _ = (A * a) ^ 2 * (1 / 2) ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rw [div_pow, ← pow_mul, one_div, inv_pow]
          have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          have e : (2 : ℝ) ^ (k * 2) = 2 ^ k * 2 ^ k := by rw [mul_two, pow_add]
          rw [e, mul_pow]
          field_simp
      _ ≤ (A * a) ^ 2 * ((3 / 4) ^ k) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← pow_mul, mul_comm k 2, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = _ := by ring
  -- `E √V_k ≤ c_k`, by `√V ≤ (V/c + c)/2`
  have hsq : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.sqrt (dyV Y a k ω)) ∂P ≤ ENNReal.ofReal (A * a * (3 / 4) ^ k) := by
    intro k
    set c := A * a * (3 / 4 : ℝ) ^ k with hc
    have hc0 : 0 < c := by positivity
    have hle : ∀ ω, ENNReal.ofReal (Real.sqrt (dyV Y a k ω)) ≤ ENNReal.ofReal ((dyV Y a k ω / c + c) / 2) := by
      intro ω
      refine ENNReal.ofReal_le_ofReal ?_
      have hV := dyV_nonneg Y a k ω
      have h1 := Real.sq_sqrt hV
      have h2 := sq_nonneg (Real.sqrt (dyV Y a k ω) - c)
      have h3 : Real.sqrt (dyV Y a k ω) * c ≤ (dyV Y a k ω + c ^ 2) / 2 := by nlinarith
      rw [show (dyV Y a k ω / c + c) / 2 = ((dyV Y a k ω + c ^ 2) / 2) / c by field_simp]
      rw [le_div_iff₀ hc0]
      exact h3
    refine (lintegral_mono hle).trans ?_
    have hi : Integrable (fun ω => (dyV Y a k ω / c + c) / 2) P :=
      (((hVint k).div_const c).add (integrable_const c)).div_const 2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => by
      have := dyV_nonneg Y a k ω
      positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_add ((hVint k).div_const c) (integrable_const c), integral_div, integral_const]
    simp only [probReal_univ, one_smul]
    have h4 := hVle k
    rw [← hc] at h4
    have h5 : (∫ ω, dyV Y a k ω ∂P) / c ≤ c := by
      rw [div_le_iff₀ hc0]
      nlinarith
    linarith
  unfold dyT
  have hmk : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (Real.sqrt (dyV Y a k ω))) P := fun k =>
    ((hmV k).sqrt.ennreal_ofReal).aemeasurable
  rw [lintegral_tsum hmk]
  refine (ENNReal.tsum_le_tsum hsq).trans ?_
  have hsum : Summable fun k : ℕ => A * a * (3 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring

/-- The deterministic core: summable oscillations over dyadic blocks give a limit at `0+`. -/
theorem exists_tendsto_of_summable_block {y : ℝ → ℝ} (hδ₀ : 0 < δ₀) {τ : ℕ → ℝ} (hτ : Summable τ)
    (hb : ∀ n δ, δ ∈ Icc (δ₀ * (1 / 2) ^ (n + 1)) (2 * (δ₀ * (1 / 2) ^ (n + 1))) → |y δ - y (δ₀ * (1 / 2) ^ (n + 1))| ≤ τ n) :
    ∃ L, Tendsto y (𝓝[>] 0) (𝓝 L) := by
  set a : ℕ → ℝ := fun n => δ₀ * (1 / 2) ^ (n + 1) with ha
  have hapos : ∀ n, 0 < a n := fun n => by positivity
  have hdbl : ∀ n, a n = 2 * a (n + 1) := fun n => by
    simp only [ha]
    rw [pow_succ _ (n + 1)]
    ring
  have hd : ∀ n, dist (y (a n)) (y (a n.succ)) ≤ τ (n + 1) := by
    intro n
    rw [Real.dist_eq]
    refine hb (n + 1) (a n) ⟨?_, ?_⟩
    · have := hdbl n
      have := hapos (n + 1)
      show a (n + 1) ≤ a n
      linarith
    · exact (hdbl n).le
  have hsum : Summable fun n => τ (n + 1) := (summable_nat_add_iff 1).2 hτ
  have hcau : CauchySeq fun n => y (a n) := cauchySeq_of_dist_le_of_summable _ hd hsum
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := _root_.tendsto_sum_nat_add τ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  have hmem : Ioo 0 (a N) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (hapos N)
  filter_upwards [hmem] with δ hδ
  have hratio0 : 0 < δ / δ₀ := div_pos hδ.1 hδ₀
  have hratioN : δ / δ₀ < (1 / 2) ^ (N + 1) := by
    rw [div_lt_iff₀ hδ₀, mul_comm]
    exact hδ.2
  have hratio1 : δ / δ₀ ≤ 1 := hratioN.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hratio0 hratio1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmN : N ≤ m := by
    by_contra hlt
    have hlt' : m + 1 ≤ N := by omega
    have : ((1 : ℝ) / 2) ^ (N + 1) ≤ (1 / 2) ^ (m + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hδm : δ ∈ Icc (a m) (2 * a m) := by
    constructor
    · have := mul_le_mul_of_nonneg_left hm1.le hδ₀.le
      rw [mul_div_cancel₀ _ hδ₀.ne'] at this
      exact this
    · have := mul_le_mul_of_nonneg_left hm2 hδ₀.le
      rw [mul_div_cancel₀ _ hδ₀.ne'] at this
      refine this.trans (le_of_eq ?_)
      simp only [ha]
      rw [pow_succ]
      ring
  have h1 := hb m δ hδm
  have h2 := dist_le_tsum_of_dist_le_of_tendsto (fun n => τ (n + 1)) hd hsum hL m
  have h3 := hN m hmN
  rw [Real.dist_eq, sub_zero] at h3
  have e : τ m + ∑' k, τ (m + k + 1) = ∑' k, τ (k + m) := by
    have hs2 : Summable fun k => τ (k + m) := (summable_nat_add_iff m).2 hτ
    have := hs2.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, zero_add] at this
    rw [← this]
    congr 1
    refine tsum_congr fun k => ?_
    congr 1
    omega
  have h4 : |∑' k, τ (k + m)| < ε := h3
  calc dist (y δ) L ≤ dist (y δ) (y (a m)) + dist (y (a m)) L := dist_triangle _ _ _
    _ ≤ τ m + ∑' k, τ (m + k + 1) := by
        rw [Real.dist_eq (y δ)]
        refine add_le_add h1 ?_
        simpa [add_assoc] using h2
    _ = ∑' k, τ (k + m) := e
    _ < ε := (le_abs_self _).trans_lt h4

theorem measurable_dyT {a : ℝ} (ha : 0 < a) (hm : ∀ δ, 0 < δ → Measurable (Y δ)) : Measurable (dyT Y a) := by
  refine Measurable.tsum fun k => ?_
  have hmV : Measurable (dyV Y a k) := by
    refine Finset.measurable_sum _ fun i hi => ?_
    have h1 := dyPt_mem ha (k := k) (i := i + 1) (Finset.mem_range.1 hi)
    have h2 := dyPt_mem ha (k := k) (i := i) (Finset.mem_range.1 hi).le
    exact ((hm _ (ha.trans_le h1.1)).sub (hm _ (ha.trans_le h2.1))).pow_const 2
  exact hmV.sqrt.ennreal_ofReal

/-- **The almost sure limit through all `δ`.** -/
theorem exists_ae_tendsto_of_sq_incr_le (hA : 0 < A) (hδ₀ : 0 < δ₀) (hm : ∀ δ, 0 < δ → Measurable (Y δ))
    (hc : ∀ ω, ContinuousOn (fun δ => Y δ ω) (Ioi 0))
    (hint : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → Integrable (fun ω => (Y s ω - Y t ω) ^ 2) P)
    (hinc : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P ≤ A ^ 2 * (s - t) ^ 2) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun δ => Y δ ω) (𝓝[>] 0) (𝓝 L) := by
  set a : ℕ → ℝ := fun n => δ₀ * (1 / 2) ^ (n + 1) with ha
  have hapos : ∀ n, 0 < a n := fun n => by positivity
  have h2a : ∀ n, 2 * a n ≤ δ₀ := fun n => by
    simp only [ha]
    have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ]
    nlinarith
  have hblock : ∀ n, ∫⁻ ω, dyT Y (a n) ω ∂P ≤ ENNReal.ofReal (4 * (A * a n)) := fun n =>
    lintegral_dyT_le hA (hapos n) hm (fun t s h1 h2 h3 h4 => hint t s h1 h2 h3 (h4.trans (h2a n)))
      (fun t s h1 h2 h3 h4 => hinc t s h1 h2 h3 (h4.trans (h2a n)))
  have hmT : ∀ n, Measurable (dyT Y (a n)) := fun n => measurable_dyT (hapos n) hm
  have hsumfin : ∫⁻ ω, ∑' n, dyT Y (a n) ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hmT n).aemeasurable]
    have hs : Summable fun n : ℕ => 4 * (A * a n) := by
      refine (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ))).mul_left
        δ₀).mul_left A |>.mul_left 4 |>.congr fun n => ?_
      simp only [ha]
      rw [pow_succ]
      ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hblock)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hapos n; positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hae := ae_lt_top' (Measurable.tsum hmT).aemeasurable hsumfin
  filter_upwards [hae] with ω hω
  have hne : ∑' n, dyT Y (a n) ω ≠ ⊤ := hω.ne
  have hτ : Summable fun n => (dyT Y (a n) ω).toReal := ENNReal.summable_toReal hne
  have hfin : ∀ n, dyT Y (a n) ω ≠ ⊤ := fun n => ne_top_of_le_ne_top hne (ENNReal.le_tsum (f := fun n => dyT Y (a n) ω) n)
  refine exists_tendsto_of_summable_block hδ₀ hτ fun n δ hδ => ?_
  exact (ENNReal.ofReal_le_iff_le_toReal (hfin n)).1 (ofReal_abs_le_dyT (hapos n) (hc ω) hδ)

omit [IsProbabilityMeasure P] in
/-- The second-moment bound in `eLpNorm` form. -/
theorem eLpNorm_two_le_of_integral_sq_le {X : Ω → ℝ} (hX : Integrable (fun ω => X ω ^ 2) P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ ω, X ω ^ 2 ∂P ≤ c ^ 2) : eLpNorm X 2 P ≤ ENNReal.ofReal c := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, one_div]
  have e : ∀ ω, ‖X ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (X ω ^ 2) := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hX (ae_of_all _ fun ω => sq_nonneg _)]
  have h1 : ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) ≤ ENNReal.ofReal c ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hc]
    exact ENNReal.ofReal_le_ofReal h
  calc ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) ^ (2⁻¹ : ℝ) ≤ (ENNReal.ofReal c ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal c := by
        rw [← ENNReal.rpow_mul]
        norm_num

/-- The `L²`-Lipschitz bound, on all of `(0, δ₀]`. -/
theorem eLpNorm_sub_le (hA : 0 ≤ A) (hm : ∀ δ, 0 < δ → Measurable (Y δ))
    (hint : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → Integrable (fun ω => (Y s ω - Y t ω) ^ 2) P)
    (hinc : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P ≤ A ^ 2 * (s - t) ^ 2) (k : ℕ) :
    ∀ t s, 0 < t → t ≤ s → s ≤ 2 ^ k * t → s ≤ δ₀ → eLpNorm (fun ω => Y s ω - Y t ω) 2 P ≤ ENNReal.ofReal (A * (s - t)) := by
  have hblock : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ →
      eLpNorm (fun ω => Y s ω - Y t ω) 2 P ≤ ENNReal.ofReal (A * (s - t)) := by
    intro t s h1 h2 h3 h4
    refine eLpNorm_two_le_of_integral_sq_le (hint t s h1 h2 h3 h4) (mul_nonneg hA (by linarith)) ?_
    rw [mul_pow]
    exact hinc t s h1 h2 h3 h4
  induction k with
  | zero =>
    intro t s h1 h2 h3 h4
    refine hblock t s h1 h2 ?_ h4
    simp only [pow_zero, one_mul] at h3
    linarith
  | succ k ih =>
    intro t s h1 h2 h3 h4
    rcases le_or_gt s (2 * t) with h5 | h5
    · exact hblock t s h1 h2 h5 h4
    · have h6 : 2 * t ≤ δ₀ := h5.le.trans h4
      have h7 := ih (2 * t) s (by positivity) h5.le (by
        rw [pow_succ] at h3
        linarith) h4
      have h8 := hblock t (2 * t) h1 (by linarith) le_rfl h6
      have e : (fun ω => Y s ω - Y t ω) = (fun ω => Y s ω - Y (2 * t) ω) + fun ω => Y (2 * t) ω - Y t ω := by
        funext ω
        simp
      rw [e]
      have hms : AEStronglyMeasurable (fun ω => Y s ω - Y (2 * t) ω) P :=
        ((hm s (by linarith)).sub (hm _ (by positivity))).aestronglyMeasurable
      have hmt : AEStronglyMeasurable (fun ω => Y (2 * t) ω - Y t ω) P :=
        ((hm _ (by positivity)).sub (hm t h1)).aestronglyMeasurable
      refine (eLpNorm_add_le hms hmt (by norm_num)).trans ?_
      refine (add_le_add h7 h8).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hA (by linarith)) (mul_nonneg hA (by linarith))]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring

/-- The rate of the `L²` limit: `‖Y_δ - L‖₂ ≤ A δ`. -/
theorem eLpNorm_sub_limit_le (hA : 0 ≤ A) (hm : ∀ δ, 0 < δ → Measurable (Y δ))
    (hint : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → Integrable (fun ω => (Y s ω - Y t ω) ^ 2) P)
    (hinc : ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P ≤ A ^ 2 * (s - t) ^ 2) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun δ => Y δ ω) (𝓝[>] 0) (𝓝 (L ω))) {δ : ℝ} (hδ : 0 < δ) (hδ₀' : δ ≤ δ₀) :
    eLpNorm (fun ω => Y δ ω - L ω) 2 P ≤ ENNReal.ofReal (A * δ) := by
  let a : ℕ → ℝ := fun n => δ * (1 / 2) ^ n
  have hapos : ∀ n, 0 < a n := fun n => by positivity
  have hale : ∀ n, a n ≤ δ := fun n => by
    have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [a]
    nlinarith
  have hseq : Tendsto a atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hapos n⟩
    simpa [a] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul δ
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y δ ω - Y (a n) ω) atTop (𝓝 (Y δ ω - L ω)) := by
    filter_upwards [hL] with ω hω
    exact tendsto_const_nhds.sub (hω.comp hseq)
  have hfm : ∀ n, AEStronglyMeasurable (fun ω => Y δ ω - Y (a n) ω) P := fun n =>
    ((hm δ hδ).sub (hm _ (hapos n))).aestronglyMeasurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hfm _ hlim).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  have h1 := eLpNorm_sub_le hA hm hint hinc n (a n) δ (hapos n) (hale n) (by
    simp only [a]
    rw [← mul_assoc, mul_comm, ← mul_assoc, ← mul_pow]
    norm_num) hδ₀'
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have := hapos n
  exact mul_le_mul_of_nonneg_left (by linarith) hA

end Prob

end GMCTilings
