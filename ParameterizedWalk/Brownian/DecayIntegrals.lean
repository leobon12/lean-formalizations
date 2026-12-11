import ParameterizedWalk.Tiling.DecayMeasure

/-!
# Integrals of Riesz kernels against measures with the decay condition

Blueprint W5, Lemma 9.1 (passage to all centres and radii, Remark 9.1.A) and Lemma 9.6 ((9.10), (9.11)), by dyadic annuli.

* `GlobalDecay μ A s`: `μ(B_r(z)) ≤ A r^s` for all `z`, `r > 0`, i.e. (9.1);
* `DecayCondition.globalDecay`: Lemma 9.1, from the frozen `DecayCondition` on a bounded set carrying `μ`;
* `GlobalDecay.measure_singleton`: no atoms;
* `GlobalDecay.lintegral_ball_rpow_le`: (9.10);
* `GlobalDecay.lintegral_compl_ball_rpow_le`: (9.11).
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Condition (9.1): `μ(B_r(z)) ≤ A r^s` for all `z` and `r > 0`. -/
def GlobalDecay (μ : Measure (Euc d)) (A s : ℝ) : Prop :=
  ∀ (z : Euc d) (r : ℝ), 0 < r → μ (ball z r) ≤ ENNReal.ofReal (A * r ^ s)

/-- **Paper Lemma 9.1**: a measure on a bounded set `D` with the decay condition for centres in `D` and radii `< 1`
satisfies (9.1). -/
theorem DecayCondition.globalDecay {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}
    (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (hD : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) :
    ∃ A : ℝ, 0 < A ∧ GlobalDecay μ A ((d : ℝ) - δ) := by
  have hs : 0 < (d : ℝ) - δ := h.exponent_pos hd
  have hC : 0 < C := h.2.2.1
  have hfin : μ D ≠ ⊤ := (measure_lt_top_of_isBounded h hD).ne
  set M : ℝ := (μ D).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have h2s : (1 : ℝ) ≤ 2 ^ ((d : ℝ) - δ) := Real.one_le_rpow (by norm_num) hs.le
  refine ⟨2 ^ ((d : ℝ) - δ) * (C + M), by positivity, fun z r hr => ?_⟩
  by_cases hmeet : (ball z r ∩ D).Nonempty
  · obtain ⟨y, hyB, hyD⟩ := hmeet
    have hsub : ball z r ⊆ ball y (2 * r) := by
      intro w hw
      rw [mem_ball] at hw hyB ⊢
      have := dist_triangle_right w y z
      linarith
    by_cases h2r : 2 * r < 1
    · refine (measure_mono hsub).trans ((h.2.2.2 y hyD (2 * r) (by positivity) h2r).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (by norm_num) hr.le]
      have hrs : 0 ≤ r ^ ((d : ℝ) - δ) := by positivity
      nlinarith [mul_nonneg (mul_nonneg hM0 (by positivity : (0 : ℝ) ≤ 2 ^ ((d : ℝ) - δ))) hrs]
    · have h1 : μ (ball z r) ≤ μ D := by
        calc μ (ball z r) ≤ μ (D ∪ Dᶜ) := measure_mono (by simp)
          _ ≤ μ D + μ Dᶜ := measure_union_le _ _
          _ = μ D := by rw [hμ, add_zero]
      refine h1.trans ?_
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge : (1 : ℝ) ≤ (2 * r) ^ ((d : ℝ) - δ) :=
        Real.one_le_rpow (not_lt.mp h2r) hs.le
      rw [Real.mul_rpow (by norm_num) hr.le] at hge
      have hrs : 0 ≤ r ^ ((d : ℝ) - δ) := by positivity
      have h3 : 0 ≤ C * (2 ^ ((d : ℝ) - δ) * r ^ ((d : ℝ) - δ)) := by positivity
      nlinarith
  · rw [not_nonempty_iff_eq_empty] at hmeet
    have : μ (ball z r) = 0 := by
      refine measure_mono_null ?_ hμ
      intro w hw hwD
      have : w ∈ ball z r ∩ D := ⟨hw, hwD⟩
      rw [hmeet] at this
      exact this
    rw [this]
    exact zero_le

namespace GlobalDecay

variable {μ : Measure (Euc d)} {A s : ℝ}

/-- A measure with (9.1), `s > 0`, has no atoms (Paper Lemma 9.6). -/
theorem measure_singleton (h : GlobalDecay μ A s) (hs : 0 < s) (x : Euc d) : μ {x} = 0 := by
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (A * r ^ s)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => A * r ^ s) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hs.le))
    have h0 : Tendsto (fun r : ℝ => A * r ^ s) (𝓝[>] 0) (𝓝 0) := by
      have := hc.tendsto
      simp only [Real.zero_rpow hs.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h0
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.2 (mem_ball_self hr))).trans (h x r hr)

/-- The dyadic covering bound behind (9.10), (9.11). -/
lemma lintegral_le_tsum_of_cover {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n)) (hf : ∀ᵐ z ∂ν, ∃ n, z ∈ S n ∧ f z ≤ c n) :
    ∫⁻ z, f z ∂ν ≤ ∑' n, c n * ν (S n) := by
  calc ∫⁻ z, f z ∂ν ≤ ∫⁻ z, ∑' n, (S n).indicator (fun _ => c n) z ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hf] with z ⟨n, hzn, hn⟩
        refine hn.trans (le_trans ?_ (ENNReal.le_tsum n))
        rw [indicator_of_mem hzn]
    _ = ∑' n, ∫⁻ z, (S n).indicator (fun _ => c n) z ∂ν :=
        lintegral_tsum fun n => (measurable_const.indicator (hS n)).aemeasurable
    _ = ∑' n, c n * ν (S n) := by
        simp only [lintegral_indicator_const (hS _)]

/-- `∑ ofReal(K qⁿ) = ofReal(K/(1-q))`. -/
lemma tsum_ofReal_geometric {K q : ℝ} (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, ENNReal.ofReal (K * q ^ n) = ENNReal.ofReal (K / (1 - q)) := by
  have hsum : Summable fun n : ℕ => K * q ^ n := (summable_geometric_of_lt_one hq0 hq1).mul_left K
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

lemma two_pow_rpow (a : ℝ) (ha : 0 < a) (n : ℕ) (β : ℝ) : (a ^ n) ^ β = (a ^ β) ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha.le, mul_comm, Real.rpow_mul ha.le, Real.rpow_natCast]

/-- **(9.10)**: `∫_{B_ε(x)} ‖x - z‖^{-α} μ(dz) ≤ K ε^{s-α}` for `0 ≤ α < s`. -/
theorem lintegral_ball_rpow_le (h : GlobalDecay μ A s) (hA : 0 ≤ A) (hs : 0 < s) {α ε : ℝ} (hα0 : 0 ≤ α)
    (hα : α < s) (hε : 0 < ε) (x : Euc d) :
    ∫⁻ z in ball x ε, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (2 ^ (α + s) * A * ε ^ (s - α) / (1 - (1 / 2 : ℝ) ^ (s - α))) := by
  have hβ : 0 < s - α := by linarith
  set q : ℝ := (1 / 2 : ℝ) ^ (s - α) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  set K : ℝ := 2 ^ (α + s) * A * ε ^ (s - α) with hK
  have hK0 : 0 ≤ K := by positivity
  set c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((ε * (1 / 2 : ℝ) ^ (n + 1)) ^ (-α)) with hc
  set S : ℕ → Set (Euc d) := fun n => ball x (2 * ε * (1 / 2 : ℝ) ^ n) with hS
  have hcover : ∀ᵐ z ∂μ.restrict (ball x ε), ∃ n, z ∈ S n ∧ ENNReal.ofReal (‖x - z‖ ^ (-α)) ≤ c n := by
    have hne : ∀ᵐ z ∂μ.restrict (ball x ε), z ≠ x :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_singleton hs x))
    filter_upwards [hne, ae_restrict_mem measurableSet_ball] with z hzx hzB
    rw [mem_ball, dist_comm, dist_eq_norm] at hzB
    have hpos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hpos hε) ((div_lt_one hε).2 hzB).le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, ?_, ?_⟩
    · rw [mem_ball, dist_comm, dist_eq_norm]
      rw [div_le_iff₀ hε] at hn2
      have : 0 < (1 / 2 : ℝ) ^ n * ε := by positivity
      nlinarith
    · refine ENNReal.ofReal_le_ofReal ?_
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      rw [lt_div_iff₀ hε] at hn1
      linarith
  calc ∫⁻ z in ball x ε, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ
      ≤ ∑' n, c n * (μ.restrict (ball x ε)) (S n) :=
        lintegral_le_tsum_of_cover (fun n => measurableSet_ball) hcover
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * q ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hr : 0 < 2 * ε * (1 / 2 : ℝ) ^ n := by positivity
        calc c n * (μ.restrict (ball x ε)) (S n) ≤ c n * μ (S n) :=
              mul_le_mul_right (Measure.restrict_apply_le _ _) _
          _ ≤ c n * ENNReal.ofReal (A * (2 * ε * (1 / 2 : ℝ) ^ n) ^ s) :=
              mul_le_mul_right (h x _ hr) _
          _ = ENNReal.ofReal (K * q ^ n) := by
              rw [hc]
              simp only
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have e1 : (ε * (1 / 2 : ℝ) ^ (n + 1)) ^ (-α) =
                  ε ^ (-α) * 2 ^ α * ((1 / 2 : ℝ) ^ n) ^ (-α) := by
                have e0 : (1 / 2 : ℝ) ^ (-α) = 2 ^ α := by
                  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                    Real.rpow_neg (by norm_num), inv_inv]
                have h1 : ε * (1 / 2 : ℝ) ^ (n + 1) = ε * (1 / 2 : ℝ) ^ n * (1 / 2) := by
                  rw [pow_succ]; ring
                have h2 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
                rw [h1, Real.mul_rpow (mul_nonneg hε.le h2) (by norm_num), Real.mul_rpow hε.le h2, e0]
                ring
              have e2 : (2 * ε * (1 / 2 : ℝ) ^ n) ^ s = 2 ^ s * ε ^ s * ((1 / 2 : ℝ) ^ n) ^ s := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by norm_num) hε.le]
              rw [e1, e2, hK, hq, ← two_pow_rpow (1 / 2) (by norm_num), Real.rpow_add (by norm_num),
                Real.rpow_sub hε, Real.rpow_sub (by positivity), Real.rpow_neg hε.le,
                Real.rpow_neg (by positivity)]
              have hu : ((1 / 2 : ℝ) ^ n) ^ α ≠ 0 := by positivity
              have hv : ε ^ α ≠ 0 := by positivity
              field_simp
    _ = ENNReal.ofReal (K / (1 - q)) := tsum_ofReal_geometric hK0 hq0 hq1

/-- **(9.11)**: `∫_{ℝ^d ∖ B_ε(x)} ‖x - z‖^{-α} μ(dz) ≤ K ε^{s-α}` for `α > s`. -/
theorem lintegral_compl_ball_rpow_le (h : GlobalDecay μ A s) (hA : 0 ≤ A) {α ε : ℝ} (hα0 : 0 ≤ α)
    (hα : s < α) (hε : 0 < ε) (x : Euc d) :
    ∫⁻ z in (ball x ε)ᶜ, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (2 ^ s * A * ε ^ (s - α) / (1 - (2 : ℝ) ^ (s - α))) := by
  have hβ : s - α < 0 := by linarith
  set q : ℝ := (2 : ℝ) ^ (s - α) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  set K : ℝ := 2 ^ s * A * ε ^ (s - α) with hK
  have hK0 : 0 ≤ K := by positivity
  set c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((ε * (2 : ℝ) ^ n) ^ (-α)) with hc
  set S : ℕ → Set (Euc d) := fun n => ball x (ε * (2 : ℝ) ^ (n + 1)) with hS
  have hcover : ∀ᵐ z ∂μ.restrict (ball x ε)ᶜ, ∃ n, z ∈ S n ∧ ENNReal.ofReal (‖x - z‖ ^ (-α)) ≤ c n := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hzB : ε ≤ ‖x - z‖ := by
      have := hz
      rwa [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at this
    have hu : 1 ≤ ‖x - z‖ / ε := (one_le_div hε).2 hzB
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hu (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_, ?_⟩
    · rw [mem_ball, dist_comm, dist_eq_norm]
      rw [div_lt_iff₀ hε] at hn2
      linarith
    · refine ENNReal.ofReal_le_ofReal ?_
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      rw [le_div_iff₀ hε] at hn1
      linarith
  calc ∫⁻ z in (ball x ε)ᶜ, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ
      ≤ ∑' n, c n * (μ.restrict (ball x ε)ᶜ) (S n) :=
        lintegral_le_tsum_of_cover (fun n => measurableSet_ball) hcover
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * q ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hr : 0 < ε * (2 : ℝ) ^ (n + 1) := by positivity
        calc c n * (μ.restrict (ball x ε)ᶜ) (S n) ≤ c n * μ (S n) :=
              mul_le_mul_right (Measure.restrict_apply_le _ _) _
          _ ≤ c n * ENNReal.ofReal (A * (ε * (2 : ℝ) ^ (n + 1)) ^ s) :=
              mul_le_mul_right (h x _ hr) _
          _ = ENNReal.ofReal (K * q ^ n) := by
              rw [hc]
              simp only
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have e1 : (ε * (2 : ℝ) ^ n) ^ (-α) = ε ^ (-α) * ((2 : ℝ) ^ n) ^ (-α) :=
                Real.mul_rpow hε.le (by positivity)
              have e2 : (ε * (2 : ℝ) ^ (n + 1)) ^ s = ε ^ s * 2 ^ s * ((2 : ℝ) ^ n) ^ s := by
                rw [pow_succ, Real.mul_rpow hε.le (by positivity), Real.mul_rpow (by positivity) (by norm_num)]
                ring
              rw [e1, e2, hK, hq, ← two_pow_rpow 2 (by norm_num), Real.rpow_sub hε,
                Real.rpow_sub (by positivity), Real.rpow_neg hε.le, Real.rpow_neg (by positivity)]
              have hu : ((2 : ℝ) ^ n) ^ α ≠ 0 := by positivity
              have hv : ε ^ α ≠ 0 := by positivity
              field_simp
    _ = ENNReal.ofReal (K / (1 - q)) := tsum_ofReal_geometric hK0 hq0 hq1

end GlobalDecay

end ParameterizedWalk
