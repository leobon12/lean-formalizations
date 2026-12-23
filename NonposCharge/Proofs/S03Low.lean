import NonposCharge.Proofs.S03LowCla

/-!
# Lemma 3.6 (`lem:lowratio`): lower ratio and exponent

The order is (c), (b), (a). For (b) the library's limit for a fixed quantile of `T_n` is used; the quantile of level `min(p_*,1)/2` is comparable to `a_n`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- The lower bound in (c). -/
theorem ratio_lower_const (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (U : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s u : ℝ≥0), u ≤ U → c * S.a ξ s ≤ S.a ξ (s + u) := by
  obtain ⟨m, hm, hUm⟩ := ((lower_claim hd K hξ one_pos).and (eventually_ge_atTop ⌈U⌉₊)).exists
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  have hb := S₀.a_pos hξ m
  have h2 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  refine ⟨(2 : ℝ) ^ (-1 * (m : ℝ)) * S₀.a ξ m / (2 : ℝ) ^ (ξ ^ 2 * m / 2), div_pos (mul_pos (h2 _) hb) (h2 _), fun {Ω} _ {P} S s u hu => ?_⟩
  have hum : u ≤ m := hu.trans (Nat.ceil_le.1 hUm)
  have h3 := hm S s
  have h4 := (normalizer_upper_ratio hd hξ S).2 (s + u) (m - u)
  rw [add_assoc, add_tsub_cancel_of_le hum] at h4
  have h5 : (2 : ℝ) ^ (ξ ^ 2 * ((m - u : ℝ≥0) : ℝ) / 2) ≤ (2 : ℝ) ^ (ξ ^ 2 * m / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((m - u : ℝ≥0) : ℝ) ≤ m := by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - u ≤ m)
    gcongr
  have h6 := h3.trans (h4.trans (mul_le_mul_of_nonneg_right h5 (S.a_pos hξ _).le))
  rw [S.a_eq S₀ ξ m] at h6
  rw [div_mul_eq_mul_div, div_le_iff₀ (h2 _)]
  linarith

/-- The upper bound in (c). -/
theorem ratio_upper_const (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (s u : ℝ≥0) (U : ℝ) (hu : (u : ℝ) ≤ U) : S.a ξ (s + u) ≤ (2 : ℝ) ^ (ξ ^ 2 * U / 2) * S.a ξ s := by
  refine ((normalizer_upper_ratio hd hξ S).2 s u).trans (mul_le_mul_of_nonneg_right ?_ (S.a_pos hξ s).le)
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)

/-- (b) along the integers. -/
theorem tendsto_log_a_nat (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    Tendsto (fun n : ℕ => Real.logb 2 (S.a ξ n) / n) atTop (𝓝 (-chi K ξ)) := by
  have := S.isProbabilityMeasure
  obtain ⟨p, hp, hcheap⟩ := cheap_crossing hd K hξ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u : ℝ := min p 1 / 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by have := min_le_right p 1; linarith
  have hup : u ≤ p := by have := min_le_left p 1; linarith
  have hlim := crossingQuantile_annularQ_limit hd K hξ hu0 hu1 S.isDyadicRealization
  set Q : ℕ → ℝ := crossingQuantile P ξ (fun n : ℕ => S.H 0 n) u with hQ
  have hbound : ∀ n : ℕ, u / 2 * S.a ξ n ≤ Q n ∧ Q n ≤ 2 * S.a ξ n := fun n => by
    have ha := S.a_pos hξ n
    have hD : ∀ ω, S.T ξ n ω = ENNReal.ofReal (HigherDimLQGMetric.DGZ.acrossDist ξ (fun z => S.H 0 n z ω) 0 2 1) := fun ω => by
      rw [← ENNReal.ofReal_toReal (S.T_lt_top ξ n ω).ne, S.toReal_T]
      rfl
    have hDm : Measurable (crossingDistance ξ (fun n : ℕ => S.H 0 n) n) :=
      by
      have e : crossingDistance ξ (fun n : ℕ => S.H 0 n) n = fun ω => (S.T ξ n ω).toReal := funext fun ω => (S.toReal_T ξ n ω).symm
      rw [e]
      exact (S.measurable_T ξ n).ennreal_toReal
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) hDm.aemeasurable).2 inferInstance
    have hu0' : 0 < ENNReal.ofReal u := ENNReal.ofReal_pos.2 hu0
    have hu1' : ENNReal.ofReal u < 1 := by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hu1
    constructor
    · refine le_lowerQuantile_of_measure_lt hDm.aemeasurable hu0' hu1' (lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hu0).2 (half_lt_self hu0)))
      refine (measure_mono fun ω hω => ?_).trans (measure_T_lt_le S hξ n (half_pos hu0))
      change S.T ξ n ω < _
      rw [hD]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hω
    · refine (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hu0' hu1').1 ?_
      rw [Measure.map_apply hDm measurableSet_Iic]
      refine ((ENNReal.ofReal_le_ofReal hup).trans (hcheap S n)).trans (measure_mono fun ω hω => ?_)
      have h1 : S.T ξ n ω ≤ _ := hω
      rw [hD] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hlogs : ∀ n : ℕ, |Real.log (Q n) - Real.log (S.a ξ n)| ≤ |Real.log (u / 2)| + Real.log 2 := fun n => by
    have ha := S.a_pos hξ n
    obtain ⟨h1, h2⟩ := hbound n
    have h0 : 0 < Q n := lt_of_lt_of_le (by positivity) h1
    have h3 := Real.log_le_log (by positivity) h1
    have h4 := Real.log_le_log h0 h2
    rw [Real.log_mul (by positivity) ha.ne'] at h3 h4
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log (u / 2))], by linarith [abs_nonneg (Real.log (u / 2))]⟩
  refine hlim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((|Real.log (u / 2)| + Real.log 2) / Real.log 2)))
  rw [Real.dist_eq, Real.logb, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hlog2, Nat.abs_cast]
  gcongr
  exact hlogs n

/-- **Lemma 3.6** (`lem:lowratio`). -/
theorem normalizer_lower_ratio (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s u : ℝ≥0),
      c * (2 : ℝ) ^ (-(chi K ξ + δ) * u) * S.a ξ s ≤ S.a ξ (s + u)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      Tendsto (fun t : ℝ => Real.logb 2 (S.a ξ t.toNNReal) / t) atTop (𝓝 (-chi K ξ))) ∧
    ∀ U : ℝ≥0, ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s u : ℝ≥0), u ≤ U →
      C⁻¹ ≤ S.a ξ (s + u) / S.a ξ s ∧ S.a ξ (s + u) / S.a ξ s ≤ C := by
  have h2 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  refine ⟨fun δ hδ => ?_, fun {Ω} _ {P} S => ?_, fun U => ?_⟩
  · -- (a)
    obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
    have hb : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (-(chi K ξ + δ / 2) * m) ≤ S₀.a ξ m := by
      filter_upwards [(tendsto_log_a_nat hd K hξ S₀).eventually_const_lt (show -(chi K ξ + δ / 2) < -chi K ξ by linarith), eventually_gt_atTop 0]
        with m hm hm0
      have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
      rw [lt_div_iff₀ hm0'] at hm
      exact ((Real.lt_logb_iff_rpow_lt one_lt_two (S₀.a_pos hξ m)).1 hm).le
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hb.and (lower_claim hd K hξ (half_pos hδ)))
    obtain ⟨c₁, hc₁, hconst⟩ := ratio_lower_const hd K hξ M
    set X : ℝ := chi K ξ + δ with hX
    refine ⟨min (c₁ * (2 : ℝ) ^ (-(|X| * M))) ((2 : ℝ) ^ (-(ξ ^ 2 * 1 / 2)) * (2 : ℝ) ^ (-|X|)),
      lt_min (mul_pos hc₁ (h2 _)) (mul_pos (h2 _) (h2 _)), fun {Ω} _ {P} S s u => ?_⟩
    have has := S.a_pos hξ s
    rcases le_or_gt u (M : ℝ≥0) with huM | huM
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ has.le) (hconst S s u huM)
      have huM' : (u : ℝ) ≤ M := by exact_mod_cast huM
      calc _ ≤ c₁ * (2 : ℝ) ^ (-(|X| * M)) * (2 : ℝ) ^ (-X * u) := mul_le_mul_of_nonneg_right (min_le_left _ _) (h2 _).le
        _ = c₁ * (2 : ℝ) ^ (-(|X| * M) + -X * u) := by rw [mul_assoc, ← Real.rpow_add two_pos]
        _ ≤ c₁ * 1 := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_) hc₁.le
          have h3 : -X * u ≤ |X| * u := mul_le_mul_of_nonneg_right (neg_le_abs X) u.coe_nonneg
          have h4 := mul_le_mul_of_nonneg_left huM' (abs_nonneg X)
          linarith
        _ = c₁ := mul_one _
    · set m : ℕ := ⌈u⌉₊ with hm
      have hum : u ≤ m := Nat.le_ceil u
      have hum' : (u : ℝ) ≤ m := by exact_mod_cast hum
      have hmu : (m : ℝ) < u + 1 := by exact_mod_cast Nat.ceil_lt_add_one (zero_le (a := u))
      obtain ⟨h3, h4⟩ := hM m (by exact_mod_cast (huM.trans_le hum).le)
      have h5 := h4 S s
      rw [S.a_eq S₀ ξ m] at h5
      have h6 : (2 : ℝ) ^ (-X * m) * S.a ξ s ≤ S.a ξ (s + m) := by
        refine le_trans ?_ h5
        calc (2 : ℝ) ^ (-X * m) * S.a ξ s = (2 : ℝ) ^ (-(δ / 2) * m) * S.a ξ s * (2 : ℝ) ^ (-(chi K ξ + δ / 2) * m) := by
              rw [show -X * m = -(δ / 2) * m + -(chi K ξ + δ / 2) * m by rw [hX]; ring, Real.rpow_add two_pos]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_pos (h2 _) has).le
      have h7 := ratio_upper_const hd hξ S (s + u) (m - u) 1 (by rw [NNReal.coe_sub hum, NNReal.coe_natCast]; linarith)
      rw [add_assoc, add_tsub_cancel_of_le hum] at h7
      have h8 : (2 : ℝ) ^ (-|X|) * (2 : ℝ) ^ (-X * u) ≤ (2 : ℝ) ^ (-X * m) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h9 : X * (m - u) ≤ |X| * 1 := (mul_le_mul_of_nonneg_right (le_abs_self X) (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg X))
        linarith
      calc _ ≤ (2 : ℝ) ^ (-(ξ ^ 2 * 1 / 2)) * (2 : ℝ) ^ (-|X|) * (2 : ℝ) ^ (-X * u) * S.a ξ s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (h2 _).le) has.le
        _ = (2 : ℝ) ^ (-(ξ ^ 2 * 1 / 2)) * ((2 : ℝ) ^ (-|X|) * (2 : ℝ) ^ (-X * u) * S.a ξ s) := by ring
        _ ≤ (2 : ℝ) ^ (-(ξ ^ 2 * 1 / 2)) * ((2 : ℝ) ^ (ξ ^ 2 * 1 / 2) * S.a ξ (s + u)) :=
            mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right h8 has.le).trans h6).trans h7) (h2 _).le
        _ = S.a ξ (s + u) := by rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  · -- (b)
    obtain ⟨c, hc, hconst⟩ := ratio_lower_const hd K hξ 1
    have h3 : Tendsto (fun t : ℝ => Real.logb 2 (S.a ξ (⌊t⌋₊ : ℕ)) / (⌊t⌋₊ : ℕ) * ((⌊t⌋₊ : ℕ) / t)) atTop (𝓝 (-chi K ξ * 1)) :=
      ((tendsto_log_a_nat hd K hξ S).comp tendsto_nat_floor_atTop).mul tendsto_nat_floor_div_atTop
    rw [mul_one] at h3
    refine h3.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => (|Real.logb 2 c| + ξ ^ 2 * 1 / 2) / t) atTop (𝓝 0)))
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    set n : ℕ := ⌊t⌋₊ with hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.2 ht).ne'
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht0.le
    have hnt' : t < n + 1 := Nat.lt_floor_add_one t
    have hle : (n : ℝ≥0) ≤ t.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0.le]; exact_mod_cast hnt
    have hv : ((t.toNNReal - n : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_sub hle, Real.coe_toNNReal _ ht0.le, NNReal.coe_natCast]
      linarith
    have ha := S.a_pos hξ n
    have h4 := hconst S n (t.toNNReal - n) (by exact_mod_cast hv)
    have h5 := ratio_upper_const hd hξ S n (t.toNNReal - n) 1 hv
    rw [add_tsub_cancel_of_le hle] at h4 h5
    have hat := S.a_pos hξ t.toNNReal
    have h6 := Real.logb_le_logb_of_le one_lt_two (mul_pos hc ha) h4
    have h7 := Real.logb_le_logb_of_le one_lt_two hat h5
    rw [Real.logb_mul hc.ne' ha.ne'] at h6
    rw [Real.logb_mul (h2 _).ne' ha.ne', Real.logb_rpow two_pos (by norm_num)] at h7
    rw [Real.dist_eq, div_mul_div_cancel₀ hn0, ← sub_div, abs_div, abs_of_pos ht0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) ht0.le
    · linarith [abs_nonneg (Real.logb 2 c)]
    · linarith [neg_abs_le (Real.logb 2 c), show 0 ≤ ξ ^ 2 * 1 / 2 by positivity]
  · -- (c)
    obtain ⟨c, hc, hconst⟩ := ratio_lower_const hd K hξ U
    refine ⟨max c⁻¹ ((2 : ℝ) ^ (ξ ^ 2 * U / 2)), lt_max_of_lt_left (inv_pos.2 hc), fun {Ω} _ {P} S s u hu => ?_⟩
    have ha := S.a_pos hξ s
    rw [le_div_iff₀ ha, div_le_iff₀ ha]
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ ha.le) (hconst S s u hu)
      exact inv_le_of_inv_le₀ hc (le_max_left _ _)
    · exact (ratio_upper_const hd hξ S s u U (by exact_mod_cast hu)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)

end NonposCharge.Proofs
