import NonposCharge.Proofs.S05MtaTS
import PositiveQMetric.Prelim.E21PolynomialOscillation
import HigherDimLQGMetric.DGZ.FieldTails

/-!
# Lemma 5.5 (`lem:Mtail`): the tail of the events `𝓞_k`

The polynomial oscillation of `H_k`, and the Gaussian tail of `sup |H_{k,t}|` on cubes of side `2^{1-k}` for `t - k < 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S05Mta

variable {d : ℕ}

theorem poly_bound (P₀ : Polynomial ℝ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ x : ℝ, 0 ≤ x → P₀.eval x ≤ b * (1 + x) ^ P₀.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P₀.natDegree + 1), |P₀.coeff i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : x ^ i ≤ (1 + x) ^ P₀.natDegree :=
    (pow_le_pow_left₀ hx (by linarith) i).trans (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  exact mul_le_mul (le_abs_self _) h1 (by positivity) (abs_nonneg _)

variable [NeZero d]

/-- The first condition in `𝓞_k`. -/
theorem osc_tail (K : NoiseKernel d) {δ : ℝ} (hδ : 0 < δ) (G : Geometry d) (P₀ : Polynomial ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
      P {ω | ¬ ∀ x ∈ G.domPlus, ∀ y ∈ G.domPlus, (∀ i, |x i - y i| ≤ 16 * P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) → |S.H 0 k x ω - S.H 0 k y ω| ≤ δ * k} ≤
        ENNReal.ofReal (C * tl c k) := by
  obtain ⟨N, hN⟩ := exists_geo_bound G
  obtain ⟨b, hb, hP⟩ := poly_bound P₀
  obtain ⟨C, c, hC, hc, h⟩ := sharp_field_polynomial_oscillation_tail K.2 (by positivity : 0 ≤ 16 * b) (Nat.cast_nonneg N) (Nat.cast_nonneg P₀.natDegree) hδ (0 : Space d)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨c, _, hc, add_pos hC (Real.exp_pos (c * (2 * (k₀ : ℝ) ^ 2))), fun {Ω _ P} S k => ?_⟩
  have := S.isProbabilityMeasure
  refine patch hc hC k₀ k prob_le_one fun hk => ?_
  have hb' := S.band_le (s := 0) (t := k) k.cast_nonneg
  rw [neg_zero, Real.rpow_zero] at hb'
  refine (measure_mono ?_).trans (hk₀ k hk S.whiteNoise hb')
  intro ω hω
  rw [mem_ofPred_eq] at hω
  push Not at hω
  obtain ⟨x, hx, y, hy, hxy, hlt⟩ := hω
  have hs := scale_pos (-(k : ℝ))
  have hρ : 16 * P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) ≤ 16 * b * ((1 + (k : ℝ)) ^ (P₀.natDegree : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) := by
    rw [Real.rpow_natCast, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    linarith [hP k k.cast_nonneg]
  refine ⟨x, fun i => ?_, x, fun i => ?_, y, fun i => ?_, hlt⟩
  · rw [PiLp.zero_apply, sub_zero]; exact hN x hx i
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm]; exact (hxy i).trans hρ

omit [NeZero d] in
/-- Every point of `Ω⁺` is near a point of `2^{-k}ℤ^d` in the box. -/
theorem exists_near_latPt {G : Geometry d} {N : ℕ} (hN : ∀ x ∈ G.domPlus, ∀ i, |x i| ≤ N) (k : ℕ) {x : Space d} (hx : x ∈ G.domPlus) :
    ∃ n ∈ bigBox d N k, x ∈ cbox (latPt ((2 : ℝ) ^ (-(k : ℝ))) n) (1 * (2 : ℝ) ^ (-(k : ℝ))) := by
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hs := scale_pos (-(k : ℝ))
  have h1 : ∀ i, |x i * 2 ^ k - (round (x i * 2 ^ k) : ℤ)| ≤ 1 / 2 := fun i => abs_sub_round _
  refine ⟨fun i => round (x i * 2 ^ k), mem_bigBox fun i => ?_, fun i => ?_⟩
  · have h2 := abs_le.1 (h1 i)
    have h3 : |x i * 2 ^ k| ≤ N * 2 ^ k := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      exact mul_le_mul_of_nonneg_right (hN x hx i) (by positivity)
    have h4 := abs_le.1 h3
    rw [abs_le]
    constructor <;> nlinarith [h2.1, h2.2, h4.1, h4.2]
  · have e : x i - latPt ((2 : ℝ) ^ (-(k : ℝ))) (fun i => round (x i * 2 ^ k)) i = (2 : ℝ) ^ (-(k : ℝ)) * (x i * 2 ^ k - (round (x i * 2 ^ k) : ℤ)) := by
      rw [HigherDimLFPP.DGZ.latPt_apply, mul_sub]
      congr 1
      calc x i = x i * ((2 : ℝ) ^ (-(k : ℝ)) * 2 ^ k) := by rw [two_rpow_neg_mul, mul_one]
        _ = _ := by ring
    rw [e, abs_mul, abs_of_pos hs]
    nlinarith [h1 i]

/-- The second condition in `𝓞_k`: `sup |H_{k,t}|` for `t < k + 1`. -/
theorem band_tail (K : NoiseKernel d) {δ : ℝ} (hδ : 0 < δ) (G : Geometry d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (k : ℕ), (k : ℝ) ≤ t → (t : ℝ) ≤ k + 1 →
      P {ω | ¬ ∀ x ∈ G.domPlus, |S.H k t x ω| ≤ δ * k} ≤ ENNReal.ofReal (C * tl c k) := by
  obtain ⟨N, hN⟩ := exists_geo_bound G
  obtain ⟨C₁, hC₁, h⟩ := exists_sup_cbox_gaussian_tail (d := d) K.2 (zero_le_one (α := ℝ))
  set T : ℝ := Real.sqrt (2 * d) + 2 * C₁ with hT
  have hT0 : 0 ≤ T := by positivity
  set c := δ ^ 2 / 8 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨C', hC', habs⟩ := absorb (half_pos hc0) (C := 2 * (2 * N + 5) ^ d) (q := d * Real.log 2) (by positivity)
    (mul_nonneg d.cast_nonneg (Real.log_nonneg one_le_two))
  set k₀ : ℕ := ⌈2 * T / δ⌉₊ + 1 with hk₀
  refine ⟨c / 2 / 2, _, by positivity, add_pos hC' (Real.exp_pos (c / 2 / 2 * (2 * (k₀ : ℝ) ^ 2))), fun {Ω _ P} S t k hkt htk => ?_⟩
  have := S.isProbabilityMeasure
  refine patch (by positivity) hC' k₀ k prob_le_one fun hk => ?_
  have hk1 : 2 * T / δ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hk)
  have hk2 : T ≤ δ * k / 2 := by rw [div_le_iff₀ hδ] at hk1; linarith
  have hlog : Real.log ((2 : ℝ) ^ (-(k : ℝ)) / (2 : ℝ) ^ (-(t : ℝ))) = (t - k) * Real.log 2 := by
    rw [← Real.rpow_sub two_pos, Real.log_rpow two_pos]; ring
  have hl := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  rcases hkt.eq_or_lt with heq | hlt
  · have hempty : {ω | ¬ ∀ x ∈ G.domPlus, |S.H k t x ω| ≤ δ * k} = ∅ := eq_empty_of_forall_notMem fun ω hω => hω fun x _ => by
      rw [← heq, S.band_self, abs_zero]; positivity
    rw [hempty, measure_empty]
    exact zero_le
  set v := Real.log ((2 : ℝ) ^ (-(k : ℝ)) / (2 : ℝ) ^ (-(t : ℝ))) with hv
  have hv0 : 0 < v := by rw [hlog]; exact mul_pos (sub_pos.2 hlt) hl
  have hv1 : v ≤ 1 := by rw [hlog]; nlinarith
  have hu : 0 ≤ δ * k / 2 := by positivity
  have hsub : {ω | ¬ ∀ x ∈ G.domPlus, |S.H k t x ω| ≤ δ * k} ⊆ ⋃ n ∈ bigBox d N k,
      {ω | ∃ z ∈ cbox (latPt ((2 : ℝ) ^ (-(k : ℝ))) n) (1 * (2 : ℝ) ^ (-(k : ℝ))), √(2 * d) * v + C₁ * √v + C₁ + δ * k / 2 < |S.H k t z ω|} := fun ω hω => by
    rw [mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨x, hx, hlt⟩ := hω
    obtain ⟨n, hn, hxn⟩ := exists_near_latPt hN k hx
    refine mem_iUnion₂.2 ⟨n, hn, x, hxn, lt_of_le_of_lt ?_ hlt⟩
    have a1 : √(2 * d) * v ≤ √(2 * d) := mul_le_of_le_one_right (Real.sqrt_nonneg _) hv1
    have a2 : C₁ * √v ≤ C₁ := mul_le_of_le_one_right hC₁ (Real.sqrt_le_one.2 hv1)
    linarith
  have hexp : Real.exp (-(δ * k / 2) ^ 2 / (2 * v)) ≤ Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
    refine (Real.exp_le_exp.2 ?_).trans (sq_tail_le hc0 k)
    have a1 : (δ * k / 2) ^ 2 / 2 ≤ (δ * k / 2) ^ 2 / (2 * v) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc -(δ * k / 2) ^ 2 / (2 * v) = -((δ * k / 2) ^ 2 / (2 * v)) := by ring
      _ ≤ -((δ * k / 2) ^ 2 / 2) := neg_le_neg a1
      _ = _ := by rw [hc]; ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ =>
    h S.whiteNoise (scale_pos _) (scale_le hkt) (S.band_le hkt) _ hu).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (habs k))
  calc _ ≤ ((2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k)) * (2 * Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2))) :=
        mul_le_mul (card_bigBox d N k) (mul_le_mul_of_nonneg_left hexp zero_le_two) (by positivity) (by positivity)
    _ = _ := by ring

/-- **The tail of `𝓞_k`.** -/
theorem tail_O (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (G : Geometry d) (P₀ : Polynomial ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (C₀ : ℝ) (m₀ : ℕ) (B : ℝ≥0 → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (k : ℕ), (k : ℝ≥0) ≤ t →
      P {ω | ¬ S.eventO ξ ⟨G, C₀, P₀, m₀, B⟩ t k ω} ≤ ENNReal.ofReal (C * tl c k) := by
  have hδ : 0 < Real.log 2 / (200 * ξ) := div_pos (Real.log_pos one_lt_two) (by positivity)
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := osc_tail K hδ G P₀
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := band_tail K hδ G
  refine ⟨min c₁ c₂, C₁ + C₂, lt_min hc₁ hc₂, add_pos hC₁ hC₂, fun C₀ m₀ B {Ω _ P} S t k hkt => ?_⟩
  by_cases hk : k = ⌊t⌋₊
  · refine tl_add hC₁ hC₂ k ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _)) (h₁ S k) (h₂ S t k (by exact_mod_cast hkt) ?_)
    · rcases not_and_or.1 (show ¬ (_ ∧ _) from hω) with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => h fun _ => h'
    · rw [hk]; exact_mod_cast (Nat.lt_floor_add_one t).le
  · refine tl_add hC₁ hC₂ k (p₂ := 0) ?_ (h₁ S k) zero_le
    rw [add_zero]
    exact measure_mono fun ω hω h => hω ⟨h, fun h' => absurd h' hk⟩

end NonposCharge.Proofs.S05Mta
