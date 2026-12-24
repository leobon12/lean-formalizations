import ThickPoints.NcOsc

/-!
# Step F8, part 3: Lemma 2.1 (i), and the statement `StF8`

* `pair_tail`: the difference of `H_k` at two points at distance `≤ (d+1)(N^κ+2) 2^{-k}` is `O(√(N log(N+2)))` outside probability `2 e^{-DN}`;
* `diff_bound`: Lemma 2.1 (i);
* `F8_of`: `StF1 → StF7 → StF8`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal NNReal

namespace ThickPoints.Nc
open RT1

variable {d : ℕ}

theorem one_le_log {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Real.log (N + 2) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem sqrt_le_errE {N : ℕ} (hN : 1 ≤ N) : √(N : ℝ) ≤ errE N :=
  Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg N) (one_le_log hN))

/-- The logarithm in (2.2) at distance `≤ (d+1)(N^κ+2) 2^{-k}`. -/
theorem log_bound (d κ N : ℕ) (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (d + 1) * ((N : ℝ) ^ κ + 2)) :
    1 + max 0 (Real.log r) ≤ (Real.log (d + 1) + κ + 2) * Real.log (N + 2) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl := one_le_log hN
  have hd : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have h0 : Real.log (d + 1) ≤ Real.log (d + 1) * Real.log (N + 2) := le_mul_of_one_le_right hd hl
  have hκ : (0 : ℝ) ≤ κ := κ.cast_nonneg
  rcases le_total (Real.log r) 0 with h | h
  · rw [max_eq_left h]; nlinarith [mul_nonneg hκ (zero_le_one.trans hl)]
  · rw [max_eq_right h]
    rcases hr0.eq_or_lt with h2 | h2
    · rw [← h2, Real.log_zero]; nlinarith [mul_nonneg hκ (zero_le_one.trans hl)]
    have h3 : (N : ℝ) ^ κ + 2 ≤ (N + 2) ^ (κ + 1) := by
      have e1 : (N : ℝ) ^ κ ≤ (N + 2) ^ κ := pow_le_pow_left₀ (by positivity) (by linarith) _
      have e2 : (1 : ℝ) ≤ (N + 2) ^ κ := one_le_pow₀ (by linarith)
      rw [pow_succ]; nlinarith
    have h4 : r ≤ (d + 1) * (N + 2) ^ (κ + 1) := hr.trans (by gcongr)
    have h5 := Real.log_le_log h2 h4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h5
    push_cast at h5
    nlinarith

/-- Lemma 2.1 (i) for two points. -/
theorem pair_tail (h7 : StF7) (K : Space d → ℝ) (hK : IsBandKernel K) (κ : ℕ) (D : ℝ) (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W → ∀ N : ℕ, 1 ≤ N →
      ∀ (k : ℕ) (H : Space d → Ω → ℝ), IsBand P W K 0 k H → ∀ x y : Space d, (∀ i, |x i - y i| ≤ ((N : ℝ) ^ κ + 2) * 2 ^ (-(k : ℝ))) →
        P {ω | C * errE N < |H x ω - H y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(D * N))) := by
  obtain ⟨ν, C7, -, -, hC7, h7, -⟩ := h7 K hK
  set V : ℝ := (C7 + 1) * (Real.log (d + 1) + κ + 2) with hV
  have hd : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have hV0 : 0 < V := by positivity
  refine ⟨√(2 * V * D), Real.sqrt_nonneg _, ?_⟩
  intro Ω _ P W hW N hN k H hH x y hxy
  have := hW.isProbabilityMeasure
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl := one_le_log hN
  have hb : (0 : ℝ) < 2 ^ (-(k : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have h2 : (2 : ℝ) ^ (k : ℝ) * ‖x - y‖ ≤ (d + 1) * ((N : ℝ) ^ κ + 2) := by
    have h3 : ‖x - y‖ ≤ (d + 1) * (((N : ℝ) ^ κ + 2) * 2 ^ (-(k : ℝ))) := norm_le_of_coord (by positivity) hxy
    calc (2 : ℝ) ^ (k : ℝ) * ‖x - y‖ ≤ 2 ^ (k : ℝ) * ((d + 1) * (((N : ℝ) ^ κ + 2) * 2 ^ (-(k : ℝ)))) := by gcongr
      _ = (d + 1) * ((N : ℝ) ^ κ + 2) * (2 ^ (k : ℝ) * 2 ^ (-(k : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add two_pos]; simp
  have h4 : ∫ ω, (H x ω - H y ω) ^ 2 ∂P ≤ V * Real.log (N + 2) := by
    refine ((h7 P W hW 0 k H (Nat.cast_nonneg k) hH).2 rfl x y).trans ?_
    have h5 := log_bound d κ N hN (by positivity) h2
    have h6 : 0 ≤ (Real.log (d + 1) + κ + 2) * Real.log (N + 2) := by positivity
    rw [hV]
    nlinarith [mul_le_mul_of_nonneg_left h5 hC7]
  refine (tail (X := fun ω => H x ω - H y ω) ((hH.isGaussianProcess hW).hasGaussianLaw_sub) (by
      have i1 := (hH.isGaussianProcess hW).hasGaussianLaw_eval x
      have i2 := (hH.isGaussianProcess hW).hasGaussianLaw_eval y
      rw [integral_sub i1.integrable i2.integrable, hH.integral_eq_zero hW, hH.integral_eq_zero hW, sub_zero])
    (by positivity) h4 (by unfold errE; positivity)).trans (le_of_eq ?_)
  unfold errE
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  congr 3
  field_simp

/-- Lemma 2.1 (i). -/
theorem diff_bound (h1 : StF1) (h7 : StF7) (K : Space d → ℝ) (hK : IsBandKernel K) (κ L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), Model K P W H → ∀ N : ℕ, 1 ≤ N →
      P {ω | ∃ k ≤ N, ∃ x ∈ cube ((N : ℝ) ^ κ), ∃ y ∈ cube ((N : ℝ) ^ κ), (∀ i, |x i - y i| ≤ (N : ℝ) ^ κ * (2 : ℝ)⁻¹ ^ k) ∧ C * errE N < |H k x ω - H k y ω|} ≤
        ENNReal.ofReal (3 * Real.exp (-(L * N))) := by
  classical
  obtain ⟨C, hC, h⟩ := osc h1 h7 K hK (κ + 1) (L + 1)
  set a : ℝ := d * (2 * ((κ + 1 : ℕ) : ℝ) + 2) with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨C', hC', h'⟩ := pair_tail h7 K hK κ (2 * a + (L + 1)) (by positivity)
  refine ⟨2 * C + C', by positivity, ?_⟩
  intro Ω _ P W H hM N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key : ∀ k ∈ Finset.range (N + 1), P {ω | ∃ x ∈ cube ((N : ℝ) ^ κ), ∃ y ∈ cube ((N : ℝ) ^ κ), (∀ i, |x i - y i| ≤ (N : ℝ) ^ κ * (2 : ℝ)⁻¹ ^ k) ∧
      (2 * C + C') * errE N < |H k x ω - H k y ω|} ≤ ENNReal.ofReal (3 * Real.exp (-((N : ℝ) + L * N))) := by
    intro k hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hr : (2 : ℝ) ^ (-(k : ℝ)) = 2⁻¹ ^ k := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
    obtain ⟨G, hG1, hG2, hG3⟩ := h P W hM.noise N hN 0 k (H k) (Nat.cast_nonneg k) (by push_cast; nlinarith [(κ.cast_nonneg : (0 : ℝ) ≤ κ)]) (hM.bands k)
    let S : Finset (Space d × Space d) := (G ×ˢ G).filter fun p => ∀ i, |p.1 i - p.2 i| ≤ ((N : ℝ) ^ κ + 2) * 2 ^ (-(k : ℝ))
    have hS : (S.card : ℝ) ≤ Real.exp (2 * a * N) := by
      have e1 : (S.card : ℝ) ≤ G.card * G.card := by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product G G)
      refine e1.trans ((mul_le_mul hG1 hG1 (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add, ha]; congr 1; ring
    have h3 := union_exp (P := P) S (fun p => {ω | C' * errE N < |H k p.1 ω - H k p.2 ω|}) (b := (N : ℝ) + L * N) zero_le_two hS (fun p hp => by
      refine (h' P W hM.noise N hN k (H k) (hM.bands k) p.1 p.2 (Finset.mem_filter.1 hp).2).trans (le_of_eq ?_)
      congr 3; ring)
    have h4 : ENNReal.ofReal (3 * Real.exp (-((N : ℝ) + L * N))) = ENNReal.ofReal (Real.exp (-(((L + 1 : ℕ) : ℝ) * N))) + ENNReal.ofReal (2 * Real.exp (-((N : ℝ) + L * N))) := by
      have e : -(((L + 1 : ℕ) : ℝ) * N) = -((N : ℝ) + L * N) := by push_cast; ring
      rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [h4]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hG3 h3))
    rintro ω ⟨x, hx, y, hy, hxy, hω⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_and, not_lt, exists_prop] at hn
    have hcube : ∀ x ∈ cube (d := d) ((N : ℝ) ^ κ), x ∈ cube (d := d) ((N : ℝ) ^ (κ + 1)) := fun x hx i => (hx i).trans (pow_le_pow_right₀ hN' (Nat.le_succ κ))
    obtain ⟨z, hz, hxz⟩ := hG2 x (hcube x hx)
    obtain ⟨w, hw, hyw⟩ := hG2 y (hcube y hy)
    have hzw : (z, w) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, hw⟩, fun i => by
      have e1 := abs_le.1 (hxz i)
      have e2 := abs_le.1 (hyw i)
      have e3 := abs_le.1 (hxy i)
      rw [← hr] at e3
      change |z i - w i| ≤ _
      rw [abs_le]; constructor <;> linarith⟩
    have e1 := hn.1 z hz x hxz
    have e2 := hn.1 w hw y hyw
    have e3 := hn.2 (z, w) hzw
    have e4 := mul_le_mul_of_nonneg_left (sqrt_le_errE hN) hC
    have e5 : |H k x ω - H k y ω| ≤ |H k x ω - H k z ω| + |H k z ω - H k w ω| + |H k y ω - H k w ω| := by
      rw [abs_sub_comm (H k y ω)]
      have := abs_add_three (H k x ω - H k z ω) (H k z ω - H k w ω) (H k w ω - H k y ω)
      simpa using this
    simp only at e3
    nlinarith
  have hcard : ((Finset.range (N + 1)).card : ℝ) ≤ Real.exp N := by
    rw [Finset.card_range]; push_cast; exact Real.add_one_le_exp _
  refine (measure_mono ?_).trans (union_exp (P := P) (Finset.range (N + 1)) _ (by norm_num : (0 : ℝ) ≤ 3) hcard key)
  rintro ω ⟨k, hk, hω⟩
  exact mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk)) hω

/-- **F8, Lemma 2.1 (i), (ii), (iii).** -/
theorem F8_of (h1 : StF1) (h7 : StF7) : StF8 := by
  intro d K hK κ L
  obtain ⟨C₁, hC₁, H₁⟩ := diff_bound h1 h7 K hK κ L
  obtain ⟨C₂, hC₂, H₂⟩ := sup_bound h1 h7 K hK κ L
  have hs : 0 ≤ √(2 * (L : ℝ)) := Real.sqrt_nonneg _
  refine ⟨C₁ + C₂ + √(2 * L) + 3, ?_⟩
  intro Ω _ P W H hM N hN
  have hE : 0 ≤ errE N := Real.sqrt_nonneg _
  refine ⟨?_, fun s t G _ hst ht hG => ?_, fun x k hk => ?_⟩
  · refine (measure_mono ?_).trans ((H₁ P W H hM N hN).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)))
    rintro ω ⟨k, hk, x, hx, y, hy, hxy, h⟩
    exact ⟨k, hk, x, hx, y, hy, hxy, lt_of_le_of_lt (by gcongr; linarith) h⟩
  · refine (measure_mono ?_).trans ((H₂ P W hM.noise N hN s t G hst ht hG).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)))
    rintro ω ⟨x, hx, h⟩
    exact ⟨x, hx, lt_of_le_of_lt (by gcongr; linarith) h⟩
  · refine (measure_mono ?_).trans ((point_bound K hK L P W hM.noise N hN k hk (H k) (hM.bands k) x).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)))
    intro ω h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hE) (mem_ofPred_eq ▸ h)

end ThickPoints.Nc
