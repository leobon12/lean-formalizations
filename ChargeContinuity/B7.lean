import ChargeContinuity.B7Prob
import ChargeContinuity.A4u
import ChargeContinuity.B1
import ChargeContinuity.B2

/-!
# The exponent (2.5) and discrete crossings (3.6)

`main : StB5 d K → StB6 d K → StB7 d K`; `StA4u`, `StB1`, `StB2` are imported. `main_of` has all four statements as hypotheses; its parts are `main_a`, `main_a'`, `main_b`, `main_c`.
`charge_lower`: `q(t) ≥ 1/t - √(2d)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B7

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem nonpos_of_mul_le {c a : ℝ} {k₀ : ℕ} (h : ∀ k : ℕ, k₀ ≤ k → c * k ≤ a) : c ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨n, hn⟩ := exists_nat_gt (a / c)
  have h1 := h (max k₀ n) (le_max_left _ _)
  rw [div_lt_iff₀ hc] at hn
  have h2 : (n : ℝ) ≤ (max k₀ n : ℕ) := by exact_mod_cast le_max_right _ _
  nlinarith

theorem nonneg_of_forall_eps {x M : ℝ} (hM : 0 ≤ M) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ x + ε * M) : 0 ≤ x := by
  by_contra hx
  rw [not_le] at hx
  have h0 : 0 < -x / (2 * (M + 1)) := by have : 0 < -x := by linarith
                                         positivity
  have h1 := h (min 1 (-x / (2 * (M + 1)))) (by positivity) (min_le_left _ _)
  have h2 : min 1 (-x / (2 * (M + 1))) * M ≤ -x / (2 * (M + 1)) * (M + 1) := mul_le_mul (min_le_right _ _) (by linarith) hM h0.le
  have h3 : -x / (2 * (M + 1)) * (M + 1) = -x / 2 := by field_simp
  linarith

/-- one half of (2.5) -/
theorem chi_sub_le (hA4u : StA4u d K) (hB2 : StB2 d K) (hB5 : StB5 d K) (hB6 : StB6 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    χ s - χ t ≤ √(2 * d) * |s - t| := by
  obtain ⟨p₀, R₀, hp₀, h⟩ := exits hA4u hB2 hd hD ht
  have hl := Real.log_pos one_lt_two
  suffices h0 : 0 ≤ (χ t - χ s + √(2 * d) * |s - t|) * Real.log 2 by linarith [nonneg_of_mul_nonneg_left h0 hl]
  refine nonneg_of_forall_eps (M := |s - t| * Real.log 2 + 2) (by positivity) fun ε hε hε1 => ?_
  obtain ⟨k₀, h⟩ := h ε hε hε1
  obtain ⟨m₀, hm⟩ := disc hA4u hB2 hB5 hB6 hd hD hs R₀ 1 (σ := 1 / 2) (by norm_num) hε (show 0 < p₀ / 4 by positivity)
  have key : ∀ k : ℕ, max k₀ m₀ ≤ k → -((χ t - χ s + √(2 * d) * |s - t|) * Real.log 2 + ε * (|s - t| * Real.log 2 + 2)) * k ≤ Real.log 2 := fun k hk => by
    obtain ⟨Ω, _, _, P, _, S, -⟩ := A2.exists_noise hd K
    obtain ⟨ω, hG, N, z, hz, hst, hfar, hsum, hH⟩ := h k ((le_max_left _ _).trans hk) S _ (hm S k ((le_max_right _ _).trans hk))
    have h1 := hG N z (fun i _ => hz i) hst hfar
    have h2 : ∑ i ∈ Finset.range N, uk S χ k s (z i) ω ≤ Real.exp ((χ t - χ s + (√(2 * d) + ε) * |s - t|) * (k * Real.log 2)) * (2 * Real.exp (ε * k)) := by
      refine (Finset.sum_le_sum fun i _ => uk_le_uk S χ k s t (z i) ω (hH i)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    have h3 := h1.trans h2
    have h4 : 2 * Real.exp (ε * k) = Real.exp (Real.log 2 + ε * k) := by rw [Real.exp_add, Real.exp_log two_pos]
    rw [h4, ← Real.exp_add, Real.exp_le_exp] at h3
    linarith
  linarith [nonpos_of_mul_le key]

/-- **`StB7`(a), (2.5)** -/
theorem main_a (hA4u : StA4u d K) (hB2 : StB2 d K) (hB5 : StB5 d K) (hB6 : StB6 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |χ t - χ s| ≤ √(2 * d) * |t - s| :=
  abs_le.2 ⟨by have := chi_sub_le hA4u hB2 hB5 hB6 hd hD hs ht; rw [abs_sub_comm] at this; linarith, chi_sub_le hA4u hB2 hB5 hB6 hd hD ht hs⟩

/-- **`StB7`(a), the lower bound of the charge** -/
theorem main_a' (hA4u : StA4u d K) (hB2 : StB2 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) :
    1 / t - √(2 * d) ≤ chg χ t := by
  obtain ⟨p₀, R₀, hp₀, h⟩ := exits hA4u hB2 hd hD ht
  have hl := Real.log_pos one_lt_two
  suffices h0 : 0 ≤ (χ t + t * √(2 * d) - 1) * Real.log 2 by
    have h1 := nonneg_of_mul_nonneg_left h0 hl
    rw [chg, le_div_iff₀ ht, sub_mul, one_div, inv_mul_cancel₀ ht.ne']
    linarith
  refine nonneg_of_forall_eps (M := t * Real.log 2 + 1) (by positivity) fun ε hε hε1 => ?_
  obtain ⟨k₀, h⟩ := h ε hε hε1
  have key : ∀ k : ℕ, k₀ ≤ k → -((χ t + t * √(2 * d) - 1) * Real.log 2 + ε * (t * Real.log 2 + 1)) * k ≤ Real.log 4 := fun k hk => by
    obtain ⟨Ω, _, _, P, _, S, -⟩ := A2.exists_noise hd K
    obtain ⟨ω, -, N, z, hz, hst, hfar, hsum, hH⟩ := h k hk S (fun _ => True) (by simp [Off])
    have h1 := hfar.trans (dist_le_steps hst)
    have h2 : (N : ℝ) * Real.exp (-((χ t + t * (√(2 * d) + ε)) * (k * Real.log 2))) ≤ 2 * Real.exp (ε * k) := by
      refine le_trans ?_ hsum
      have h3 := Finset.card_nsmul_le_sum (Finset.range N) (fun i => uk S χ k t (z i) ω) _ fun i _ => le_uk S χ k ht (z i) ω (hH i)
      rwa [Finset.card_range, nsmul_eq_mul] at h3
    have h4 : msh k = Real.exp (-(k * Real.log 2)) := by simpa using msh_rpow k 1
    have h5 : Real.exp (k * Real.log 2) ≤ 2 * N := by
      have h6 : Real.exp (k * Real.log 2) * msh k = 1 := by rw [h4, ← Real.exp_add]; simp
      have h7 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (k * Real.log 2)).le
      have h8 : Real.exp (k * Real.log 2) * (N * (1 * msh k)) = N * (Real.exp (k * Real.log 2) * msh k) := by ring
      rw [h8, h6] at h7
      linarith
    have h9 : Real.exp (k * Real.log 2) * Real.exp (-((χ t + t * (√(2 * d) + ε)) * (k * Real.log 2))) ≤ 4 * Real.exp (ε * k) := by
      refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
      linarith
    have h10 : 4 * Real.exp (ε * k) = Real.exp (Real.log 4 + ε * k) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h10, ← Real.exp_add, Real.exp_le_exp] at h9
    linarith
  linarith [nonpos_of_mul_le key]

/-- **`StB7`(b)** -/
theorem main_b (hA4u : StA4u d K) (hB2 : StB2 d K) (hB6 : StB6 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ β δ : ℝ, 0 < β ∧ β < √(2 * d) ∧ 0 < δ ∧ (∀ t ∈ Icc a b, δ ≤ chg χ t + β) ∧ ∀ t ∈ Icc a b, ∀ p₁ : ℝ, 0 < p₁ → Rq K χ D β p₁ t < ∞ := by
  have hb := ha.trans_le hab
  have hd0 : (0 : ℝ) < √(2 * d) := Real.sqrt_pos.2 (by have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
                                                       positivity)
  have h2b : 1 / b = 1 / (2 * b) + 1 / (2 * b) := by field_simp; norm_num
  have h2b' : 0 < 1 / (2 * b) := by positivity
  set β := max (√(2 * d) - 1 / (2 * b)) (√(2 * d) / 2)
  have hβ0 : 0 < β := lt_max_of_lt_right (by positivity)
  have hβ1 : β < √(2 * d) := max_lt (by linarith) (by linarith)
  have hq : ∀ t ∈ Icc a b, 1 / (2 * b) ≤ chg χ t + β := fun t ht => by
    have ht0 := ha.trans_le ht.1
    have h1 := main_a' hA4u hB2 hd hD ht0
    have h3 := one_div_le_one_div_of_le ht0 ht.2
    linarith [le_max_left (√(2 * d) - 1 / (2 * b)) (√(2 * d) / 2)]
  exact ⟨β, 1 / (2 * b), hβ0, hβ1, h2b', hq, fun t ht p₁ hp₁ => ((hB6 hd).2 χ D t hD (ha.trans_le ht.1)).2 β hβ0.le hβ1 (h2b'.trans_le (hq t ht)) p₁ hp₁⟩

/-- discrete crossings for finitely many parameters -/
theorem disc_finite (hA4u : StA4u d K) (hB2 : StB2 d K) (hB5 : StB5 d K) (hB6 : StB6 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D)
    (R₀ C₀ : ℝ) {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (F : Finset ℝ) : (∀ t ∈ F, 0 < t) → ∀ p' : ℝ, 0 < p' →
    ∃ m₀ : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), m₀ ≤ m → Off P p' fun ω => ∀ t ∈ F, Chn S χ R₀ C₀ σ ζ m t ω := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun _ p' _ => ⟨0, fun S m _ => by simp [Off]⟩
  | insert t F _ ih =>
    intro h p' hp'
    obtain ⟨m₁, h1⟩ := ih (fun s hs => h s (Finset.mem_insert_of_mem hs)) (p' / 2) (half_pos hp')
    obtain ⟨m₂, h2⟩ := disc hA4u hB2 hB5 hB6 hd hD (h t (Finset.mem_insert_self _ _)) R₀ C₀ hσ hζ (half_pos hp')
    refine ⟨max m₁ m₂, fun S m hm => ?_⟩
    refine (((h2 S m ((le_max_right _ _).trans hm)).and (h1 S m ((le_max_left _ _).trans hm)) (by positivity) (by positivity)).le (by linarith)).mono fun ω hω s hs => ?_
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hω.1
    · exact hω.2 s hs

/-- **`StB7`(c), (3.6)**, with the sum over `i < N` only -/
theorem main_c (hA4u : StA4u d K) (hB2 : StB2 d K) (hB5 : StB5 d K) (hB6 : StB6 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a)
    (R₀ C₀ : ℝ) {σ ζ p' : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (hp' : 0 < p') :
    ∃ m₀ : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), m₀ ≤ m → Off P p' fun ω => ∀ t ∈ Icc a b, Chn S χ R₀ C₀ σ ζ m t ω := by
  have hl := Real.log_pos one_lt_two
  set B : ℝ := √(2 * d) + 1
  have hB : 0 < B := by positivity
  set δ : ℝ := ζ / (4 * B * Real.log 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT, hTf, hcov⟩ := (isCompact_Icc (a := a) (b := b)).finite_cover_balls hδ
  obtain ⟨m₁, h1⟩ := disc_finite hA4u hB2 hB5 hB6 hd hD R₀ C₀ hσ (half_pos hζ) hTf.toFinset (fun t ht => ha.trans_le (hT (hTf.mem_toFinset.1 ht)).1) (p' / 2) (half_pos hp')
  obtain ⟨c, C, hc, hC, hsl⟩ := (nA2 K hd).2.2 (Metric.closedBall (0 : Space d) R₀) Metric.isBounded_closedBall 1 one_pos
  have e1 : ∀ᶠ k : ℕ in atTop, C * Real.exp (-(c * k)) ≤ p' / 2 := by
    have h1 : Tendsto (fun n : ℕ => C * Real.exp (-(c * n))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
    exact h1.eventually_le_const (by positivity)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 e1
  refine ⟨max m₁ m₂, fun {Ω _ P} S m hm => ?_⟩
  have h2 : Off P (p' / 2) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R₀, |S.H 0 m x ω| ≤ B * (m * Real.log 2) := by
    refine le_trans (measure_mono fun ω hω => ?_) ((hsl S m).trans (ENNReal.ofReal_le_ofReal (by rw [neg_mul]; exact hm₂ m ((le_max_right _ _).trans hm))))
    by_contra h7
    exact hω fun x hx => not_lt.1 fun h8 => h7 ⟨x, hx, h8⟩
  refine (((h1 S m ((le_max_left _ _).trans hm)).and h2 (by positivity) (by positivity)).le (by linarith)).mono fun ω hω t ht N z hz hs hfar => ?_
  obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hcov ht)
  rw [Metric.mem_ball, Real.dist_eq] at htt
  have ht0 := ha.trans_le ht.1
  have ht00 := ha.trans_le (hT ht₀).1
  have h3 := hω.1 t₀ (hTf.mem_toFinset.2 ht₀) N z hz hs hfar
  have h4 := main_a hA4u hB2 hB5 hB6 hd hD ht00 ht0
  have h5 : (χ t - χ t₀ + B * |t₀ - t|) * (m * Real.log 2) ≤ ζ / 2 * m := by
    have h6 : χ t - χ t₀ + B * |t₀ - t| ≤ 2 * B * δ := by
      rw [abs_sub_comm t₀ t]
      have h7 : √(2 * d) * |t - t₀| ≤ B * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h8 : B * |t - t₀| ≤ B * δ := mul_le_mul_of_nonneg_left htt.le hB.le
      linarith [le_abs_self (χ t - χ t₀)]
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
    simp only [δ]; field_simp; ring
  have h6 : ∑ i ∈ Finset.range N, uk S χ m t₀ (z i) ω ≤ Real.exp (ζ / 2 * m) * ∑ i ∈ Finset.range N, uk S χ m t (z i) ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => (uk_le_uk S χ m t₀ t (z i) ω (hω.2 _ ?_)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h5) (uk_pos S χ m t (z i) ω).le)
    rw [mem_closedBall_zero_iff]; exact hz i (Finset.mem_range.1 hi).le
  have h7 : Real.exp (-ζ * m) = Real.exp (-(ζ / 2 * m)) * Real.exp (-(ζ / 2) * m) := by rw [← Real.exp_add]; ring_nf
  have h8 : Real.exp (-(ζ / 2 * m)) * Real.exp (ζ / 2 * m) = 1 := by rw [← Real.exp_add]; simp
  rw [h7]
  refine (mul_le_mul_of_nonneg_left (h3.trans h6) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc, h8, one_mul]

/-- `StB7` from the statements of `StA4u`, `StB2`, `StB5`, `StB6` -/
theorem main_of (hA4u : StA4u d K) (hB2 : StB2 d K) (hB5 : StB5 d K) (hB6 : StB6 d K) : StB7 d K := fun hd _ _ hD =>
  ⟨fun _ _ hs ht => main_a hA4u hB2 hB5 hB6 hd hD hs ht, fun _ ht => main_a' hA4u hB2 hd hD ht, fun _ _ ha hab =>
    ⟨main_b hA4u hB2 hB6 hd hD ha hab, fun R₀ C₀ _ _ _ hσ hζ hp' => by
      obtain ⟨m₀, h⟩ := main_c hA4u hB2 hB5 hB6 hd hD ha R₀ C₀ hσ hζ hp'
      refine ⟨m₀, fun S m hm => (h S m hm).mono fun ω hω t ht N z hz hs hfar => (hω t ht N z hz hs hfar).trans ?_⟩
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (uk_pos S _ m t (z N) ω).le⟩⟩

/-- **`q(t) ≥ 1/t - √(2d)`** -/
theorem charge_lower (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) : 1 / t - √(2 * d) ≤ chg χ t :=
  main_a' (A4u.main K) (B2.main (B1.main K)) hd hD ht

/-- **`StB7`**, from the statements of `StB5`, `StB6` -/
theorem main (hB5 : StB5 d K) (hB6 : StB6 d K) : StB7 d K := main_of (A4u.main K) (B2.main (B1.main K)) hB5 hB6

end ChargeContinuity.B7
