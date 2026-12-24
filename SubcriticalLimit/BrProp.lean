import SubcriticalLimit.BrPoint
import SubcriticalLimit.BrSum

/-!
# Proposition 4.2 and Corollary 4.3 for an abstract family of Gaussian walks

`H k x ω` is the height at the point `x` and the integer time `k`, `V = q k - H k x ω` the deficit, `G n` the finite grid of level `n`,
`near n x` the grid point next to `x`. Of the family we use only: at every grid point `z ∈ G n` the path `k ↦ H k z` is a Gaussian walk, and
`G n` has at most `Cg exp (d n)` points, `d ≤ q² / 2`. The bounds (3.7) and (3.6) are hypotheses on `ω`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace SubcriticalLimit.Br

universe u

/-- (3.7) with the constant `a`, on the set `J`, for one field. -/
def LowerBound {E : Type*} (q a : ℝ) (J : Set E) (H : ℕ → E → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ x ∈ J, a * Real.log n ≤ q * n - H n x

/-- (3.6) at integer times, on the set `J`, for one field. -/
def OscBound {E : Type*} (q p : ℝ) (J : Set E) (near : ℕ → E → E) (H : ℕ → E → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ x ∈ J, ∀ k ≤ n, |H k x - H k (near n x)| ≤ (q * n - H n (near n x)) ^ p

/-- (3.7) follows from (2.5) on the grid and (3.6), for every smaller constant. -/
theorem LowerBound.of_grid {E : Type*} {q p a a₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (haa : a < a₀) {J : Set E}
    {near : ℕ → E → E} {G : ℕ → Set E} {H : ℕ → E → ℝ} (hnear : ∀ᶠ n in atTop, ∀ x ∈ J, near n x ∈ G n)
    (hG : ∀ᶠ n : ℕ in atTop, ∀ z ∈ G n, a₀ * Real.log n ≤ q * n - H n z) (hosc : OscBound q p J near H) : LowerBound q a J H := by
  filter_upwards [hnear, hG, hosc, eventually_lower hp0 hp1 ha haa] with n h1 h2 h3 h4 x hx
  refine h4 _ _ (h2 _ (h1 x hx)) ?_
  have := h3 x hx n le_rfl
  rw [abs_sub_comm] at this
  convert this using 2
  ring

/-- The union bound is summable. -/
theorem exists_summable_bound {c₁ : ℝ} (hc : 0 < c₁) (r : ℝ) :
    ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) * Real.exp (r * Real.log N - c₁ * Real.log N ^ 2) ≤ 2 * (1 / (N : ℝ) ^ 2) := by
  filter_upwards [eventually_le_log ((r + 3) / c₁), eventually_ge_atTop 1] with N hN hN1
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [div_le_iff₀ hc] at hN
  have h1 : Real.exp (r * Real.log N - c₁ * Real.log N ^ 2) ≤ Real.exp (-(3 * Real.log N)) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(3 * Real.log N)) = 1 / (N : ℝ) ^ 3 := by
    rw [Real.exp_neg, one_div]; congr 1
    rw [show (3 : ℝ) * Real.log N = (3 : ℕ) * Real.log N by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc ((N : ℝ) + 1) * Real.exp (r * Real.log N - c₁ * Real.log N ^ 2) ≤ (2 * N) * (1 / (N : ℝ) ^ 3) := by
        rw [← h2]; exact mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by positivity)
    _ = _ := by field_simp

/-- **The probabilistic core of Proposition 4.2**: almost surely, for all large `N`, no grid point of a level `n ∈ [N, 2 N]` is a witness. -/
theorem ae_no_witness {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Type*} {q d Cg a b : ℝ} (hq : 0 ≤ q)
    (hd : d ≤ q ^ 2 / 2) (ha : 0 < a) (hab : a < b) {H : ℕ → E → Ω → ℝ} {G : ℕ → Finset E} (hG : ∀ n, (#(G n) : ℝ) ≤ Cg * Real.exp (d * n))
    (hH : ∀ n, ∀ z ∈ G n, IsWalk μ fun k => H k z) :
    ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ∀ n ∈ Icc N (2 * N), ∀ z ∈ G n, ¬ Witness q a b (Real.log N ^ 4) N n fun k => H k z ω := by
  obtain ⟨c₁, C, hc, hC, hw⟩ := witness_le.{u} ha hab
  have hCg : 0 ≤ Cg := by have := (Nat.cast_nonneg _).trans (hG 0); simpa using this
  let bad : ℕ → Set Ω := fun N => ⋃ n ∈ Icc N (2 * N), ⋃ z ∈ G n, {ω | Witness q a b (Real.log N ^ 4) N n fun k => H k z ω}
  have hbad : ∀ N : ℕ, 2 ≤ N → μ (bad N) ≤
      ENNReal.ofReal (Cg * C * (((N : ℝ) + 1) * Real.exp ((q * b) * Real.log N - c₁ * Real.log N ^ 2))) := by
    intro N hN
    set l := Real.log N with hl
    have hl0 : l ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
    have hs : l ^ 4 / l ^ 2 = l ^ 2 := by field_simp
    calc μ (bad N) ≤ ∑ n ∈ Icc N (2 * N), ∑ z ∈ G n, μ {ω | Witness q a b (l ^ 4) N n fun k => H k z ω} :=
          (measure_biUnion_finset_le _ _).trans (sum_le_sum fun n _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ n ∈ Icc N (2 * N), ENNReal.ofReal (Cg * C * Real.exp ((q * b) * l - c₁ * l ^ 2)) := by
          refine sum_le_sum fun n hn => ?_
          refine (sum_le_sum fun z hz => hw hN (mem_Icc.1 hn).1 (hH n z hz) q (l ^ 4) hq).trans ?_
          rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hG n) (by positivity)).trans ?_)
          rw [← hl, hs]
          have h1 : Real.exp (d * n) * (Real.exp (-(c₁ * l ^ 2)) * Real.exp (-(q ^ 2 * n / 2) + q * (b * l))) ≤
              Real.exp ((q * b) * l - c₁ * l ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)
            linarith
          calc Cg * Real.exp (d * n) * (C * Real.exp (-(c₁ * l ^ 2)) * Real.exp (-(q ^ 2 * n / 2) + q * (b * l)))
              = Cg * C * (Real.exp (d * n) * (Real.exp (-(c₁ * l ^ 2)) * Real.exp (-(q ^ 2 * n / 2) + q * (b * l)))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.card_Icc]
          congr 1
          rw [show 2 * N + 1 - N = N + 1 by omega]
          push_cast
          ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((exists_summable_bound hc (q * b)).and (eventually_ge_atTop 2))
  have hsum : ∑' N, μ (if N₁ ≤ N then bad N else ∅) ≠ ∞ := by
    have hS : Summable fun N : ℕ => Cg * C * (2 * (1 / (N : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2).mul_left _
    refine ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun N => ?_)
    split_ifs with h
    · obtain ⟨h1, h2⟩ := hN₁ N h
      exact (hbad N h2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (by positivity)))
    · simp
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₁] with N h1 h2 n hn z hz hwit
  rw [ite_eq_left h2] at h1
  exact h1 (Set.mem_iUnion₂.2 ⟨n, hn, Set.mem_iUnion₂.2 ⟨z, hz, hwit⟩⟩)

section main

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Type*} {q d Cg p : ℝ}
  {H : ℕ → E → Ω → ℝ} {G : ℕ → Finset E} {J : Set E} {near : ℕ → E → E}

/-- **Proposition 4.2.** On one event of full probability: wherever the field satisfies (3.7) with some `a > 0` and (3.6),
for every `B` and every large `N` (dyadic or not), every point of `J` has at most `(log N) ^ 4` times in `[N, 2 N]` with deficit at most `B log N`. -/
theorem visits_polylog (hq : 0 ≤ q) (hd : d ≤ q ^ 2 / 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hG : ∀ n, (#(G n) : ℝ) ≤ Cg * Real.exp (d * n)) (hH : ∀ n, ∀ z ∈ G n, IsWalk μ fun k => H k z)
    (hnear : ∀ᶠ n in atTop, ∀ x ∈ J, near n x ∈ G n) :
    ∀ᵐ ω ∂μ, (∃ a, 0 < a ∧ LowerBound q a J fun k x => H k x ω) → OscBound q p J near (fun k x => H k x ω) →
      ∀ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x ∈ J, (#{k ∈ Icc N (2 * N) | q * k - H k x ω ≤ B * Real.log N} : ℝ) ≤ Real.log N ^ 4 := by
  have h1 : ∀ i j : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ∀ n ∈ Icc N (2 * N), ∀ z ∈ G n,
      ¬ Witness q (1 / ((i : ℝ) + 1) / 2) (((j : ℝ) + 1) + 1 / ((i : ℝ) + 1) / 2) (Real.log N ^ 4) N n fun k => H k z ω := fun i j =>
    ae_no_witness hq hd (by positivity) (by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]) hG hH
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)] with ω hω ⟨a, ha, hlow⟩ hosc B
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt ha
  obtain ⟨j, hj⟩ := exists_nat_ge B
  filter_upwards [hω i j, eventually_forall_ge_atTop.2 hlow, eventually_forall_ge_atTop.2 hosc, eventually_forall_ge_atTop.2 hnear,
    count_le_of_no_witness (q := q) hp0 hp1 (show 0 < 1 / ((i : ℝ) + 1) by positivity) (show 0 < (j : ℝ) + 1 by positivity)]
    with N hw hl ho hn hcount x hx
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  refine le_trans ?_ (hcount (fun k => H k x ω) (fun k hk => ?_) fun n hnI => ⟨fun k => H k (near n x) ω, ?_, ?_⟩)
  · refine Nat.cast_le.2 (card_le_card fun k hk => ?_)
    rw [mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans (mul_le_mul_of_nonneg_right (by linarith) hl0)⟩
  · exact (mul_le_mul_of_nonneg_right hi.le (Real.log_natCast_nonneg k)).trans (hl k (mem_Icc.1 hk).1 x hx)
  · exact ho n (mem_Icc.1 hnI).1 x hx
  · exact hw n hnI _ (hn n (mem_Icc.1 hnI).1 x hx)

/-- **Corollary 4.3**, with the constant of (3.7) as it is: on one event of full probability, for all `η, θ, a` with `0 < θ < η a`. -/
theorem tail_sum_uniform (hq : 0 ≤ q) (hd : d ≤ q ^ 2 / 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hG : ∀ n, (#(G n) : ℝ) ≤ Cg * Real.exp (d * n)) (hH : ∀ n, ∀ z ∈ G n, IsWalk μ fun k => H k z)
    (hnear : ∀ᶠ n in atTop, ∀ x ∈ J, near n x ∈ G n) :
    ∀ᵐ ω ∂μ, OscBound q p J near (fun k x => H k x ω) → ∀ a η θ : ℝ, LowerBound q a J (fun k x => H k x ω) → 0 < η → 0 < θ → θ < η * a →
      ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ J,
        Summable (fun n : ℕ => Real.exp (-(η * (q * (m + n : ℕ) - H (m + n) x ω)))) ∧
        ∑' n : ℕ, Real.exp (-(η * (q * (m + n : ℕ) - H (m + n) x ω))) ≤ C * (m : ℝ) ^ (-θ) := by
  filter_upwards [visits_polylog hq hd hp0 hp1 hG hH hnear] with ω hω hosc a η θ hlow hη hθ hθa
  have ha : 0 < a := by by_contra h; nlinarith
  have hB : 1 + θ < η * ((2 + θ) / η) := by rw [mul_div_cancel₀ _ hη.ne']; linarith
  obtain ⟨M₁, h1⟩ := eventually_atTop.1 hlow
  obtain ⟨M₂, h2⟩ := eventually_atTop.1 (hω ⟨a, ha, hlow⟩ hosc ((2 + θ) / η))
  obtain ⟨C, m₀, hC, h⟩ := tail_sum_le hη hθ hθa hB (max M₁ M₂)
  refine ⟨C, m₀, hC, fun m hm x hx => ?_⟩
  refine h (fun k => q * k - H k x ω) (fun k hk => h1 k ((le_max_left _ _).trans hk) x hx) (fun j hj => ?_) m hm
  have := h2 (2 ^ j) ((le_max_right _ _).trans hj) x hx
  push_cast at this
  exact this

/-- **Corollary 4.3** as in the paper: if (3.7) holds for every `a < a₀` (in the paper `a₀ = 1 / (2 q)`), then for all `η > 0` and `0 < θ < η a₀`. -/
theorem tail_sum_uniform' (hq : 0 ≤ q) (hd : d ≤ q ^ 2 / 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hG : ∀ n, (#(G n) : ℝ) ≤ Cg * Real.exp (d * n)) (hH : ∀ n, ∀ z ∈ G n, IsWalk μ fun k => H k z)
    (hnear : ∀ᶠ n in atTop, ∀ x ∈ J, near n x ∈ G n) (a₀ : ℝ) :
    ∀ᵐ ω ∂μ, OscBound q p J near (fun k x => H k x ω) → (∀ a, 0 < a → a < a₀ → LowerBound q a J fun k x => H k x ω) →
      ∀ η θ : ℝ, 0 < η → 0 < θ → θ < η * a₀ →
      ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ J,
        Summable (fun n : ℕ => Real.exp (-(η * (q * (m + n : ℕ) - H (m + n) x ω)))) ∧
        ∑' n : ℕ, Real.exp (-(η * (q * (m + n : ℕ) - H (m + n) x ω))) ≤ C * (m : ℝ) ^ (-θ) := by
  filter_upwards [tail_sum_uniform hq hd hp0 hp1 hG hH hnear] with ω hω hosc hlow η θ hη hθ hθa
  obtain ⟨a, h1, h2⟩ := exists_between ((div_lt_iff₀' hη).2 hθa)
  exact hω hosc a η θ (hlow a ((div_pos hθ hη).trans h1) h2) hη hθ ((div_lt_iff₀' hη).1 h1)

end main

end SubcriticalLimit.Br
