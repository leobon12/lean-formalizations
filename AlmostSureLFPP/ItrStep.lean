import Mathlib

/-!
# J5, part 1: the contraction map, its iterates, and the choice of the constants

One contraction step (step J4) replaces the comparison factor `c` by
`step e ζ lam c K = (1 + e) * max ((1 - lam) * c + lam * (1 + ζ) * K) ((1 + ζ) * K)`.
`exists_constants` chooses `e, ζ, v, N` after `lam, C₀, u`: with `k = (1 + v)⁻¹`, `N` steps with
ratios `≤ k` end below a number `< 1`, and `N` steps with ratios `≤ 1 + v` end below `1 + u`.
-/

set_option autoImplicit false

namespace AlmostSureLFPP.Itr

/-- The factor after one contraction step (`f(c,K)` of the paper, (3.5)). -/
noncomputable def step (e ζ lam c K : ℝ) : ℝ :=
  (1 + e) * max ((1 - lam) * c + lam * (1 + ζ) * K) ((1 + ζ) * K)

/-- `n` steps with the same ratio bound `K`, started at `C₀`. -/
noncomputable def itr (e ζ lam K C₀ : ℝ) : ℕ → ℝ
  | 0 => C₀
  | n + 1 => step e ζ lam (itr e ζ lam K C₀ n) K

@[simp] theorem itr_zero (e ζ lam K C₀ : ℝ) : itr e ζ lam K C₀ 0 = C₀ := rfl

@[simp] theorem itr_succ (e ζ lam K C₀ : ℝ) (n : ℕ) :
    itr e ζ lam K C₀ (n + 1) = step e ζ lam (itr e ζ lam K C₀ n) K := rfl

/-- The step is monotone in all of `e, ζ, c, K`. -/
theorem step_mono {e e' ζ ζ' lam c c' K K' : ℝ} (he : 0 ≤ e) (hee : e ≤ e') (hζ : 0 ≤ ζ)
    (hζζ : ζ ≤ ζ') (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hK : 0 ≤ K) (hcc : c ≤ c') (hKK : K ≤ K') :
    step e ζ lam c K ≤ step e' ζ' lam c' K' := by
  have hb : (1 + ζ) * K ≤ (1 + ζ') * K' :=
    mul_le_mul (by linarith) hKK hK (by linarith)
  have hb0 : 0 ≤ (1 + ζ) * K := mul_nonneg (by linarith) hK
  have hl : (1 - lam) * c + lam * (1 + ζ) * K ≤ (1 - lam) * c' + lam * (1 + ζ') * K' := by
    have h2 := mul_le_mul_of_nonneg_left hcc (by linarith : 0 ≤ 1 - lam)
    have h3 := mul_le_mul_of_nonneg_left hb h0
    linarith [mul_assoc lam (1 + ζ) K, mul_assoc lam (1 + ζ') K']
  unfold step
  exact mul_le_mul (by linarith) (max_le_max hl hb) (le_max_of_le_right hb0) (by linarith)

theorem step_nonneg {e ζ lam c K : ℝ} (he : 0 ≤ e) (hζ : 0 ≤ ζ) (hK : 0 ≤ K) :
    0 ≤ step e ζ lam c K :=
  mul_nonneg (by linarith) (le_max_of_le_right (mul_nonneg (by linarith) hK))

theorem itr_nonneg {e ζ lam K C₀ : ℝ} (he : 0 ≤ e) (hζ : 0 ≤ ζ) (hK : 0 ≤ K) (hC : 0 ≤ C₀) :
    ∀ n, 0 ≤ itr e ζ lam K C₀ n
  | 0 => hC
  | _ + 1 => step_nonneg he hζ hK

/-- If `H * Kbar` is not increased by the step, then a sequence made by `n` steps with ratios
`≤ Kbar` is `≤ H * Kbar + ((1 + e) * (1 - lam)) ^ n * C₀`. -/
theorem recursion_bound {e ζ lam H Kbar C₀ : ℝ} (he : 0 ≤ e) (hζ : 0 ≤ ζ) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hKbar : 0 ≤ Kbar) (hC : 0 ≤ C₀)
    (hH1 : (1 + e) * (1 + ζ) ≤ H) (hH2 : (1 + e) * ((1 - lam) * H + lam * (1 + ζ)) ≤ H)
    {N : ℕ} {c K : ℕ → ℝ} (hc : c 0 ≤ C₀) (hK0 : ∀ i < N, 0 ≤ K i) (hK : ∀ i < N, K i ≤ Kbar)
    (hs : ∀ i < N, c (i + 1) ≤ step e ζ lam (c i) (K i)) :
    ∀ n ≤ N, c n ≤ H * Kbar + ((1 + e) * (1 - lam)) ^ n * C₀ := by
  have ha : 0 ≤ (1 + e) * (1 - lam) := mul_nonneg (by linarith) (by linarith)
  have hH : 0 ≤ H := le_trans (by positivity) hH1
  intro n
  induction n with
  | zero => intro _; have := mul_nonneg hH hKbar; simp only [pow_zero, one_mul]; linarith
  | succ n ih =>
      intro hn
      have hx : 0 ≤ ((1 + e) * (1 - lam)) ^ n * C₀ := mul_nonneg (pow_nonneg ha n) hC
      have hax := mul_nonneg ha hx
      refine (hs n hn).trans ((step_mono he le_rfl hζ le_rfl h0 h1 (hK0 n hn)
        (ih (by omega)) (hK n hn)).trans ?_)
      have h2 := mul_le_mul_of_nonneg_right hH1 hKbar
      have h3 := mul_le_mul_of_nonneg_right hH2 hKbar
      unfold step
      rw [mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1 + e), pow_succ]
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith

/-- **The constants.** Given `0 < lam ≤ 1`, a starting factor `C₀` and `u > 0`, there are
`e, ζ, v > 0`, a number `cm < 1` and a number of steps `N ≥ 1`, such that every sequence of
factors made by `N` steps with errors `e' ≤ e`, `ζ' ≤ ζ` ends
* `≤ cm < 1` if all ratios are `≤ (1 + v)⁻¹`,
* `< 1 + u` if all ratios are `≤ 1 + v`. -/
theorem exists_constants {lam C₀ u : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hC : 0 ≤ C₀)
    (hu : 0 < u) :
    ∃ (e ζ v cm : ℝ) (N : ℕ), 0 < e ∧ 0 < ζ ∧ 0 < v ∧ v ≤ 1 ∧ v ≤ u ∧ 0 < cm ∧ cm < 1 ∧ 1 ≤ N ∧
      ∀ e' ζ' : ℝ, 0 ≤ e' → e' ≤ e → 0 ≤ ζ' → ζ' ≤ ζ → ∀ c K : ℕ → ℝ, c 0 ≤ C₀ →
        (∀ i < N, 0 ≤ K i) → (∀ i < N, c (i + 1) ≤ step e' ζ' lam (c i) (K i)) →
        ((∀ i < N, K i ≤ (1 + v)⁻¹) → c N ≤ cm) ∧ ((∀ i < N, K i ≤ 1 + v) → c N < 1 + u) := by
  obtain ⟨v, hv, hv1, hvu⟩ : ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v ≤ u / 4 :=
    ⟨min 1 (u / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hlv : 0 < lam * v := mul_pos h0 hv
  have hlv1 : lam * v ≤ 1 := by nlinarith
  have hlvv : lam * v ≤ v := by nlinarith
  have ha0 : 0 ≤ (1 + lam * v / 10) * (1 - lam) := mul_nonneg (by linarith) (by linarith)
  have ha1 : (1 + lam * v / 10) * (1 - lam) < 1 := by nlinarith
  have hH1 : (1 + lam * v / 10) * (1 + v / 10) ≤ 1 + v / 2 := by nlinarith
  have hH2 : (1 + lam * v / 10) * ((1 - lam) * (1 + v / 2) + lam * (1 + v / 10)) ≤ 1 + v / 2 := by
    have : (1 - lam) * (1 + v / 2) + lam * (1 + v / 10) = 1 + v / 2 - 2 / 5 * (lam * v) := by ring
    rw [this]
    nlinarith [mul_pos hlv hlv, mul_le_mul_of_nonneg_left hv1 hlv.le]
  have hk0 : 0 < (1 + v)⁻¹ := by positivity
  have hHk : (1 + v / 2) * (1 + v)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  have hHk0 : 0 < (1 + v / 2) * (1 + v)⁻¹ := by positivity
  have hgap : 0 < min ((1 - (1 + v / 2) * (1 + v)⁻¹) / 2) (u / 2) :=
    lt_min (by linarith) (by linarith)
  have hlim : Filter.Tendsto (fun n : ℕ => ((1 + lam * v / 10) * (1 - lam)) ^ n * C₀)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const C₀
  obtain ⟨N, hN, hN1⟩ :=
    ((hlim.eventually (Iio_mem_nhds hgap)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨lam * v / 10, v / 10, v, (1 + (1 + v / 2) * (1 + v)⁻¹) / 2, N, by positivity,
    by positivity, hv, hv1, by linarith, by linarith, by linarith, hN1, ?_⟩
  intro e' ζ' he' hee hζ' hζζ c K hc hK0 hs
  have hs' : ∀ i < N, c (i + 1) ≤ step (lam * v / 10) (v / 10) lam (c i) (K i) := fun i hi =>
    (hs i hi).trans (step_mono he' hee hζ' hζζ h0.le h1 (hK0 i hi) le_rfl le_rfl)
  have hN' : ((1 + lam * v / 10) * (1 - lam)) ^ N * C₀
      < min ((1 - (1 + v / 2) * (1 + v)⁻¹) / 2) (u / 2) := hN
  constructor
  · intro hK
    have h := recursion_bound (by positivity) (by positivity) h0.le h1 hk0.le hC hH1 hH2 hc hK0 hK
      hs' N le_rfl
    have := hN'.trans_le (min_le_left _ _)
    linarith
  · intro hK
    have h := recursion_bound (by positivity) (by positivity) h0.le h1 (by linarith) hC hH1 hH2
      hc hK0 hK hs' N le_rfl
    have := hN'.trans_le (min_le_right _ _)
    nlinarith

/-- **Iteration along selected bands.** `P i c` = "the comparison with factor `c` holds after the
bands `0, …, i-1`". On a band of `S` one step is made, the other bands are skipped. -/
theorem iterate_select {P : ℕ → ℝ → Prop} {e ζ lam K C₀ : ℝ} {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) (h0 : P 0 C₀) (hskip : ∀ i < M, ∀ c, P i c → P (i + 1) c)
    (hstep : ∀ i ∈ S, ∀ n < S.card, P i (itr e ζ lam K C₀ n) →
      P (i + 1) (step e ζ lam (itr e ζ lam K C₀ n) K)) :
    P M (itr e ζ lam K C₀ S.card) := by
  classical
  have key : ∀ i ≤ M, P i (itr e ζ lam K C₀ (S.filter (· < i)).card) := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
        intro hi
        have hP := ih (by omega)
        by_cases hiS : i ∈ S
        · have hins : S.filter (· < i + 1) = insert i (S.filter (· < i)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hj, hji⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hji with h | h
              · exact Or.inr ⟨hj, h⟩
              · exact Or.inl h
            · rintro (rfl | ⟨hj, hji⟩)
              · exact ⟨hiS, by omega⟩
              · exact ⟨hj, by omega⟩
          have hcard : (S.filter (· < i + 1)).card = (S.filter (· < i)).card + 1 := by
            rw [hins, Finset.card_insert_of_notMem (by simp)]
          have hle : (S.filter (· < i + 1)).card ≤ S.card := Finset.card_filter_le _ _
          rw [hcard]
          exact hstep i hiS _ (by omega) hP
        · have heq : S.filter (· < i + 1) = S.filter (· < i) := by
            refine Finset.filter_congr fun j hj => ?_
            have : j ≠ i := fun h => hiS (h ▸ hj)
            omega
          rw [heq]
          exact hskip i (by omega) _ hP
  have hall : S.filter (· < M) = S :=
    Finset.filter_true_of_mem fun j hj => Finset.mem_range.1 (hS hj)
  simpa [hall] using key M le_rfl

end AlmostSureLFPP.Itr
