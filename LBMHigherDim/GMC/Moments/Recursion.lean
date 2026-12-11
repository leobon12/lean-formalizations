import Mathlib

/-!
# An elementary recursion (blueprint L1B, Lemma L1B.3)

`LBMHigherDim.exists_gaussian_bound_of_recursion`: if `f : ℝ → [0,1]` is nonincreasing, `f(t) → 0`, and
`f(t) ≤ f(3t/4)² + e^{−at²}` for `t ≥ t_*` (`a > 0`), then `f(t) ≤ C e^{−ct²}` for all `t ≥ 0`, with `c > 0`.

Proof (a multiplicative version of the blueprint's): choose `t₀ ≥ max(t_*, 1)` with `f(t₀) ≤ 1/8` and `e^{−at₀²} ≤ 1/16`;
with `t_k = (4/3)^k t₀` and `r = 16/9`, induction gives `f(t_k) ≤ ½ (1/4)^{r^k}` (using `2r^k ≥ r^{k+1}` and
`(1/4)^{2R} ≤ ¼ (1/4)^R` for `R ≥ 1`); for `t_k ≤ t < t_{k+1}`, `r^k > (9/16)(t/t₀)²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

namespace LBMHigherDim

theorem quarter_rpow_two_mul_le {R : ℝ} (hR : 1 ≤ R) : (1 / 4 : ℝ) ^ (2 * R) ≤ 1 / 4 * (1 / 4 : ℝ) ^ R := by
  have h : (1 / 4 : ℝ) ^ (2 * R) = (1 / 4 : ℝ) ^ R * (1 / 4 : ℝ) ^ R := by
    rw [two_mul, Real.rpow_add (by norm_num)]
  rw [h, mul_comm (1 / 4 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  calc (1 / 4 : ℝ) ^ R ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hR
    _ = 1 / 4 := Real.rpow_one _

/-- **Lemma L1B.3.** -/
theorem exists_gaussian_bound_of_recursion {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1)
    (hmono : Antitone f) (hlim : Tendsto f atTop (𝓝 0)) {a tstar : ℝ} (ha : 0 < a)
    (hrec : ∀ t, tstar ≤ t → f t ≤ f (3 / 4 * t) ^ 2 + Real.exp (-(a * t ^ 2))) :
    ∃ c > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → f t ≤ C * Real.exp (-(c * t ^ 2)) := by
  -- choice of `t₀`
  have hev : ∀ᶠ t in atTop, f t ≤ 1 / 8 ∧ Real.exp (-(a * t ^ 2)) ≤ 1 / 16 ∧ tstar ≤ t ∧ 1 ≤ t := by
    refine (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      (Eventually.and ?_ ((eventually_ge_atTop tstar).and (eventually_ge_atTop 1)))
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(a * t ^ 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop ha
    exact h1.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨t₀, ht₀f, ht₀e, ht₀s, ht₀1⟩ := hev.exists
  have ht₀pos : 0 < t₀ := by linarith
  set r : ℝ := 16 / 9 with hr
  set tk : ℕ → ℝ := fun k => (4 / 3 : ℝ) ^ k * t₀ with htk
  have htk_ge : ∀ k, t₀ ≤ tk k := fun k => le_mul_of_one_le_left ht₀pos.le (one_le_pow₀ (by norm_num))
  have hr_k : ∀ k, (tk k / t₀) ^ 2 = r ^ k := fun k => by
    simp only [htk, hr]; field_simp; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hrpos : ∀ k : ℕ, (1 : ℝ) ≤ r ^ k := fun k => one_le_pow₀ (by norm_num)
  -- the induction
  have hind : ∀ k : ℕ, f (tk k) ≤ 1 / 2 * (1 / 4 : ℝ) ^ (r ^ k : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Real.rpow_one, htk, one_mul]
      linarith
    | succ k ih =>
      have h34 : 3 / 4 * tk (k + 1) = tk k := by simp only [htk, pow_succ]; ring
      have hR := hrpos (k + 1)
      have hrec' := hrec (tk (k + 1)) (ht₀s.trans (htk_ge _))
      rw [h34] at hrec'
      -- the square term
      have hsq : f (tk k) ^ 2 ≤ 1 / 4 * (1 / 4 : ℝ) ^ (2 * r ^ k : ℝ) := by
        have h0 := hf0 (tk k)
        calc f (tk k) ^ 2 ≤ (1 / 2 * (1 / 4 : ℝ) ^ (r ^ k : ℝ)) ^ 2 := pow_le_pow_left₀ h0 ih 2
          _ = 1 / 4 * (1 / 4 : ℝ) ^ (2 * r ^ k : ℝ) := by
            rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            norm_num
            ring_nf
      have hsq2 : (1 / 4 : ℝ) ^ (2 * r ^ k : ℝ) ≤ (1 / 4 : ℝ) ^ (r ^ (k + 1) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
        have hr2 : r ≤ 2 := by rw [hr]; norm_num
        calc r ^ (k + 1) = r ^ k * r := pow_succ _ _
          _ ≤ r ^ k * 2 := mul_le_mul_of_nonneg_left hr2 (by positivity)
          _ = 2 * r ^ k := by ring
      -- the Gaussian term
      have hexp : Real.exp (-(a * tk (k + 1) ^ 2)) ≤ 1 / 4 * (1 / 4 : ℝ) ^ (r ^ (k + 1) : ℝ) := by
        have e1 : Real.exp (-(a * tk (k + 1) ^ 2)) = Real.exp (-(a * t₀ ^ 2)) ^ (r ^ (k + 1) : ℝ) := by
          rw [← Real.exp_mul, ← hr_k]; congr 1; field_simp
        rw [e1]
        calc Real.exp (-(a * t₀ ^ 2)) ^ (r ^ (k + 1) : ℝ) ≤ (1 / 16 : ℝ) ^ (r ^ (k + 1) : ℝ) :=
              Real.rpow_le_rpow (Real.exp_pos _).le ht₀e (by linarith)
          _ = (1 / 4 : ℝ) ^ (2 * r ^ (k + 1) : ℝ) := by
              rw [Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ _ := quarter_rpow_two_mul_le hR
      calc f (tk (k + 1)) ≤ f (tk k) ^ 2 + Real.exp (-(a * tk (k + 1) ^ 2)) := hrec'
        _ ≤ 1 / 4 * (1 / 4 : ℝ) ^ (r ^ (k + 1) : ℝ) + 1 / 4 * (1 / 4 : ℝ) ^ (r ^ (k + 1) : ℝ) := by
            gcongr
            exact hsq.trans (mul_le_mul_of_nonneg_left hsq2 (by norm_num))
        _ = 1 / 2 * (1 / 4 : ℝ) ^ (r ^ (k + 1) : ℝ) := by ring
  -- conclusion
  set c : ℝ := Real.log 4 * (9 / 16) / t₀ ^ 2 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, Real.exp (c * t₀ ^ 2), fun t ht => ?_⟩
  rcases lt_or_ge t t₀ with hlt | hge
  · refine (hf1 t).trans ?_
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have : t ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ ht hlt.le 2
    nlinarith
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (show 1 ≤ t / t₀ by rwa [le_div_iff₀ ht₀pos, one_mul])
      (show (1 : ℝ) < 4 / 3 by norm_num)
    have hkt : tk k ≤ t := by simp only [htk]; rwa [le_div_iff₀ ht₀pos] at hk1
    have hfk := (hmono hkt).trans (hind k)
    -- `r^k ≥ (9/16)(t/t₀)²`
    have hrk : 9 / 16 * (t / t₀) ^ 2 ≤ r ^ k := by
      have h1 : (t / t₀) ^ 2 ≤ ((4 / 3 : ℝ) ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ht ht₀pos.le) hk2.le 2
      have h2 : ((4 / 3 : ℝ) ^ (k + 1)) ^ 2 = 16 / 9 * r ^ k := by
        rw [hr, ← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num; ring
      rw [h2] at h1; linarith
    calc f t ≤ 1 / 2 * (1 / 4 : ℝ) ^ (r ^ k : ℝ) := hfk
      _ ≤ (1 / 4 : ℝ) ^ (9 / 16 * (t / t₀) ^ 2 : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hrk
          have h0 : 0 ≤ (1 / 4 : ℝ) ^ (r ^ k : ℝ) := Real.rpow_nonneg (by norm_num) _
          linarith
      _ = Real.exp (-(c * t ^ 2)) := by
          rw [Real.rpow_def_of_pos (by norm_num), hc]
          congr 1
          rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
          field_simp
      _ ≤ Real.exp (c * t₀ ^ 2) * Real.exp (-(c * t ^ 2)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.2 (by positivity))

end LBMHigherDim
