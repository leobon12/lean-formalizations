import LBMHigherDim.TimeChange.Spectral.TimeConv

/-!
# The law of large numbers for Gamma mixtures (blueprint L2A, Lemma L2A.5(d))

For `S_n ∼ Gamma(n+1, (n+1)/s)`: `E S_n = s`, `Var S_n = s²/(n+1)`; hence `E φ(S_n) → φ(s)` for `φ` bounded, measurable and
continuous at `s` (Chebyshev). `tendsto_integral_gammaDens`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

/-- `t^j · gammaDens n λ` is integrable on `(0, ∞)` with integral `(n+j)!/(n! λ^j)`. -/
theorem integral_pow_mul_gammaDens (n j : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t => t ^ j * gammaDens n lam t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ j * gammaDens n lam t = (n + j).factorial / (n.factorial * lam ^ j) := by
  have e : ∀ t ∈ Ioi (0 : ℝ), t ^ j * gammaDens n lam t =
      lam ^ (n + 1) / n.factorial * (t ^ (((n + j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(lam * t))) := by
    intro t ht
    have h1 : (((n + j + 1 : ℕ) : ℝ) - 1) = ((n + j : ℕ) : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_natCast, pow_add, gammaDens, neg_mul]
    ring
  have hI : IntegrableOn (fun t : ℝ => t ^ (((n + j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(lam * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((n + j + 1 : ℕ) : ℝ) - 1) (p := 1) (b := lam)
      (by push_cast; linarith [(Nat.cast_nonneg (n + j) : (0 : ℝ) ≤ _)]) one_pos hlam
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have hI2 : IntegrableOn (fun t : ℝ => lam ^ (n + 1) / n.factorial *
      (t ^ (((n + j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(lam * t)))) (Ioi 0) := hI.const_mul _
  refine ⟨hI2.congr_fun (fun t ht => (e t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hlam]
  have hG : Real.Gamma ((n + j + 1 : ℕ) : ℝ) = (n + j).factorial := by
    rw [show ((n + j + 1 : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [hG, Real.rpow_natCast, one_div, inv_pow]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hl : lam ≠ 0 := hlam.ne'
  rw [show n + j + 1 = (n + 1) + j by ring, pow_add]
  field_simp
  ring

/-- **Gamma mixtures concentrate** (Lemma L2A.5(d)): for `φ` bounded measurable and continuous at `s > 0`,
`∫ gammaDens n ((n+1)/s) φ → φ(s)`. -/
theorem tendsto_integral_gammaDens {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ t, |φ t| ≤ B) {s : ℝ}
    (hs : 0 < s) (hc : ContinuousAt φ s) :
    Tendsto (fun n : ℕ => ∫ t in Ioi 0, gammaDens n ((n + 1) / s) t * φ t) atTop (𝓝 (φ s)) := by
  set lam : ℕ → ℝ := fun n => (n + 1) / s with hlam_def
  have hlam : ∀ n, 0 < lam n := fun n => by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h0 := fun n => integral_pow_mul_gammaDens n 0 (hlam n)
  have h1 := fun n => integral_pow_mul_gammaDens n 1 (hlam n)
  have h2 := fun n => integral_pow_mul_gammaDens n 2 (hlam n)
  simp only [pow_zero, one_mul, pow_one, add_zero, mul_one] at h0 h1
  have hg0 : ∀ n, IntegrableOn (fun t => gammaDens n (lam n) t) (Ioi 0) := fun n => (h0 n).1
  have hint1 : ∀ n, ∫ t in Ioi (0 : ℝ), gammaDens n (lam n) t = 1 := fun n => by
    rw [(h0 n).2, div_self (by positivity)]
  -- the variance
  have hvar : ∀ n : ℕ, ∫ t in Ioi 0, gammaDens n (lam n) t * (t - s) ^ 2 = s ^ 2 / (n + 1) := by
    intro n
    have e : ∀ t : ℝ, gammaDens n (lam n) t * (t - s) ^ 2 =
        t ^ 2 * gammaDens n (lam n) t - 2 * s * (t * gammaDens n (lam n) t) + s ^ 2 * gammaDens n (lam n) t := by
      intro t; ring
    simp_rw [e]
    have hA : IntegrableOn (fun t => t ^ 2 * gammaDens n (lam n) t - 2 * s * (t * gammaDens n (lam n) t)) (Ioi 0) :=
      (h2 n).1.sub ((h1 n).1.const_mul _)
    have hA2 : IntegrableOn (fun t => 2 * s * (t * gammaDens n (lam n) t)) (Ioi 0) := (h1 n).1.const_mul _
    have hA3 : IntegrableOn (fun t => s ^ 2 * gammaDens n (lam n) t) (Ioi 0) := (hg0 n).const_mul _
    rw [integral_add hA hA3, integral_sub (h2 n).1 hA2, integral_const_mul, integral_const_mul, (h2 n).2, (h1 n).2,
      hint1 n]
    rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    simp only [hlam_def]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  set C : ℝ := 2 * B / δ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ t, |φ t - φ s| ≤ ε / 2 + C * (t - s) ^ 2 := by
    intro t
    by_cases ht : dist t s < δ
    · have := hδc ht
      rw [Real.dist_eq] at this
      nlinarith [sq_nonneg (t - s)]
    · rw [Real.dist_eq, not_lt] at ht
      have hsq : δ ^ 2 ≤ (t - s) ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (t - s), neg_abs_le (t - s)]) ht
        simpa [sq_abs] using this
      have h2B : |φ t - φ s| ≤ 2 * B := by
        calc |φ t - φ s| ≤ |φ t| + |φ s| := abs_sub _ _
          _ ≤ 2 * B := by linarith [hB t, hB s]
      have : 2 * B ≤ C * (t - s) ^ 2 := by
        rw [hC, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * s ^ 2 / (ε / 2) < N := exists_nat_gt _
  refine ⟨N, fun n hn => ?_⟩
  have hgφ : IntegrableOn (fun t => gammaDens n (lam n) t * φ t) (Ioi 0) :=
    (hg0 n).mul_bdd hφ.aestronglyMeasurable (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hB t)
  have hdiff : (∫ t in Ioi 0, gammaDens n (lam n) t * φ t) - φ s =
      ∫ t in Ioi 0, gammaDens n (lam n) t * (φ t - φ s) := by
    have e : ∀ t, gammaDens n (lam n) t * (φ t - φ s) = gammaDens n (lam n) t * φ t - φ s * gammaDens n (lam n) t :=
      fun t => by ring
    simp_rw [e]
    have hA : IntegrableOn (fun t => φ s * gammaDens n (lam n) t) (Ioi 0) := (hg0 n).const_mul _
    rw [integral_sub hgφ hA, integral_const_mul, hint1 n, mul_one]
  have hgnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ gammaDens n (lam n) t := fun t ht => gammaDens_nonneg n (hlam n).le (le_of_lt ht)
  have hdom : IntegrableOn (fun t => gammaDens n (lam n) t * (ε / 2 + C * (t - s) ^ 2)) (Ioi 0) := by
    have e : ∀ t, gammaDens n (lam n) t * (ε / 2 + C * (t - s) ^ 2) =
        ε / 2 * gammaDens n (lam n) t + C * (t ^ 2 * gammaDens n (lam n) t) -
          C * (2 * s) * (t * gammaDens n (lam n) t) + C * s ^ 2 * gammaDens n (lam n) t := fun t => by ring
    simp_rw [e]
    exact ((((hg0 n).const_mul _).add ((h2 n).1.const_mul _)).sub ((h1 n).1.const_mul _)).add ((hg0 n).const_mul _)
  show dist (∫ t in Ioi 0, gammaDens n (lam n) t * φ t) (φ s) < ε
  rw [Real.dist_eq, hdiff]
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  calc |∫ t in Ioi 0, gammaDens n (lam n) t * (φ t - φ s)|
      ≤ ∫ t in Ioi 0, |gammaDens n (lam n) t * (φ t - φ s)| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi 0, gammaDens n (lam n) t * (ε / 2 + C * (t - s) ^ 2) := by
        have hA : IntegrableOn (fun t => gammaDens n (lam n) t * φ t - φ s * gammaDens n (lam n) t) (Ioi 0) :=
          hgφ.sub ((hg0 n).const_mul (φ s))
        have hA' : IntegrableOn (fun t => |gammaDens n (lam n) t * (φ t - φ s)|) (Ioi 0) :=
          (hA.congr_fun (fun t _ => by ring) measurableSet_Ioi).abs
        refine setIntegral_mono_on hA' hdom measurableSet_Ioi fun t ht => ?_
        rw [abs_mul, abs_of_nonneg (hgnn t ht)]
        exact mul_le_mul_of_nonneg_left (hpt t) (hgnn t ht)
    _ = ε / 2 + C * (s ^ 2 / (n + 1)) := by
        have e : ∀ t, gammaDens n (lam n) t * (ε / 2 + C * (t - s) ^ 2) =
            ε / 2 * gammaDens n (lam n) t + C * (gammaDens n (lam n) t * (t - s) ^ 2) := fun t => by ring
        simp_rw [e]
        have hv : IntegrableOn (fun t => gammaDens n (lam n) t * (t - s) ^ 2) (Ioi 0) := by
          have e2 : ∀ t, gammaDens n (lam n) t * (t - s) ^ 2 = t ^ 2 * gammaDens n (lam n) t -
              2 * s * (t * gammaDens n (lam n) t) + s ^ 2 * gammaDens n (lam n) t := fun t => by ring
          simp_rw [e2]
          exact ((h2 n).1.sub ((h1 n).1.const_mul _)).add ((hg0 n).const_mul _)
        have hB1 : IntegrableOn (fun t => ε / 2 * gammaDens n (lam n) t) (Ioi 0) := (hg0 n).const_mul _
        have hB2 : IntegrableOn (fun t => C * (gammaDens n (lam n) t * (t - s) ^ 2)) (Ioi 0) := hv.const_mul _
        rw [integral_add hB1 hB2, integral_const_mul, integral_const_mul, hint1 n, hvar n, mul_one]
    _ < ε := by
        have hNpos : C * s ^ 2 / (ε / 2) < n + 1 := by linarith
        rw [div_lt_iff₀ (by positivity)] at hNpos
        have : C * (s ^ 2 / (n + 1)) < ε / 2 := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          linarith
        linarith

end LBMHigherDim.Spectral
