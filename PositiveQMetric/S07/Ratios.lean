import PositiveQMetric.S07.Envelopes

/-!
# Deterministic envelope ratios

SV-07.5, Lemma 7.2 and (7.3), paper text lines 1528–1548.
The local helper below consumes the large-gap conclusion of SV-07.4;
it does not assert that conclusion for an arbitrary positive sequence.
-/

noncomputable section

namespace PositiveQMetric

theorem pow2_sub (s t : ℝ) : pow2 (s - t) = pow2 s / pow2 t := by
  exact Real.rpow_sub (by norm_num) _ _

theorem pow2_neg (s : ℝ) : pow2 (-s) = (pow2 s)⁻¹ := by
  exact Real.rpow_neg (by norm_num) _

theorem one_le_pow2 {s : ℝ} (hs : 0 ≤ s) : 1 ≤ pow2 s := by
  simpa using pow2_mono hs

theorem crossingEnvelope_lower_ratio {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (a : ℝ) (t k : ℕ) :
    pow2 (a * k) ≤ crossingEnvelope c a t / crossingEnvelope c a (t + k) := by
  have h := crossingEnvelope_shift_le c a t k
  rw [show -a * (k : ℝ) = -(a * k) by ring, pow2_neg] at h
  apply (le_div_iff₀ (crossingEnvelope_pos hc a (t + k))).mpr
  simpa [mul_comm] using (le_div_iff₀ (pow2_pos _)).mp
    (by simpa [div_eq_mul_inv] using h)

/-- A large-gap lower bound extends to a lower bound at every index by
taking a positive minimum over just the finitely many initial indices. -/
theorem crossing_global_lower_of_large_gap {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {b : ℝ} {M : ℕ}
    (hgap : ∀ s m : ℕ, M ≤ m → c s * pow2 (-b * m) ≤ c (s + m)) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, d * pow2 (-b * n) ≤ c n := by
  let d := min (c 0) (crossingEnvelope (fun j => c j * pow2 (b * j)) 0 M)
  have hd : 0 < d := lt_min (hc 0)
    (crossingEnvelope_pos (fun j => mul_pos (hc j) (pow2_pos _)) 0 M)
  refine ⟨d, hd, fun n => ?_⟩
  by_cases hn : M ≤ n
  · have h := hgap 0 n hn
    simpa using (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow2_pos _).le).trans h
  · have hdn : d ≤ c n * pow2 (b * n) := by
      exact (min_le_right _ _).trans (by
        simpa using crossingEnvelope_le_term (fun j => c j * pow2 (b * j)) 0
          (show n ≤ M by omega))
    have h := mul_le_mul_of_nonneg_right hdn (pow2_pos (-b * n)).le
    have hp : pow2 (b * n) * pow2 (-b * n) = 1 := by
      rw [← pow2_add, show b * (n : ℝ) + -b * n = 0 by ring, pow2_zero]
    simpa only [mul_assoc, hp, mul_one] using h

theorem crossingEnvelope_lower_of_global_lower {c : ℕ → ℝ} {a b d : ℝ}
    (hd : 0 < d) (hab : a ≤ b)
    (hlower : ∀ n : ℕ, d * pow2 (-b * n) ≤ c n) (n : ℕ) :
    d * pow2 (-b * n) ≤ crossingEnvelope c a n := by
  apply Finset.le_inf'
  intro j hj
  have hjn : j ≤ n := by simpa using hj
  calc
    d * pow2 (-b * n) ≤ d * pow2 (-b * j + -a * (n - j : ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      apply pow2_mono
      rw [Nat.cast_sub hjn]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (Nat.cast_le.mpr hjn))]
    _ ≤ c j * pow2 (-a * (n - j : ℕ)) := by
      rw [pow2_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlower j) (pow2_pos _).le

/-- The deterministic part of SV-07.5. The only analytic premise is the
explicit large-gap estimate supplied by SV-07.4. -/
theorem envelope_ratios_of_large_gap {A c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) {a b : ℝ} (hab : a ≤ b) {M : ℕ}
    (hgap : ∀ s m : ℕ, M ≤ m → c s * pow2 (-b * m) ≤ c (s + m)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t k : ℕ,
      pow2 (a * k) ≤ crossingEnvelope c a t / crossingEnvelope c a (t + k) ∧
      crossingEnvelope c a t / crossingEnvelope c a (t + k) ≤ K * pow2 (b * k) ∧
      combinedEnvelope A (crossingEnvelope c a) t /
        combinedEnvelope A (crossingEnvelope c a) (t + k) ≤ K * pow2 (b * k) := by
  obtain ⟨d, hd, hglobal⟩ := crossing_global_lower_of_large_gap hc hgap
  let K := max 1 (c 0 / d) * pow2 ((b - a) * M)
  have hK1 : 1 ≤ K := by
    have hp := one_le_pow2 (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M))
    have hmax := le_max_left 1 (c 0 / d)
    dsimp [K]
    nlinarith
  have hKP : pow2 ((b - a) * M) ≤ K := by
    simpa [K] using mul_le_mul_of_nonneg_right (le_max_left 1 (c 0 / d))
      (pow2_pos ((b - a) * M)).le
  refine ⟨K, hK1, fun t k => ⟨crossingEnvelope_lower_ratio hc a t k, ?_⟩⟩
  have hCt := crossingEnvelope_pos hc a t
  have hCtk := crossingEnvelope_pos hc a (t + k)
  have hratio : crossingEnvelope c a t / crossingEnvelope c a (t + k) ≤ K * pow2 (b * k) := by
    obtain ⟨j, hj, hmin⟩ := crossingEnvelope_attained c a (t + k)
    by_cases hjt : j ≤ t
    · have hu : crossingEnvelope c a t ≤ c j * pow2 (-a * (t - j : ℕ)) :=
        crossingEnvelope_le_term c a hjt
      apply (div_le_iff₀ hCtk).mpr
      calc
        crossingEnvelope c a t ≤ c j * pow2 (-a * (t - j : ℕ)) := hu
        _ = pow2 (a * k) * crossingEnvelope c a (t + k) := by
          rw [hmin, show t + k - j = (t - j) + k by omega, Nat.cast_add]
          rw [mul_add, pow2_add]
          have hp : pow2 (a * k) * pow2 (-a * k) = 1 := by
            rw [← pow2_add, show a * (k : ℝ) + -a * k = 0 by ring, pow2_zero]
          nlinarith [hp]
        _ ≤ (K * pow2 (b * k)) * crossingEnvelope c a (t + k) := by
          apply mul_le_mul_of_nonneg_right _ hCtk.le
          exact (pow2_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg k))).trans
            (by simpa using mul_le_mul_of_nonneg_right hK1 (pow2_pos (b * k)).le)
    · by_cases htM : M ≤ t
      · let s := t - M
        have hs : s + M = t := Nat.sub_add_cancel htM
        have hsj : s ≤ j := by dsimp [s]; omega
        have hgj : c s * pow2 (-b * (j - s : ℕ)) ≤ c j := by
          simpa only [Nat.add_sub_of_le hsj] using hgap s (j - s) (by dsimp [s]; omega)
        have hut : crossingEnvelope c a t ≤ c s * pow2 (-a * M) := by
          simpa only [show t - s = M by dsimp [s]; omega] using
            crossingEnvelope_le_term c a (show s ≤ t by dsimp [s]; omega)
        have hlow : c s * pow2 (-b * (j - s : ℕ)) * pow2 (-a * (t + k - j : ℕ)) ≤
            crossingEnvelope c a (t + k) := by
          rw [hmin]
          exact mul_le_mul_of_nonneg_right hgj (pow2_pos _).le
        have hexp : -a * (M : ℝ) ≤
            (b - a) * M + b * k + (-b * (j - s : ℕ) + -a * (t + k - j : ℕ)) := by
          rw [Nat.cast_sub hsj, Nat.cast_sub hj, Nat.cast_add]
          have hsr : (s : ℝ) + M = t := by exact_mod_cast hs
          have hjr : (j : ℝ) ≤ t + k := by exact_mod_cast hj
          nlinarith [mul_nonneg (sub_nonneg.mpr hab)
            (sub_nonneg.mpr hjr),
            congrArg (fun x : ℝ => b * x) hsr]
        apply (div_le_iff₀ hCtk).mpr
        calc
          crossingEnvelope c a t ≤ c s * pow2 (-a * M) := hut
          _ ≤ c s * pow2 ((b - a) * M + b * k +
              (-b * (j - s : ℕ) + -a * (t + k - j : ℕ))) :=
            mul_le_mul_of_nonneg_left (pow2_mono hexp) (hc s).le
          _ = (pow2 ((b - a) * M) * pow2 (b * k)) *
              (c s * pow2 (-b * (j - s : ℕ)) * pow2 (-a * (t + k - j : ℕ))) := by
            rw [pow2_add, pow2_add, pow2_add]
            ring
          _ ≤ (K * pow2 (b * k)) * crossingEnvelope c a (t + k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hKP (pow2_pos _).le) hlow
              (mul_nonneg (mul_nonneg (hc s).le (pow2_pos _).le) (pow2_pos _).le)
              (mul_nonneg (lt_of_lt_of_le zero_lt_one hK1).le (pow2_pos _).le)
      · have hut : crossingEnvelope c a t ≤ c 0 * pow2 (-a * t) := by
          simpa using crossingEnvelope_le_term c a (Nat.zero_le t)
        have hlow := crossingEnvelope_lower_of_global_lower hd hab hglobal (t + k)
        have hconst : c 0 ≤ max 1 (c 0 / d) * d :=
          (div_le_iff₀ hd).mp (le_max_right _ _)
        have hexp : -a * (t : ℝ) ≤ (b - a) * M + b * k + -b * (t + k : ℕ) := by
          rw [Nat.cast_add]
          have ht : (t : ℝ) ≤ M := Nat.cast_le.mpr (by omega)
          nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht)]
        apply (div_le_iff₀ hCtk).mpr
        calc
          crossingEnvelope c a t ≤ c 0 * pow2 (-a * t) := hut
          _ ≤ (max 1 (c 0 / d) * d) *
              pow2 ((b - a) * M + b * k + -b * (t + k : ℕ)) :=
            mul_le_mul hconst (pow2_mono hexp) (pow2_pos _).le (by positivity)
          _ = (K * pow2 (b * k)) * (d * pow2 (-b * (t + k : ℕ))) := by
            dsimp [K]
            rw [pow2_add, pow2_add]
            ring
          _ ≤ (K * pow2 (b * k)) * crossingEnvelope c a (t + k) :=
            mul_le_mul_of_nonneg_left hlow
              (mul_nonneg (lt_of_lt_of_le zero_lt_one hK1).le (pow2_pos _).le)
  refine ⟨hratio, le_trans ?_ hratio⟩
  unfold combinedEnvelope
  rw [mul_div_mul_comm]
  exact mul_le_of_le_one_left (div_nonneg hCt.le hCtk.le)
    ((div_le_one (recordRatio_pos A (crossingEnvelope c a) (t + k))).mpr
      (recordRatio_monotone A (crossingEnvelope c a) (Nat.le_add_right t k)))

end PositiveQMetric
