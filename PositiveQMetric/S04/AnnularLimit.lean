import SupercriticalLQGUniqueness.Exponent.Fekete
import SupercriticalLQGUniqueness.B2.QPos.Asymptotic

/-!
# The numerical limit in SV-04.9

This module supplies the numerical argument in Proposition 4.4, source text
lines 1074–1081 (PDF p. 20). Its hypotheses are the numerical conclusions of
SV-04.4 and SV-04.8; these helpers do not assert those preceding estimates.
The generalized subadditive lemma is reused from the proved library.
-/

set_option autoImplicit false

open Filter Topology

namespace PositiveQMetric

/-- SV-04.9's numerical helper: linear growth and the exact `2/3` almost
superadditive error imply convergence of the normalized sequence. -/
theorem exists_limit_of_two_thirds_almost_superadditive
    (a : ℕ → ℝ) (A C : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ n : ℕ, |a n| ≤ A * n)
    (hsuper : ∀ m n : ℕ, 0 < m → 0 < n →
      a m + a n - C * ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ a (m + n)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => a n / n) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ :=
    SupercriticalLQGUniqueness.Exponent.Fekete.fekete_two_thirds_error
      (fun n => -a n) C A 1 1 hC
      (fun n _ => by have := (abs_le.mp (hgrowth n)).2; linarith)
      (fun m n hm hn _ => by
        have := hsuper m n hm hn
        linarith)
  refine ⟨-L, ?_⟩
  simpa only [neg_div, neg_neg] using hL.neg

/-- The unique real annular parameter associated with the numerical hypotheses
of SV-04.9. No positivity of this parameter is asserted. -/
theorem existsUnique_annularParameter_of_almost_superadditive
    (a : ℕ → ℝ) (ξ A C : ℝ) (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hgrowth : ∀ n : ℕ, |a n| ≤ A * n)
    (hsuper : ∀ m n : ℕ, 0 < m → 0 < n →
      a m + a n - C * ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ a (m + n)) :
    ∃! Q : ℝ, Tendsto (fun n : ℕ => a n / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * Q))) := by
  obtain ⟨L, hL⟩ :=
    exists_limit_of_two_thirds_almost_superadditive a A C hC hgrowth hsuper
  have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlim : Tendsto (fun n : ℕ => a n / Real.log 2 / n)
      atTop (𝓝 (L / Real.log 2)) := by
    convert hL.div_const (Real.log 2) using 1
    ext n
    ring
  refine ⟨(1 + L / Real.log 2) / ξ, ?_, ?_⟩
  · convert hlim using 1
    field_simp
    ring
  · intro Q hQ
    have heq := tendsto_nhds_unique hQ hlim
    apply (eq_div_iff hξ.ne').mpr
    nlinarith

/-- Definition following the unique-limit characterization, as required in
SV-04.9. All prior numerical hypotheses remain explicit. -/
noncomputable def annularParameterOfAlmostSuperadditive
    (a : ℕ → ℝ) (ξ A C : ℝ) (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hgrowth : ∀ n : ℕ, |a n| ≤ A * n)
    (hsuper : ∀ m n : ℕ, 0 < m → 0 < n →
      a m + a n - C * ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ a (m + n)) : ℝ :=
  Classical.choose
    (existsUnique_annularParameter_of_almost_superadditive a ξ A C hξ hC hgrowth hsuper)

/-- Characterization of the chosen numerical annular parameter. -/
theorem annularParameterOfAlmostSuperadditive_spec
    (a : ℕ → ℝ) (ξ A C : ℝ) (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hgrowth : ∀ n : ℕ, |a n| ≤ A * n)
    (hsuper : ∀ m n : ℕ, 0 < m → 0 < n →
      a m + a n - C * ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ a (m + n)) :
    Tendsto (fun n : ℕ => a n / Real.log 2 / n) atTop
      (𝓝 (-(1 - ξ * annularParameterOfAlmostSuperadditive a ξ A C hξ hC hgrowth hsuper))) :=
  (Classical.choose_spec
    (existsUnique_annularParameter_of_almost_superadditive a ξ A C hξ hC hgrowth hsuper)).1

/-- The quantile-comparison error in SV-04.3 is sublinear. -/
theorem sqrt_nat_add_one_div_nat_tendsto_zero :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have hs := SupercriticalLQGUniqueness.B2.QPos.sqrt_nat_div_nat_tendsto_zero.comp
    (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    convert tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) using 1
    norm_num
  have h := hs.mul hr
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp only [Function.comp_def]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hn1]

/-- Fixed-quantile normalized logarithms have the median limit if their
logarithms differ by the `O(√(n+1))` estimate proved in SV-04.3. -/
theorem normalized_limit_of_sqrt_log_error
    {a b : ℕ → ℝ} {C L : ℝ}
    (herror : ∀ n : ℕ, |b n - a n| ≤ C * Real.sqrt ((n : ℝ) + 1))
    (ha : Tendsto (fun n : ℕ => a n / Real.log 2 / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => b n / Real.log 2 / n) atTop (𝓝 L) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hz : Tendsto (fun n : ℕ => (b n - a n) / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => C * (Real.sqrt ((n : ℝ) + 1) / n))
    · exact Eventually.of_forall fun n => by
        simpa only [Real.norm_eq_abs, abs_div,
          abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n), mul_div_assoc]
          using div_le_div_of_nonneg_right (herror n) (Nat.cast_nonneg n)
    · simpa using sqrt_nat_add_one_div_nat_tendsto_zero.const_mul C
  have h := ha.add (hz.div_const (Real.log 2))
  simp only [zero_div, add_zero] at h
  convert h using 1
  ext n
  ring

#print axioms exists_limit_of_two_thirds_almost_superadditive
#print axioms existsUnique_annularParameter_of_almost_superadditive
#print axioms annularParameterOfAlmostSuperadditive_spec
#print axioms normalized_limit_of_sqrt_log_error

end PositiveQMetric
