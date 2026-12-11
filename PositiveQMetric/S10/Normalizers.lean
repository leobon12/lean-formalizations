import PositiveQMetric.S10.Inputs
import PositiveQMetric.S07.Ratios

/-!
# Integer normalizer comparisons

SV-10.8, paper Theorem 11.1(1), (11.1), text lines 2102–2107,
PDF p. 39. These are deterministic assembly lemmas. Boundedness of the
literal record ratio is the output of SV-10.7, not an added field axiom.
The crossing and moment sequences are parameters with their explicit
preceding properties; the shared §7 envelopes are used without redefinition.
-/

noncomputable section
namespace PositiveQMetric

/-- Once SV-10.7 bounds the running record, (5.1) and the quantile
moment inequality give the exact two-sided comparison with `C_n`. -/
theorem s10_normalizers_of_bounded_record {A b c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (a : ℝ) {f KR : ℝ} (hf : 0 < f)
    (hmarkov : ∀ n, f * b n ≤ A n)
    (hcompare : S05PointCrossingComparisonInput b c)
    (hbounded : ∀ n, recordRatio A (crossingEnvelope c a) n ≤ KR) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ n,
      k * crossingEnvelope c a n ≤ b n ∧ b n ≤ K * crossingEnvelope c a n := by
  obtain ⟨J, hJ, hcomp⟩ := hcompare
  have hKR : 0 < KR := zero_lt_one.trans_le
    ((one_le_recordRatio A (crossingEnvelope c a) 0).trans (hbounded 0))
  refine ⟨1 / J, KR / f, by positivity, div_pos hKR hf, fun n => ⟨?_, ?_⟩⟩
  · have hl : crossingEnvelope c a n ≤ J * b n :=
      (crossingEnvelope_le c a n).trans (hcomp n)
    have hdiv := (div_le_iff₀ hJ).mpr (by simpa [mul_comm] using hl)
    calc
      (1 / J) * crossingEnvelope c a n = crossingEnvelope c a n / J := by ring
      _ ≤ _ := hdiv
  · have hA : A n ≤ KR * crossingEnvelope c a n :=
      (pointMoment_le_combinedEnvelope (crossingEnvelope_pos hc a) n).trans
        (mul_le_mul_of_nonneg_right (hbounded n) (crossingEnvelope_pos hc a n).le)
    have hdiv := (le_div_iff₀ hf).mpr (by simpa [mul_comm] using (hmarkov n).trans hA)
    calc
      b n ≤ (KR * crossingEnvelope c a n) / f := hdiv
      _ = (KR / f) * crossingEnvelope c a n := by ring

/-- Transferring two-sided envelope ratios through two-sided positive
normalizer comparison keeps both constants uniform in the scale indices. -/
theorem s10_transfer_integer_ratios {b C : ℕ → ℝ}
    (hC : ∀ n, 0 < C n) {k K U lo hi : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hcomp : ∀ n, k * C n ≤ b n ∧ b n ≤ K * C n)
    (hratio : ∀ s t : ℕ, s ≤ t →
      pow2 (lo * ((t : ℝ) - s)) ≤ C s / C t ∧
      C s / C t ≤ U * pow2 (hi * ((t : ℝ) - s))) :
    ∀ s t : ℕ, s ≤ t →
      (k / K) * pow2 (lo * ((t : ℝ) - s)) ≤ b s / b t ∧
      b s / b t ≤ (K / k * U) * pow2 (hi * ((t : ℝ) - s)) := by
  have hb n : 0 < b n := (mul_pos hk (hC n)).trans_le (hcomp n).1
  intro s t hst
  have hlow : (k * C s) / (K * C t) ≤ b s / b t :=
    div_le_div₀ (hb s).le (hcomp s).1 (hb t) (hcomp t).2
  have hupp : b s / b t ≤ (K * C s) / (k * C t) :=
    div_le_div₀ (mul_pos hK (hC s)).le (hcomp s).2 (mul_pos hk (hC t)) (hcomp t).1
  constructor
  · calc
      _ ≤ (k / K) * (C s / C t) :=
        mul_le_mul_of_nonneg_left (hratio s t hst).1 (div_pos hk hK).le
      _ = (k * C s) / (K * C t) := by ring
      _ ≤ _ := hlow
  · calc
      _ ≤ (K * C s) / (k * C t) := hupp
      _ = (K / k) * (C s / C t) := by ring
      _ ≤ (K / k) * (U * pow2 (hi * ((t : ℝ) - s))) :=
        mul_le_mul_of_nonneg_left (hratio s t hst).2 (div_pos hK hk).le
      _ = _ := by ring

/-- The integer ratio assertion for any fixed admissible envelope slack.
The only earlier-section stochastic input here is the exact integer
large-gap statement SV-07.4. -/
theorem s10_integer_ratios_of_normalizer_comparison {A b c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) {chi eta delta k K : ℝ}
    (heta : 0 ≤ eta) (hdelta : 0 < delta) (hk : 0 < k) (hK : 0 < K)
    (hgap : S07CrossingLargeGapInput c chi)
    (hcomp : ∀ n, k * crossingEnvelope c (chi - eta) n ≤ b n ∧
      b n ≤ K * crossingEnvelope c (chi - eta) n) :
    ∃ clo chi' : ℝ, 0 < clo ∧ 0 < chi' ∧ ∀ s t : ℕ, s ≤ t →
      clo * pow2 ((chi - eta) * ((t : ℝ) - s)) ≤ b s / b t ∧
      b s / b t ≤ chi' * pow2 ((chi + delta) * ((t : ℝ) - s)) := by
  obtain ⟨M, hM⟩ := hgap delta hdelta
  obtain ⟨U, hU, hrat⟩ := envelope_ratios_of_large_gap (A := A) hc
    (show chi - eta ≤ chi + delta by linarith) hM
  have hUP : 0 < U := zero_lt_one.trans_le hU
  refine ⟨k / K, K / k * U, div_pos hk hK, mul_pos (div_pos hK hk) hUP, ?_⟩
  apply s10_transfer_integer_ratios (crossingEnvelope_pos hc (chi - eta)) hk hK hcomp
  intro s t hst
  have h := hrat s (t - s)
  rw [Nat.add_sub_of_le hst, Nat.cast_sub hst] at h
  exact ⟨h.1, h.2.1⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10_normalizers_of_bounded_record
#print axioms PositiveQMetric.s10_transfer_integer_ratios
#print axioms PositiveQMetric.s10_integer_ratios_of_normalizer_comparison
