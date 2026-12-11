import PositiveQMetric.S07.Envelopes

/-!
# From integer ratios and a fractional bridge to all real ratios

SV-10.10, paper (11.1), text lines 2108–2121, PDF p. 39.
This is the final flooring argument, including gaps smaller than one and
equal cutoffs. It does not assert the separate stochastic fractional
bridge or the real-depth large-gap estimate of SV-10.9.
-/

noncomputable section
namespace PositiveQMetric

/-- Rounding a real scale gap changes either exponential factor by a
constant, with no restriction on the sign of its exponent. -/
theorem s10_pow2_gap_rounding {a x y : ℝ} (hgap : |x - y| ≤ 1) :
    pow2 (-|a|) * pow2 (a * y) ≤ pow2 (a * x) ∧
      pow2 (a * x) ≤ pow2 |a| * pow2 (a * y) := by
  have hmul : |a * (x - y)| ≤ |a| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap (abs_nonneg a)
  constructor
  · rw [← pow2_add]
    apply pow2_mono
    have hl := (abs_le.mp hmul).1
    nlinarith
  · rw [← pow2_add]
    apply pow2_mono
    have hu := (abs_le.mp hmul).2
    nlinarith

/-- The all-real ratio conclusion of SV-10.10 from its two separately
proved quantitative ingredients. The constants absorb every fractional
part uniformly, independently of `s,t`. -/
theorem s10_real_ratios_of_fractional_bridge (b : ℝ → ℝ)
    (hb : ∀ t, 0 ≤ t → 0 < b t)
    {k K clo chi lo hi : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hclo : 0 < clo) (hchi : 0 < chi)
    (hfrac : ∀ (n : ℕ) (theta : ℝ), 0 ≤ theta → theta ≤ 1 →
      k * b n ≤ b ((n : ℝ) + theta) ∧ b ((n : ℝ) + theta) ≤ K * b n)
    (hint : ∀ i j : ℕ, i ≤ j →
      clo * pow2 (lo * ((j : ℝ) - i)) ≤ b i / b j ∧
      b i / b j ≤ chi * pow2 (hi * ((j : ℝ) - i))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      c * pow2 (lo * (t - s)) ≤ b s / b t ∧
      b s / b t ≤ C * pow2 (hi * (t - s)) := by
  refine ⟨(k / K) * clo * pow2 (-|lo|),
    (K / k) * chi * pow2 |hi|,
    mul_pos (mul_pos (div_pos hk hK) hclo) (pow2_pos _),
    mul_pos (mul_pos (div_pos hK hk) hchi) (pow2_pos _), ?_⟩
  intro s t hs hst
  have ht : 0 ≤ t := hs.trans hst
  let i := ⌊s⌋₊
  let j := ⌊t⌋₊
  have hi₀ : (i : ℝ) ≤ s := Nat.floor_le hs
  have hj₀ : (j : ℝ) ≤ t := Nat.floor_le ht
  have hi₁ : s < (i : ℝ) + 1 := Nat.lt_floor_add_one s
  have hj₁ : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
  have hij : i ≤ j := Nat.floor_mono hst
  have hfs := hfrac i (s - i) (by linarith) (by linarith)
  have hft := hfrac j (t - j) (by linarith) (by linarith)
  rw [add_sub_cancel] at hfs hft
  have hbsi := hb i (Nat.cast_nonneg i)
  have hbtj := hb j (Nat.cast_nonneg j)
  have hlow : (k / K) * (b i / b j) ≤ b s / b t := by
    have h := div_le_div₀ (hb s hs).le hfs.1 (hb t ht) hft.2
    have heq : (k * b i) / (K * b j) = (k / K) * (b i / b j) := by ring
    rw [heq] at h
    exact h
  have hupp : b s / b t ≤ (K / k) * (b i / b j) := by
    have h := div_le_div₀ (mul_pos hK hbsi).le hfs.2 (mul_pos hk hbtj) hft.1
    have heq : (K * b i) / (k * b j) = (K / k) * (b i / b j) := by ring
    rw [heq] at h
    exact h
  have herr : |((j : ℝ) - i) - (t - s)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hroundlo := (s10_pow2_gap_rounding (a := lo) herr).1
  have hroundhi := (s10_pow2_gap_rounding (a := hi) herr).2
  constructor
  · calc
      _ = (k / K) * (clo * (pow2 (-|lo|) * pow2 (lo * (t - s)))) := by ring
      _ ≤ (k / K) * (clo * pow2 (lo * ((j : ℝ) - i))) := by gcongr
      _ ≤ (k / K) * (b i / b j) := by gcongr; exact (hint i j hij).1
      _ ≤ _ := hlow
  · calc
      _ ≤ (K / k) * (b i / b j) := hupp
      _ ≤ (K / k) * (chi * pow2 (hi * ((j : ℝ) - i))) := by gcongr; exact (hint i j hij).2
      _ ≤ (K / k) * (chi * (pow2 |hi| * pow2 (hi * (t - s)))) := by gcongr
      _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.s10_pow2_gap_rounding
#print axioms PositiveQMetric.s10_real_ratios_of_fractional_bridge
