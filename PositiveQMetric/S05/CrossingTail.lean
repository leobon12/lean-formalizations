import PositiveQMetric.S05.InverseTail
import PositiveQMetric.S05.InverseMoment

/-!
# Lemma 5.2: the inverse crossing tail (5.5) and all inverse moments

SV-05.5 and SV-05.6, paper text lines 1224–1250 (PDF p. 23), for the actual
objects: `T_n(A) = acrossDist ξ X_n z ρo ρi` (the `D_n` crossing distance of the
fixed coordinate-cube annulus `A = cbox z ρo \ obox z ρi`), the low quantile
`c_n = lowCrossingQuantile` of SV-05.1, and the minimum envelope
`C_n = crossingEnvelope c (χ_a - η) n` of SV-05.2.

The predecessor inputs are exactly: `FineSplitInput` (the split (4.1)),
`FiniteCutoffDistanceInput` (SV-04.1), and `CoarseInfimumTailInput`
(Lemmas 2.4–2.5 for the coarse and full infima on the working box).
The tail holds for every real `η` (the source fixes `η > 0`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- `pow2 (-a n) = exp(-a n log 2)`. -/
theorem pow2_neg_mul_eq_exp (a : ℝ) (n : ℕ) :
    pow2 (-a * (n - 0 : ℕ)) = Real.exp (-a * n * Real.log 2) := by
  rw [pow2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Nat.sub_zero]
  ring_nf

/-- **SV-05.5, equation (5.5).** For the fixed annulus `cbox z ρo \ obox z ρi`
inside the working box `obox 0 M`, there are `C_A, c_A > 0` and `t_A ≥ 2` with
`P[D_n(across A) < e^{-t} C_n] ≤ C_A exp(-c_A t²/log(t+2))` for all `n` and
all `t ≥ t_A`. -/
theorem crossing_inverse_tail {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) (chiA eta : ℝ) :
    ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ tA : ℝ, 2 ≤ tA ∧
      ∀ n : ℕ, ∀ t : ℝ, tA ≤ t →
        P.real {ω | acrossDist xi (X n ω) z ρo ρi <
            Real.exp (-t) * crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (chiA - eta) n} ≤
          CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)) := by
  set c := lowCrossingQuantile P X xi p₀ R with hcdef
  have hc : ∀ n, 0 < c n := fun n => lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR n
  obtain ⟨CA, hCA, cA, hcA, ellA, hdet⟩ := fine_shell_detection_across hd P hW X hX G F
    hsplit hbridge hxi.le hR hp₀ hp₁ htheta hcount hsmall hM z hρi hρ hA
  refine inverse_tail_of_detection P (V := obox (0 : Space d) M) (chi := chiA - eta)
    (fun n ω => acrossDist xi (X n ω) z ρo ρi) c
    (fun n => crossingEnvelope c (chiA - eta) n) hc
    (fun n => crossingEnvelope_pos hc _ n) hxi (sub_pos.mpr hρ) ?_ ?_ ?_ X G hcoarse ?_
    hCA hcA (ellA := ellA) ?_
  · intro k n hk
    have h := lowerEnvelope_ratio hc chiA eta hk
    rwa [le_div_iff₀ (crossingEnvelope_pos hc _ n), mul_comm] at h
  · exact fun n => crossingEnvelope_le c _ n
  · intro n
    have h := crossingEnvelope_le_term c (chiA - eta) (Nat.zero_le n)
    rwa [pow2_neg_mul_eq_exp] at h
  · intro n ω m hm
    have h := exp_mul_le_acrossDist (ξ := xi) hd (X n ω).continuous hρi hρ
      (m := xi * m) (c := z) (fun x hx => mul_le_mul_of_nonneg_left
        (hm x (hA hx.1)) hxi.le)
    linarith
  · intro ell n hell hln
    obtain ⟨E, -, hEP, hEgood⟩ := hdet ell n hell hln
    exact ⟨E, hEP, hEgood⟩

/-- **SV-05.6.** All fixed inverse moments of the annular crossing in units
of the minimum envelope are bounded uniformly in the cutoff:
`sup_n E[(C_n / D_n(across A))^s] ≤ M_(A,s)` for every real `s > 0`. -/
theorem crossing_inverse_moment {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) (chiA eta : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ Mmom : ℝ, 0 < Mmom ∧ ∀ n : ℕ,
      Integrable (fun ω => (crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (chiA - eta) n /
        acrossDist xi (X n ω) z ρo ρi) ^ s) P ∧
      (∫ ω, (crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (chiA - eta) n /
        acrossDist xi (X n ω) z ρo ρi) ^ s ∂P) ≤ Mmom := by
  have hc : ∀ n, 0 < lowCrossingQuantile P X xi p₀ R n :=
    fun n => lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR n
  obtain ⟨CA, hCA, cA, hcA, tA, htA, htail⟩ := crossing_inverse_tail hd P hW X hX G F
    hsplit hbridge hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse z hρi hρ hA chiA eta
  exact inverse_moment_of_crossing_tail P
    (fun n => crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (chiA - eta) n)
    (fun n ω => acrossDist xi (X n ω) z ρo ρi)
    (fun n => crossingEnvelope_pos hc _ n)
    (fun n ω => acrossDist_pos hd (X n ω).continuous hρi hρ)
    (fun n => measurable_acrossDist (fun ω => (X n ω).continuous)
      (fun x => (ContinuousMap.measurable_eval x).comp (hX n)) _ _ _ _)
    hCA hcA htA htail hs

end PositiveQMetric

#print axioms PositiveQMetric.crossing_inverse_tail
#print axioms PositiveQMetric.crossing_inverse_moment
