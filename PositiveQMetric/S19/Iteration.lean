import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# SV-19.19: the deterministic geometric iteration

Lemma 13.37, paper p. 88, text lines 4657–4685. These are the scalar helpers
for its two conclusions. In particular the restoration constant
`1 + (1-q) H` and the collector-span constant are kept distinct.
Geometric shell contacts and actual connectors are not encoded as axioms here.
-/

noncomputable section
open Filter Topology Finset

namespace PositiveQMetric

/-- The finite telescoping inequality used in SV-19.19. -/
theorem s19_iterate_recurrence {q : ℝ} (hq : 0 ≤ q) (T B : ℕ → ℝ)
    (hrec : ∀ j, T j ≤ q * T (j + 1) + B j) (N : ℕ) :
    T 0 ≤ q ^ N * T N + ∑ j ∈ range N, q ^ j * B j := by
  induction N with
  | zero => simp
  | succ N ih =>
      calc
        T 0 ≤ q ^ N * T N + ∑ j ∈ range N, q ^ j * B j := ih
        _ ≤ q ^ N * (q * T (N + 1) + B N) +
            ∑ j ∈ range N, q ^ j * B j :=
          add_le_add (mul_le_mul_of_nonneg_left (hrec N) (pow_nonneg hq N)) le_rfl
        _ = q ^ (N + 1) * T (N + 1) +
            ∑ j ∈ range (N + 1), q ^ j * B j := by
          rw [sum_range_succ, pow_succ]
          ring

/-- A bounded nonnegative terminal collector mass vanishes after discounting. -/
theorem s19_discounted_terminal_tendsto_zero {q L : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) (hL : ∀ j, T j ≤ L) :
    Tendsto (fun N => q ^ N * T N) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => mul_nonneg (pow_nonneg hq N) (hT N))
    (fun N => mul_le_mul_of_nonneg_left (hL N) (pow_nonneg hq N))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const L

/-- The infinite telescoping inequality, with exactly the finite-mass
terminal condition from Lemma 13.37. -/
theorem s19_recurrence_le_tsum {q L : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (T B : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) (hL : ∀ j, T j ≤ L)
    (hrec : ∀ j, T j ≤ q * T (j + 1) + B j)
    (hB : Summable (fun j => q ^ j * B j)) :
    T 0 ≤ ∑' j, q ^ j * B j := by
  have ht := (s19_discounted_terminal_tendsto_zero hq hq1 T hT hL).add
    hB.hasSum.tendsto_sum_nat
  exact ge_of_tendsto (by simpa using ht)
    (Filter.Eventually.of_forall (s19_iterate_recurrence hq T B hrec))

/-- SV-19.19, scalar restoration argument. The hypotheses are the numerical
inequalities obtained from actual shell contacts, not an upstream source input. -/
theorem s19_exists_restoration_index
    {c ε s L : ℝ} (hc : 0 < c) (hε : 0 < ε) (hs : 0 < s)
    (T J arm cost H : ℕ → ℝ)
    (hT : ∀ j, 0 ≤ T j) (hL : ∀ j, T j ≤ L)
    (hJ : ∀ j, T j ≤ J j)
    (harm : ∀ j, arm j ≤ T (j + 1) - T j)
    (hcost : ∀ j, cost j ≤ ε * arm j + s * H j)
    (hH : Summable (fun j => (ε / (c + ε)) ^ j * H j)) :
    ∃ j, cost j ≤ c * J j +
      (1 + (1 - ε / (c + ε)) * ∑' i, (ε / (c + ε)) ^ i * H i) * s := by
  let q := ε / (c + ε)
  let total := ∑' i, q ^ i * H i
  let A := 1 + (1 - q) * total
  have hd : 0 < c + ε := add_pos hc hε
  have hq : 0 ≤ q := (div_pos hε hd).le
  have hq1 : q < 1 := (div_lt_one hd).mpr (by linarith)
  have hg := summable_geometric_of_lt_one hq hq1
  by_contra hbad
  push Not at hbad
  have hrec (j : ℕ) : T j ≤ q * T (j + 1) + s / (c + ε) * (H j - A) := by
    have hh := hbad j
    change c * J j + A * s < cost j at hh
    have ha := mul_le_mul_of_nonneg_left (harm j) hε.le
    have hj := mul_le_mul_of_nonneg_left (hJ j) hc.le
    have hraw : (c + ε) * T j ≤ ε * T (j + 1) + s * (H j - A) := by
      nlinarith [hcost j]
    have heq : q * T (j + 1) + s / (c + ε) * (H j - A) =
        (ε * T (j + 1) + s * (H j - A)) / (c + ε) := by dsimp [q]; ring
    rw [heq]
    apply (le_div_iff₀ hd).mpr
    nlinarith [hraw]
  have hB : Summable (fun j => q ^ j * (s / (c + ε) * (H j - A))) := by
    have heq : (fun j => q ^ j * (s / (c + ε) * (H j - A))) =
        (fun j => s / (c + ε) * (q ^ j * H j - q ^ j * A)) := by
      funext j
      ring
    rw [heq]
    exact (hH.sub (hg.mul_right A)).mul_left (s / (c + ε))
  have ht := s19_recurrence_le_tsum hq hq1 T
    (fun j => s / (c + ε) * (H j - A)) hT hL hrec hB
  have heq : (∑' j, q ^ j * (s / (c + ε) * (H j - A))) =
      s / (c + ε) * (total - A / (1 - q)) := by
    simp_rw [show ∀ j, q ^ j * (s / (c + ε) * (H j - A)) =
      (s / (c + ε)) * (q ^ j * H j - q ^ j * A) by intro j; ring]
    rw [tsum_mul_left, hH.tsum_sub (hg.mul_right A), tsum_mul_right,
      tsum_geometric_of_lt_one hq hq1]
    dsimp [total]
    ring
  rw [heq] at ht
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hA : total - A / (1 - q) = -(1 / (1 - q)) := by
    dsimp [A]
    field_simp
    ring
  rw [hA] at ht
  have hn : s / (c + ε) * -(1 / (1 - q)) < 0 :=
    mul_neg_of_pos_of_neg (div_pos hs hd) (neg_neg_of_pos (one_div_pos.mpr h1q))
  linarith [hT 0]

/-- SV-19.19, scalar no-shortcut bound. Here the threshold `b` is retained
through the iteration before using `b ≤ 1`. -/
theorem s19_collector_span_bound {q c ε s b L : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hs : 0 ≤ s) (hb : b ≤ 1)
    (T H : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) (hL : ∀ j, T j ≤ L)
    (hrec : ∀ j, T j ≤ b * s + q * T (j + 1) + s * H j / (c + ε))
    (hH : Summable (fun j => q ^ j * H j)) :
    T 0 ≤ (1 / (1 - q) + (∑' j, q ^ j * H j) / (c + ε)) * s := by
  have hg := summable_geometric_of_lt_one hq hq1
  have hB : Summable (fun j => q ^ j * (b * s + s * H j / (c + ε))) := by
    simp_rw [mul_add, show ∀ j, q ^ j * (s * H j / (c + ε)) =
      (q ^ j * H j) * (s / (c + ε)) by intro j; ring]
    exact (hg.mul_right (b * s)).add (hH.mul_right (s / (c + ε)))
  have ht := s19_recurrence_le_tsum hq hq1 T
    (fun j => b * s + s * H j / (c + ε)) hT hL
    (fun j => by have := hrec j; linarith) hB
  have heq : (∑' j, q ^ j * (b * s + s * H j / (c + ε))) =
      b * s / (1 - q) + (∑' j, q ^ j * H j) * (s / (c + ε)) := by
    simp_rw [mul_add, show ∀ j, q ^ j * (s * H j / (c + ε)) =
      (q ^ j * H j) * (s / (c + ε)) by intro j; ring]
    rw [(hg.mul_right _).tsum_add (hH.mul_right _), tsum_mul_right,
      tsum_mul_right, tsum_geometric_of_lt_one hq hq1]
    ring
  rw [heq] at ht
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have hdiv := div_le_div_of_nonneg_right hbs (sub_pos.mpr hq1).le
  calc
    T 0 ≤ b * s / (1 - q) + (∑' j, q ^ j * H j) * (s / (c + ε)) := ht
    _ ≤ s / (1 - q) + (∑' j, q ^ j * H j) * (s / (c + ε)) := by
      simpa using add_le_add hdiv (le_rfl :
        (∑' j, q ^ j * H j) * (s / (c + ε)) ≤ (∑' j, q ^ j * H j) * (s / (c + ε)))
    _ = _ := by ring

/-- SV-19.19: derive the collector cap directly from the shell estimate,
the two chronological inequalities, and absence of a sufficiently long
shortcut. The short-contact-interval case is explicitly retained. -/
theorem s19_collector_span_of_no_shortcut
    {c ε s b L : ℝ} (hc : 0 < c) (hε : 0 < ε) (hs : 0 ≤ s)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (T J arm cost H : ℕ → ℝ)
    (hT : ∀ j, 0 ≤ T j) (hL : ∀ j, T j ≤ L) (hHpos : ∀ j, 0 ≤ H j)
    (hJ : ∀ j, T j ≤ J j)
    (harm : ∀ j, arm j ≤ T (j + 1) - T j)
    (hcost : ∀ j, cost j ≤ ε * arm j + s * H j)
    (hno : ∀ j, b * s ≤ J j → c * J j ≤ cost j)
    (hH : Summable (fun j => (ε / (c + ε)) ^ j * H j)) :
    T 0 ≤ (1 / (1 - ε / (c + ε)) +
      (∑' j, (ε / (c + ε)) ^ j * H j) / (c + ε)) * s := by
  have hd : 0 < c + ε := add_pos hc hε
  have hq : 0 ≤ ε / (c + ε) := (div_pos hε hd).le
  have hq1 : ε / (c + ε) < 1 := (div_lt_one hd).mpr (by linarith)
  apply s19_collector_span_bound hq hq1 hs hb1 T H hT hL ?_ hH
  intro j
  by_cases hj : b * s ≤ J j
  · have ha := mul_le_mul_of_nonneg_left (harm j) hε.le
    have hct := mul_le_mul_of_nonneg_left (hJ j) hc.le
    have hraw : (c + ε) * T j ≤ ε * T (j + 1) + s * H j := by
      linarith [hno j hj, hcost j]
    have hh : T j ≤ ε / (c + ε) * T (j + 1) + s * H j / (c + ε) := by
      rw [show ε / (c + ε) * T (j + 1) + s * H j / (c + ε) =
        (ε * T (j + 1) + s * H j) / (c + ε) by ring]
      apply (le_div_iff₀ hd).mpr
      nlinarith [hraw]
    linarith [mul_nonneg hb.le hs]
  · have hshort := (hJ j).trans_lt (lt_of_not_ge hj)
    have hqt := mul_nonneg hq (hT (j + 1))
    have hhs := div_nonneg (mul_nonneg hs (hHpos j)) hd.le
    linarith

#print axioms s19_iterate_recurrence
#print axioms s19_discounted_terminal_tendsto_zero
#print axioms s19_recurrence_le_tsum
#print axioms s19_exists_restoration_index
#print axioms s19_collector_span_bound
#print axioms s19_collector_span_of_no_shortcut

end PositiveQMetric
