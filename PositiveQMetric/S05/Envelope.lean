import PositiveQMetric.S07.LogRates
import PositiveQMetric.S07.Ratios

/-!
# The minimum crossing envelope

SV-05.2, equations (5.2)–(5.3) and the first half of Lemma 5.1,
paper text lines 1189–1211 (PDF pp. 22–23). We reuse the literal
`crossingEnvelope` already defined in `S07.Envelopes`; its second argument
here is `chi - eta`. Only its elementary finite-minimum lemmas are used.
These are deterministic theorems for positive sequences, to be specialized
to the low crossing quantiles using Proposition 4.4.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace PositiveQMetric

/-- The prefix maximum used in the minimizer-depth proof; the zeroth term
is included, so no estimate at zero is obtained by dividing by zero. -/
def prefixAbs (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' (by simp) (fun i => |e i|)

theorem abs_le_prefixAbs (e : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    |e i| ≤ prefixAbs e n := by
  exact Finset.le_sup' (s := Finset.range (n + 1)) (fun j => |e j|)
    (Finset.mem_range.mpr (by omega))

theorem prefixAbs_nonneg (e : ℕ → ℝ) (n : ℕ) : 0 ≤ prefixAbs e n :=
  (abs_nonneg (e 0)).trans (abs_le_prefixAbs e (Nat.zero_le n))

/-- The maximum of all prefix errors is still sublinear, including an
arbitrary finite initial segment. -/
theorem prefixAbs_div_tendsto_zero {e : ℕ → ℝ}
    (he : Tendsto (fun n : ℕ => e n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => prefixAbs e n / n) atTop (𝓝 0) := by
  have habs : Tendsto (fun n : ℕ => |e n| / n) atTop (𝓝 0) := by
    simpa only [abs_div, Nat.abs_cast, abs_zero] using he.abs
  apply div_tendsto_of_affine_bounds
  intro ε hε
  obtain ⟨H, hH, hbound⟩ := affine_upper_of_div_tendsto habs hε
  refine ⟨H, hH, fun n => ⟨?_, ?_⟩⟩
  · have := prefixAbs_nonneg e n
    have := mul_nonneg hε.le (Nat.cast_nonneg n)
    simp only [zero_sub] at *
    linarith
  · apply Finset.sup'_le
    intro i hi
    have hin : (i : ℝ) ≤ n := Nat.cast_le.mpr (by simpa using hi)
    have := hbound i
    simp only [zero_add] at *
    nlinarith

/-- Equation (5.3), with the positive denominator checked explicitly. -/
theorem lowerEnvelope_ratio {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (chi eta : ℝ) {k n : ℕ} (hk : k ≤ n) :
    Real.exp ((chi - eta) * k * Real.log 2) ≤
      crossingEnvelope c (chi - eta) (n - k) / crossingEnvelope c (chi - eta) n := by
  have h := crossingEnvelope_lower_ratio hc (chi - eta) (n - k) k
  rw [Nat.sub_add_cancel hk] at h
  simpa only [pow2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_comm (Real.log 2)] using h

/-- The exact minimizer inequality in Lemma 5.1, valid for every minimizing
index, including ties and index zero. -/
theorem crossingEnvelope_minimizer_error {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (chi eta : ℝ) {j n : ℕ} (hj : j ≤ n)
    (hmin : crossingEnvelope c (chi - eta) n =
      c j * pow2 (-(chi - eta) * (n - j : ℕ))) :
    eta * ((n : ℝ) - j) ≤
      (Real.log (c n) / Real.log 2 + chi * n) -
        (Real.log (c j) / Real.log 2 + chi * j) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have h := Real.log_le_log (crossingEnvelope_pos hc (chi - eta) n)
    (crossingEnvelope_le c (chi - eta) n)
  rw [hmin, Real.log_mul (hc j).ne' (pow2_pos _).ne', log_pow2,
    Nat.cast_sub hj] at h
  apply (mul_le_mul_iff_left₀ hlog2).mp
  field_simp
  nlinarith

/-- Uniform quantitative bound on the depth gap of every minimizer. -/
theorem crossingEnvelope_minimizer_gap_le {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (chi : ℝ) {eta : ℝ} (heta : 0 < eta) {j n : ℕ} (hj : j ≤ n)
    (hmin : crossingEnvelope c (chi - eta) n =
      c j * pow2 (-(chi - eta) * (n - j : ℕ))) :
    (n : ℝ) - j ≤
      2 * prefixAbs (fun i => Real.log (c i) / Real.log 2 + chi * i) n / eta := by
  have h := crossingEnvelope_minimizer_error hc chi eta hj hmin
  have h₁ := abs_le_prefixAbs (fun i => Real.log (c i) / Real.log 2 + chi * i)
    (le_refl n)
  have h₂ := abs_le_prefixAbs (fun i => Real.log (c i) / Real.log 2 + chi * i) hj
  rw [le_div_iff₀ heta]
  nlinarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

/-- Uniform little-o depth gap: the threshold is independent of the choice
of a minimizing index. This is stronger than a statement for one selected
minimizer sequence. -/
theorem crossingEnvelope_minimizers_near_end {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {chi eta : ℝ} (heta : 0 < eta)
    (hrate : Tendsto (fun n : ℕ => Real.log (c n) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 (-chi))) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, ∀ j ≤ n,
      crossingEnvelope c (chi - eta) n =
        c j * pow2 (-(chi - eta) * (n - j : ℕ)) →
      ((n : ℝ) - j) / n ≤ ε := by
  have he : Tendsto (fun i : ℕ =>
      (Real.log (c i) / Real.log 2 + chi * i) / i) atTop (𝓝 0) := by
    have h := hrate.add_const chi
    simp only [neg_add_cancel] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hp := (prefixAbs_div_tendsto_zero he).const_mul (2 / eta)
  simp only [mul_zero] at hp
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hp.eventually_lt_const hε)
  refine ⟨M, fun n hn j hj hmin => ?_⟩
  have hb := crossingEnvelope_minimizer_gap_le hc chi heta hj hmin
  have hd := div_le_div_of_nonneg_right hb (Nat.cast_nonneg n)
  apply hd.trans
  convert (hM n hn).le using 1 <;> ring

/-- Contacts are unbounded; this does not require a separate record-process
argument or a public choice of minimizing indices. -/
theorem crossingEnvelope_contacts_unbounded {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {chi eta : ℝ} (heta : 0 < eta)
    (hrate : Tendsto (fun n : ℕ => Real.log (c n) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 (-chi))) :
    ∀ K : ℕ, ∃ j : ℕ, K ≤ j ∧ crossingEnvelope c (chi - eta) j = c j := by
  obtain ⟨M, hM⟩ := crossingEnvelope_minimizers_near_end hc heta hrate (1 / 2) (by norm_num)
  intro K
  let n := max M (2 * K + 1)
  obtain ⟨j, hj, hmin⟩ := crossingEnvelope_attained c (chi - eta) n
  have hgap := hM n (le_max_left _ _) j hj hmin
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by dsimp [n]; omega)
  have hgap' := (div_le_iff₀ hn0).mp hgap
  refine ⟨j, ?_, minimizing_index_is_contact hj hmin⟩
  have hnK : 2 * K + 1 ≤ n := le_max_right _ _
  have hnKr : (2 : ℝ) * K + 1 ≤ n := by exact_mod_cast hnK
  have : (K : ℝ) ≤ j := by linarith
  exact_mod_cast this

/-- The base-two logarithmic exponent of the envelope is the exponent of
the quantiles, with arbitrary real `chi` and positive slack `eta`. -/
theorem lowerEnvelope_log_rate {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {chi eta : ℝ} (heta : 0 < eta)
    (hrate : Tendsto (fun n : ℕ => Real.log (c n) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 (-chi))) :
    Tendsto (fun n : ℕ => Real.log (crossingEnvelope c (chi - eta) n) /
      ((n : ℝ) * Real.log 2)) atTop (𝓝 (-chi)) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have h : Tendsto (fun n : ℕ => Real.log (c n) / n)
      atTop (𝓝 (-chi * Real.log 2)) := by
    convert hrate.mul_const (Real.log 2) using 1
    ext n
    field_simp
  have h' := (crossingEnvelope_log_rate hc heta h).div_const (Real.log 2)
  convert h' using 1
  · ext n
    ring
  · field_simp

end PositiveQMetric

#print axioms PositiveQMetric.prefixAbs_div_tendsto_zero
#print axioms PositiveQMetric.lowerEnvelope_ratio
#print axioms PositiveQMetric.crossingEnvelope_minimizer_error
#print axioms PositiveQMetric.crossingEnvelope_minimizers_near_end
#print axioms PositiveQMetric.crossingEnvelope_contacts_unbounded
#print axioms PositiveQMetric.lowerEnvelope_log_rate
