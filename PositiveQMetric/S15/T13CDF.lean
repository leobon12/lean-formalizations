import PositiveQMetric.S15.T13CDFJoint
import PositiveQMetric.S15.BridgedCanonicalUpperTail

/-!
# T13-CDF: `CentreDenseFieldInput` in every dimension (the gap in Lemma 13.14's all-point step)

`CentreDenseFieldInput γ ξ` (PR-SV-15, `S15/BridgedCentreDense.lean`) is the dense comparison of the
chain centre's unit with the units at all sites of the cubical cell `‖z - x‖_∞ < γ ρ_{k+1}/4`. It was
proved for `d = 3` through annular covers and Lemma 2.3 (`centreDenseField_d3`); for `d ≥ 4` the
cell's spheres pass through the centre, the level events are not annular, and Lemma 2.3 (or any
restriction-σ-algebra decoupling, T21-R7's `t21r7_no_restriction_witness`) cannot give it.

It is proved here for **every** `d ≥ 2` and every `γ ≤ 1` (`t13cdf_centreDenseField_of_lgf`, and
`t13cdf_centreDenseField` for the field law `i11Law p`), by a Gaussian route that needs no
decoupling of σ-algebras:

* **joint tail** (`t13cdf_joint_tail`, Borell–TIS): for every nonempty set `S` of levels, the
  probability that all levels of `S` are bad at threshold `a ≥ M` is `≤ exp(-(a - M)² #S / (2V))`;
* **counting**: more than `n/128` bad levels among the first `n` give a set `S` of
  `m = ⌊n/128⌋ + 1` bad levels; a union bound over the `C(n, m) ≤ 2^n` sets with
  `(a - M)² = 256 V (B₀ + log 2)`, `B₀ = 2d log 64 + 1`, gives `≤ e^{-B₀ n}` (`Ku = e^{ξa}`, `Cu = 1`).

So the capped span envelope of IF-11's pair holds in every dimension from XFER-1, S21's sublevel
locality and the annulus-box core moments, with no further input
(`t13cdf_cappedSpanEnvelope_pair_of_xfer`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S15

open HigherDimLQGMetric

/-- More than `n/128` of the first `n` levels satisfying `p` contain a set of exactly
`⌊n/128⌋ + 1` of them. -/
theorem t13cdf_exists_subset {n : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (h : (1 / 128 : ℝ) * n < (((Finset.range n).filter p).card : ℝ)) :
    ∃ S ∈ (Finset.range n).powersetCard (n / 128 + 1), ∀ k ∈ S, p k := by
  have h1 : (n : ℝ) < 128 * ((Finset.range n).filter p).card := by linarith
  have h2 : n < 128 * ((Finset.range n).filter p).card := by exact_mod_cast h1
  have h3 : n / 128 + 1 ≤ ((Finset.range n).filter p).card := by omega
  obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq h3
  refine ⟨S, Finset.mem_powersetCard.2 ⟨hSF.trans (Finset.filter_subset _ _), hScard⟩,
    fun k hk => (Finset.mem_filter.1 (hSF hk)).2⟩

open Classical in
/-- **`CentreDenseFieldInput` for every whole-space LGF in every dimension `d ≥ 2`** (cell `γ ≤ 1`,
`ξ > 0`): Borell–TIS for sums of level suprema (`t13cdf_joint_tail`) and a union bound over sets of
`⌊n/128⌋ + 1` levels. -/
theorem t13cdf_centreDenseField_of_lgf {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) {γ ξ0 : ℝ} (hγ : γ ≤ 1)
    (hξ : 0 < ξ0) : CentreDenseFieldInput γ ξ0 P h := by
  obtain ⟨M, V, hM0, hV0, hjoint⟩ := t13cdf_joint_tail hd hh
  set B₀ : ℝ := 2 * d * Real.log 64 + 1 with hB₀
  set β : ℝ := B₀ + Real.log 2 with hβ
  have hl64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hβ0 : 0 ≤ β := by
    have : (0 : ℝ) ≤ 2 * d * Real.log 64 := by positivity
    linarith
  set a : ℝ := M + Real.sqrt (256 * V * β) with ha
  have hMa : M ≤ a := by linarith [Real.sqrt_nonneg (256 * V * β)]
  have hsq : (a - M) ^ 2 = 256 * V * β := by
    rw [ha, add_sub_cancel_left, Real.sq_sqrt (by positivity)]
  refine ⟨Real.exp (ξ0 * a), 1, Real.exp_pos _, zero_le_one, fun x ρ jtop hρ n => ?_⟩
  -- the scales of the chain in 2-adic form
  have hscale : ∀ k : ℕ, ρ (k + 1) / 4 = (2 : ℝ) ^ (6 * (jtop - ((k : ℤ) + 1))) := by
    intro k
    rw [hρ, zpow_mul]
    push_cast
    norm_num
  have hscale4 : ∀ k : ℕ, ρ (k + 1) = 4 * (2 : ℝ) ^ (6 * (jtop - ((k : ℤ) + 1))) := by
    intro k; rw [← hscale k]; ring
  set Bad : ℕ → Set Ω := fun k => {ω | ∃ z : Space d,
    cubicalRadius (z - x) < γ * (2 : ℝ) ^ (6 * (jtop - ((k : ℤ) + 1))) ∧
    a < sphereAvg (h ω) (4 * (2 : ℝ) ^ (6 * (jtop - ((k : ℤ) + 1)))) x -
      sphereAvg (h ω) ((2 : ℝ) ^ (6 * (jtop - ((k : ℤ) + 1)))) z} with hBad
  refine (measure_mono (t := ⋃ S ∈ (Finset.range n).powersetCard (n / 128 + 1),
    {ω | ∀ k ∈ S, ω ∈ Bad k}) ?_).trans ?_
  · intro ω hω
    obtain ⟨S, hS, hSp⟩ := t13cdf_exists_subset _ hω
    refine mem_iUnion₂.2 ⟨S, hS, fun k hk => ?_⟩
    obtain ⟨z, hz, hlt⟩ := hSp k hk
    refine ⟨z, by rw [← hscale k]; exact hz, ?_⟩
    rw [hscale k, hscale4 k, ← Real.exp_add, Real.exp_lt_exp] at hlt
    have h1 : ξ0 * a < ξ0 * (sphereAvg (h ω) (4 * (2 : ℝ) ^ (6 * (jtop - ((k : ℤ) + 1)))) x -
        sphereAvg (h ω) ((2 : ℝ) ^ (6 * (jtop - ((k : ℤ) + 1)))) z) := by
      rw [mul_sub]; linarith
    exact lt_of_mul_lt_mul_left h1 hξ.le
  · refine (measure_biUnion_finset_le _ _).trans ?_
    have hS : ∀ S ∈ (Finset.range n).powersetCard (n / 128 + 1),
        P {ω | ∀ k ∈ S, ω ∈ Bad k} ≤ ENNReal.ofReal (Real.exp (-(β * n))) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hSne : S.Nonempty := Finset.card_pos.1 (by rw [hS.2]; omega)
      refine (hjoint x jtop γ hγ S hSne a hMa).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [hS.2]
      have hm0 : (0 : ℝ) < ((n / 128 + 1 : ℕ) : ℝ) := by positivity
      have hmn : (n : ℝ) ≤ 128 * ((n / 128 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 128 * (n / 128 + 1))
      have e : ((a - M) * ((n / 128 + 1 : ℕ) : ℝ)) ^ 2 / (2 * (V * ((n / 128 + 1 : ℕ) : ℝ))) =
          128 * β * ((n / 128 + 1 : ℕ) : ℝ) := by
        rw [mul_pow, hsq]
        field_simp
        ring
      rw [neg_div, e]
      nlinarith
    calc ∑ S ∈ (Finset.range n).powersetCard (n / 128 + 1), P {ω | ∀ k ∈ S, ω ∈ Bad k}
        ≤ ∑ _S ∈ (Finset.range n).powersetCard (n / 128 + 1),
            ENNReal.ofReal (Real.exp (-(β * n))) := Finset.sum_le_sum hS
      _ = ENNReal.ofReal ((n.choose (n / 128 + 1) : ℝ) * Real.exp (-(β * n))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 * Real.exp (-B₀ * n)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hch : (n.choose (n / 128 + 1) : ℝ) ≤ Real.exp (n * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
            exact_mod_cast Nat.choose_le_two_pow n _
          calc (n.choose (n / 128 + 1) : ℝ) * Real.exp (-(β * n))
              ≤ Real.exp (n * Real.log 2) * Real.exp (-(β * n)) :=
                mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
            _ = 1 * Real.exp (-B₀ * n) := by
                rw [← Real.exp_add, one_mul, hβ]
                congr 1
                ring

/-- **`CentreDenseFieldInput` for the field law, every dimension** (`γ ≤ 1`): in particular for
every `d ≥ 4`, where the paper's proof of Lemma 13.14 omits it. -/
theorem t13cdf_centreDenseField {p : Assembly.Parameters} {γ : ℝ} (hγ : γ ≤ 1) :
    CentreDenseFieldInput γ p.ξ.1 (Interfaces.i11Law p) id := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  exact t13cdf_centreDenseField_of_lgf hd2 hh hγ p.ξ.2

/-- **The target of T13-CDF**: `CentreDenseFieldInput` for every `d ≥ 4`, with the cell `γ = 1`
(any `1/2 < γ ≤ 1` works, as `i11_cappedSpanEnvelope_pair_of_xfer_dense` consumes it). -/
theorem t13cdf_centreDenseField_d4 {p : Assembly.Parameters} (_hd4 : 4 ≤ p.d) {γ : ℝ}
    (_hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) :
    CentreDenseFieldInput γ p.ξ.1 (Interfaces.i11Law p) id :=
  t13cdf_centreDenseField hγ2

/-- **IF-11's pair in every dimension, with the bundle's own common profile, from XFER-1**: the
capped span envelopes of `D` and `E` from XFER-1, S21's sublevel locality and the annulus-box core
moments of each rule — `i11_cappedSpanEnvelope_pair_of_xfer_dense` with `CentreDenseFieldInput`
discharged (`γ = 1`), so the `d ≥ 4` gap of Lemma 13.14 is closed. -/
theorem t13cdf_cappedSpanEnvelope_pair_of_xfer {p : Assembly.Parameters}
    (H : Interfaces.XferS11Inputs p) {D E : Assembly.Rule p}
    (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    (hE : Assembly.Canonical p E) (hEpre : Assembly.PreStrong p E)
    {c : ℝ → ℝ} (hprof : Interfaces.I11RescalingProfile p E c)
    (hsubD : S21LocalSublevelInput p D) (hsubE : S21LocalSublevelInput p E)
    {κD κE : ℝ} (hκD : 0 < κD) (hκE : 0 < κE)
    (hmD : AnnulusCoreMomentsInput p.ξ.1 c κD (Interfaces.i11Law p) id (Interfaces.i11Metric D))
    (hmE : AnnulusCoreMomentsInput p.ξ.1 c κE (Interfaces.i11Law p) id (Interfaces.i11Metric E)) :
    ∃ AH₀ : ℝ, ∀ AUp ARev : ℝ, AH₀ ≤ AUp → AH₀ ≤ ARev →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
          (Interfaces.i11RawUnit p c) AUp ∧
        S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric E)
          (Interfaces.i11RawUnit p c) ARev :=
  i11_cappedSpanEnvelope_pair_of_xfer_dense (γ := 1) (by norm_num) le_rfl H hD hDpre hE hEpre
    hprof hsubD hsubE hκD hκE hmD hmE (t13cdf_centreDenseField le_rfl)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.t13cdf_abs_cov_le
#print axioms PositiveQMetric.S15.t13cdf_variance_sum_le
#print axioms PositiveQMetric.S15.t13cdf_level_sup
#print axioms PositiveQMetric.S15.t13cdf_isGaussianProcess_sum
#print axioms PositiveQMetric.S15.t13cdf_joint_tail
#print axioms PositiveQMetric.S15.t13cdf_centreDenseField_of_lgf
#print axioms PositiveQMetric.S15.t13cdf_centreDenseField
#print axioms PositiveQMetric.S15.t13cdf_centreDenseField_d4
#print axioms PositiveQMetric.S15.t13cdf_cappedSpanEnvelope_pair_of_xfer
