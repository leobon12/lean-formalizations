import PositiveQMetric.S21.WitnessTransport
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Sphere.Avg
import HigherDimLQGMetric.ScaleBin.Point
import PositiveQMetric.S21.Binning
import PositiveQMetric.S18.B2_15
import PositiveQMetric.S18.ContactMenus

/-!
# SV-21.9: the lower unit range of a finite label grid

Blueprint SV-21.9: "Gaussian unit maxima plus (13.2) give the lower unit bound"
(`ε^{B₀}/2 ≤ q`, `qS ≤ s_i`). For the canonical law and the actual unit
`s_r(z) = r^{ξQ} e^{ξ h_r(z)}` (`s21Unit`), every finite family `G` of labels
`(r, z)` with radii `r ∈ [ε², 1]` and centres `‖z‖ ≤ 4` (the macro constraint at
radius `1`) has, outside probability `#G · 2 e^{4 log 4 + 2K} ε^{2(a-2)}`,

  `s_r(z) ≥ r^{ξQ} ε^{ξa} s_1(0)`  for all `(r,z) ∈ G`,

i.e. `s_r(z)/S ≥ ε^{2ξQ + ξa}` with `S = s_1(0)`. The proof is a union bound of
the two-sided Chernoff bound (`ScaleBin.gaussian_abs_tail_le`) for the centred
Gaussian `h_r(z) - h_1(0)` (`IsWholeSpaceLGF.hasGaussianLaw_sphereAvg_sub`) with
the variance bound `log(1/r) + 2 log⁺‖z‖ + K` (`exists_variance_sphereAvg_sub_le`).
With a deterministic grid of `≤ A ε^{-2d} log ε⁻¹` labels and `a > d + 2` the
failure tends to `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **SV-21.9, lower unit range** (Gaussian union bound on a finite grid). -/
theorem s21_unit_lower_range (p : Parameters) :
    ∃ K : ℝ, ∀ {ε a : ℝ}, 0 < ε → ε < 1 → ∀ G : Finset (ℝ × Space p.d),
      (∀ q ∈ G, ε ^ 2 ≤ q.1 ∧ q.1 ≤ 1 ∧ ‖q.2‖ ≤ 4) →
      normLGFLaw p.d {h | ∃ q ∈ G, s21Unit p q.1 q.2 h <
          q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h} ≤
        ENNReal.ofReal (G.card *
          (2 * Real.exp (2 * (a - 2) * Real.log ε + 4 * Real.log 4 + 2 * K))) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨K, hK⟩ := exists_variance_sphereAvg_sub_le hd2
  refine ⟨K, fun {ε a} hε hε1 G hG => ?_⟩
  set μ := normLGFLaw p.d
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set A := -(a * Real.log ε) with hA
  set V := -2 * Real.log ε + 2 * Real.log 4 + K with hV
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- one label
  have hone : ∀ q ∈ G, μ {h | s21Unit p q.1 q.2 h <
      q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h} ≤
      ENNReal.ofReal (2 * Real.exp (2 * (a - 2) * Real.log ε + 4 * Real.log 4 + 2 * K)) := by
    intro q hq
    obtain ⟨hr1, hr2, hz⟩ := hG q hq
    have hr : 0 < q.1 := lt_of_lt_of_le (pow_pos hε 2) hr1
    set X : Distribution p.d → ℝ := fun h => sphereAvg h q.1 q.2 - sphereAvg h 1 0 with hXdef
    obtain ⟨hgauss, hmean⟩ := hnorm.1.hasGaussianLaw_sphereAvg_sub hd2 hr one_pos q.2 0
    have hvar : Var[X; μ] ≤ V := by
      have h := (hK hnorm.1 hr one_pos q.2 0).1 hr2
      have h1 : Real.log (1 / q.1) ≤ -2 * Real.log ε := by
        rw [one_div, Real.log_inv]
        have : Real.log (ε ^ 2) ≤ Real.log q.1 := Real.log_le_log (by positivity) hr1
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      have h2 : max 0 (Real.log (‖q.2 - 0‖ / 1)) ≤ Real.log 4 := by
        rw [sub_zero, div_one]
        refine max_le hlog4 ?_
        rcases (norm_nonneg q.2).eq_or_lt with h0 | h0
        · rw [← h0, Real.log_zero]; exact hlog4
        · exact Real.log_le_log h0 hz
      exact h.trans (by rw [hV]; linarith)
    have htail := ScaleBin.gaussian_abs_tail_le (P := μ) (X := X) hgauss hmean (A := A) hvar
    have hsub : {h | s21Unit p q.1 q.2 h <
        q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h} ⊆ {h | A ≤ |X h|} := by
      intro h hh
      simp only [mem_setOf_eq, s21Unit, abs_of_pos hr, abs_one, Real.one_rpow, one_mul] at hh
      have hrp : 0 < q.1 ^ (p.ξ.1 * Q p) := Real.rpow_pos_of_pos hr _
      have h1 : Real.exp (p.ξ.1 * sphereAvg h q.1 q.2) <
          ε ^ (p.ξ.1 * a) * Real.exp (p.ξ.1 * sphereAvg h 1 0) := by
        rw [mul_assoc] at hh
        exact lt_of_mul_lt_mul_left hh hrp.le
      rw [Real.rpow_def_of_pos hε, ← Real.exp_add, Real.exp_lt_exp] at h1
      have h2 : sphereAvg h q.1 q.2 - sphereAvg h 1 0 < a * Real.log ε := by
        have : p.ξ.1 * (sphereAvg h q.1 q.2 - sphereAvg h 1 0) < p.ξ.1 * (a * Real.log ε) := by
          nlinarith
        exact lt_of_mul_lt_mul_left this hξ.le
      show A ≤ |X h|
      have h3 : X h < a * Real.log ε := h2
      rw [hA]
      exact (by linarith : -(a * Real.log ε) ≤ -X h).trans (neg_le_abs _)
    calc μ {h | s21Unit p q.1 q.2 h < q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h}
        ≤ μ {h | A ≤ |X h|} := measure_mono hsub
      _ = ENNReal.ofReal (μ.real {h | A ≤ |X h|}) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * A + 2 * V)) := ENNReal.ofReal_le_ofReal htail
      _ = ENNReal.ofReal (2 * Real.exp (2 * (a - 2) * Real.log ε + 4 * Real.log 4 + 2 * K)) := by
          congr 2; rw [hA, hV]; ring
  -- union bound
  have hset : {h : Distribution p.d | ∃ q ∈ G, s21Unit p q.1 q.2 h <
      q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h} =
      ⋃ q ∈ G, {h | s21Unit p q.1 q.2 h <
        q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h} := by
    ext h; simp
  rw [hset]
  calc μ (⋃ q ∈ G, {h | s21Unit p q.1 q.2 h <
        q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h})
      ≤ ∑ q ∈ G, μ {h | s21Unit p q.1 q.2 h <
        q.1 ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 h} :=
        measure_biUnion_finset_le G _
    _ ≤ ∑ _q ∈ G, ENNReal.ofReal
          (2 * Real.exp (2 * (a - 2) * Real.log ε + 4 * Real.log 4 + 2 * K)) :=
        Finset.sum_le_sum hone
    _ = ENNReal.ofReal (G.card *
          (2 * Real.exp (2 * (a - 2) * Real.log ε + 4 * Real.log 4 + 2 * K))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- **SV-21.9, the visited bin**: labels with unit ratios in `[ε^{B₀}, ε^{θ₀}]`
and total unit mass `≥ T > 0` have a dyadic bin `q = 2^{-n}`,
`n < ⌊B₀ log₂ ε⁻¹⌋ + 2`, `ε^{B₀}/2 ≤ q ≤ ε^{θ₀}`, whose labels satisfy
`qS ≤ s_i ≤ 2qS` and `N q ≥ T / (2 S (⌊B₀ log₂ ε⁻¹⌋ + 2))`. -/
theorem s21_visited_bin {ι : Type*} (F : Finset ι) (sLoc : ι → ℝ) {S T ε B₀ θ₀ : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hε : 0 < ε) (hε1 : ε < 1) (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀)
    (hrange : ∀ i ∈ F, ε ^ B₀ * S ≤ sLoc i ∧ sLoc i ≤ ε ^ θ₀ * S)
    (hmass : T ≤ ∑ i ∈ F, sLoc i) :
    ∃ n ∈ Finset.range (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2),
      ε ^ B₀ / 2 ≤ (2 : ℝ)⁻¹ ^ n ∧ (2 : ℝ)⁻¹ ^ n ≤ ε ^ θ₀ ∧
      T / (2 * S * ((⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 : ℕ) : ℝ)) ≤
        ((F.filter (fun i => ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊ = n)).card : ℝ) * (2 : ℝ)⁻¹ ^ n ∧
      ∀ i ∈ F, ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊ = n →
        (2 : ℝ)⁻¹ ^ n * S ≤ sLoc i ∧ sLoc i ≤ 2 * (2 : ℝ)⁻¹ ^ n * S := by
  classical
  set N := ⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 with hN
  let bin : ι → ℕ := fun i => ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊
  have hdy (i : ι) (hi : i ∈ F) := s18b2_dyadic_index (x := sLoc i / S) hε hε1 hB₀
    ((le_div_iff₀ hS).mpr (hrange i hi).1) ((div_le_iff₀ hS).mpr (hrange i hi).2) hθ₀
  have hbin : ∀ i ∈ F, bin i ∈ Finset.range N := fun i hi =>
    Finset.mem_range.mpr (hdy i hi).2.2.1
  have hs : ∀ i ∈ F, sLoc i ≤ 2 * (2 : ℝ)⁻¹ ^ (bin i) * S := by
    intro i hi
    have h := (hdy i hi).2.1
    rwa [div_le_iff₀ hS] at h
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨n, hn, hineq⟩ := s21_bin_pigeonhole (Finset.range N) F bin hbin sLoc
    (fun n => (2 : ℝ)⁻¹ ^ n) hS hne hs hmass
  rw [Finset.card_range] at hineq
  have hpos : 0 < T / (2 * S * (N : ℝ)) := by
    have : (0 : ℝ) < N := by rw [hN]; positivity
    positivity
  obtain ⟨i, hi⟩ : (F.filter (fun i => bin i = n)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty, Nat.cast_zero, zero_mul] at hineq
    linarith
  obtain ⟨hiF, hin⟩ := Finset.mem_filter.mp hi
  have hdi := hdy i hiF
  rw [show ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊ = n from hin] at hdi
  refine ⟨n, hn, hdi.2.2.2.1, hdi.2.2.2.2, hineq, fun j hj hjn => ?_⟩
  have hdj := hdy j hj
  rw [show ⌈Real.logb 2 (sLoc j / S)⁻¹⌉₊ = n from hjn] at hdj
  exact ⟨by have := hdj.1; rwa [le_div_iff₀ hS] at this,
    by have := hdj.2.1; rwa [div_le_iff₀ hS] at this⟩

/-- **SV-21.9, the deterministic label universe of one radius class**: the grid of
mesh `64^j/4` in `{ρ ≤ 4}` (the macro constraint at radius `1`) has at most
`37^d ε^{-2d}` points for every window level `j ∈ Win(ε,1)` (`64^j ≥ ε²`). -/
theorem s21_label_universe_card {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {j : ℤ}
    (hj : j ∈ HigherDimLQGMetric.scaleWin ε 1) :
    ((gridIndex d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).card : ℝ) ≤ 37 ^ d * ε ^ (-(2 * (d : ℝ))) := by
  have hlow : ε ^ 2 ≤ (64 : ℝ) ^ j := by simpa using hj.1
  have hu : 0 < (64 : ℝ) ^ j / 4 := by positivity
  rw [gridIndex_card]
  have hN : (((⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1 : ℕ)) : ℝ) ≤ 4 / ((64 : ℝ) ^ j / 4) + 2 := by
    push_cast
    have := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu.le)
    linarith
  have hq : 4 / ((64 : ℝ) ^ j / 4) ≤ 16 / ε ^ 2 := by
    rw [div_le_div_iff₀ hu (by positivity)]
    nlinarith
  have hε2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have hbase : 2 * (((⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1 : ℕ)) : ℝ) + 1 ≤ 37 * (1 / ε ^ 2) := by
    have : 16 / ε ^ 2 = 16 * (1 / ε ^ 2) := by ring
    nlinarith
  have hpow : ε ^ (-(2 * (d : ℝ))) = (1 / ε ^ 2) ^ d := by
    calc ε ^ (-(2 * (d : ℝ))) = (ε ^ (2 * (d : ℝ)))⁻¹ := Real.rpow_neg hε.le _
      _ = ((ε ^ 2) ^ d)⁻¹ := by
          rw [show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            pow_mul]
      _ = (1 / ε ^ 2) ^ d := by rw [one_div, inv_pow]
  rw [hpow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase d

end PositiveQMetric

#print axioms PositiveQMetric.s21_unit_lower_range
#print axioms PositiveQMetric.s21_visited_bin
#print axioms PositiveQMetric.s21_label_universe_card
