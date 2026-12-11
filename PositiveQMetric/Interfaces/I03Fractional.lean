import PositiveQMetric.Interfaces.I03Inputs
import PositiveQMetric.S04.CutoffQuantiles
import PositiveQMetric.S04.Similarity

/-!
# Fractional sharp cutoffs for annular crossings (I03)

SV-04.4, paper Lemma 4.2, display (4.7) (text lines 952–957), for the sharp
crossing of an arbitrary fixed cube annulus: for `0 ≤ u ≤ 1`, the fixed-level
log quantile at the real cutoff `n+u` differs from that at `n` by `O(√(n+1))`.

Route: compare the real cutoff `n+u` with the integer cutoff `n+1` (a band of
log-width at most `log 2`, whose compact supremum is `O(√(n+1))` by the
library's band supremum bound), then use PR-SV-04's proved integer short shift
`sharp_functional_quantile_short_shift` from `n+1` to `n`. The base `n+1` has
positive variance, so no degenerate depth-zero field enters the concentration.
This discharges the former named input `S04AnnularFractionalInput`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric.Interfaces

open Assembly

/-- The band between the real cutoff times `n+u` and `n+1` (`0 ≤ u ≤ 1`) has
compact supremum `O(√(n+1))` outside any fixed small probability. -/
theorem i03_fractional_band {d : ℕ} [NeZero d] (K : NoiseKernel d) (c : Space d)
    {R : ℝ} (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 → ∀ {Z : Space d → Ω → ℝ},
      IsBandVersion P W K.1 ((2 : ℝ) ^ (-((n : ℝ) + 1))) ((2 : ℝ) ^ (-((n : ℝ) + u))) Z →
      P {ω | ∃ z ∈ cbox c R, C * Real.sqrt ((n : ℝ) + 1) < |Z z ω|} ≤ ENNReal.ofReal δ := by
  obtain ⟨L, hL, htail⟩ := exists_bandSup_bounds (d := d) K.2
  obtain ⟨Kc, hKc, hsq⟩ := sqrt_one_add_log_dyadic_le d (c := 4 * R) (by positivity)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℝ := 2 * Real.sqrt (Real.log 2 / 2) + Osc.blockConst d L (Real.sqrt d) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8)
  have hB : 0 ≤ B := by
    have := Osc.blockConst_nonneg d (L := L) (Real.sqrt_nonneg (d : ℝ))
    positivity
  obtain ⟨D, hD, hsmall⟩ := HigherDimLFPP.Crude.exists_two_mul_exp_le (c := 2 * Real.log 2) (δ := δ)
    (by positivity) hδ
  refine ⟨B * Kc + D, by positivity, ?_⟩
  intro Ω _ P W hW n u hu0 hu1 Z hZ
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by simp
  have ha : 0 < (2 : ℝ) ^ (-((n : ℝ) + 1)) := by positivity
  have hab : (2 : ℝ) ^ (-((n : ℝ) + 1)) ≤ (2 : ℝ) ^ (-((n : ℝ) + u)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hratio : Real.log ((2 : ℝ) ^ (-((n : ℝ) + u)) / (2 : ℝ) ^ (-((n : ℝ) + 1))) ≤
      Real.log 2 := by
    rw [← Real.rpow_sub (by norm_num), Real.log_rpow (by norm_num)]
    nlinarith
  have h := (htail hW ha hab hZ hl2 hratio c hR).2.2.2 (u := D) hD.le
  have h2R : 2 * R / (2 : ℝ) ^ (-((n : ℝ) + 1)) = 4 * R * (2 : ℝ) ^ n := by
    rw [Real.rpow_neg (by norm_num), div_inv_eq_mul, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.rpow_natCast]
    ring
  rw [h2R] at h
  have hmean : SupB.supMean d L (Real.log 2) (d * Real.log (4 * R * (2 : ℝ) ^ n + 1)) ≤
      B * Kc * Real.sqrt ((n : ℝ) + 1) := by
    have hℓ : 0 ≤ (d : ℝ) * Real.log (4 * R * (2 : ℝ) ^ n + 1) :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by
        have : 0 ≤ 4 * R * (2 : ℝ) ^ n := by positivity
        linarith))
    have h1 := supMean_le_sqrt (d := d) hL.le hl2.le hℓ
    have h2 := hsq n
    calc SupB.supMean d L (Real.log 2) (d * Real.log (4 * R * (2 : ℝ) ^ n + 1))
        ≤ B * Real.sqrt (1 + d * Real.log (4 * R * (2 : ℝ) ^ n + 1)) := h1
      _ ≤ B * (Kc * Real.sqrt ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 hB
      _ = B * Kc * Real.sqrt ((n : ℝ) + 1) := by ring
  have hexp : ENNReal.ofReal (2 * Real.exp (-D ^ 2 / (2 * Real.log 2))) ≤ ENNReal.ofReal δ := by
    apply ENNReal.ofReal_le_ofReal
    have := hsmall D le_rfl 1 le_rfl
    simpa [neg_div] using this
  refine (measure_mono fun ω hω => ?_).trans (h.trans hexp)
  obtain ⟨z, hz, hz'⟩ := hω
  refine ⟨z, hz, ?_⟩
  have : D ≤ D * Real.sqrt ((n : ℝ) + 1) := le_mul_of_one_le_right hD.le hs1
  nlinarith

/-- SV-04.4, (4.7), for the sharp crossing of any fixed cube annulus
`B̄_R(c) \ B_r(c)`: the fixed-level log quantile moves by `O(√(n+1))` when the
cutoff time moves from `n` to any `n+u`, `0 ≤ u ≤ 1`. The constant is uniform
over all sharp models. -/
theorem i03_sharp_fractional_shift {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) (c : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℝ≥0 → Space d → Ω → ℝ, (∀ t, IsSharpVersion P W K t (H t)) →
      ∀ (n : ℕ) (u : ℝ≥0), u ≤ 1 →
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => acrossDist ξ (fun z => H ((n : ℝ≥0) + u) z ω) c R r)
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => acrossDist ξ (fun z => H (n : ℝ≥0) z ω) c R r)
          (ENNReal.ofReal q))| ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hR0 : 0 ≤ R := hr.le.trans hrR.le
  let Φ : (Space d → ℝ) → ℝ := fun φ => acrossDist ξ φ c R r
  have hΦ : IsSupLipschitzOn (cbox c R) |ξ| fun φ => Real.log (Φ φ) :=
    isSupLipschitzOn_log_acrossDist ξ c hrR
  have hLip : ∀ φ ψ : Space d → ℝ, Continuous φ → Continuous ψ → ∀ A : ℝ, 0 ≤ A →
      (∀ z ∈ cbox c R, |φ z - ψ z| ≤ A) → |Real.log (Φ φ) - Real.log (Φ ψ)| ≤ |ξ| * A := hΦ
  have hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ :=
    fun φ hφ => acrossDist_pos hd0 hφ hr.le hrR
  -- the integer short shift from `n+1` to `n` (PR-SV-04)
  obtain ⟨C₂, hC₂, hshift⟩ := sharp_functional_quantile_short_shift K (isCompact_cbox c R) hξ Φ
    hΦ hpos hq0 hq1
  -- the fractional band against `n+1`
  let ε := min q (1 - q) / 8
  have hε : 0 < ε := div_pos (lt_min hq0 (sub_pos.mpr hq1)) (by norm_num)
  have hεq : ε ≤ q / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεq' : ε ≤ (1 - q) / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨Cb, hCb, hband⟩ := i03_fractional_band K c hR0 hε
  let F := quantileConst (q / 2) + quantileConst ((1 + q) / 2) + 2 * quantileConst q
  have hF : 0 ≤ F := by
    dsimp [F]
    have := quantileConst_nonneg (q / 2)
    have := quantileConst_nonneg ((1 + q) / 2)
    have := quantileConst_nonneg q
    positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨ξ * Cb + ξ * Real.sqrt (Real.log 2) * F + 2 * C₂, by positivity, ?_⟩
  intro Ω _ P W hW H hH n u hu1
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- the two real times
  let t₁ : ℝ≥0 := (n : ℝ≥0) + 1
  let tu : ℝ≥0 := (n : ℝ≥0) + u
  have ht₁ : (t₁ : ℝ) = (n : ℝ) + 1 := by simp [t₁]
  have htu : (tu : ℝ) = (n : ℝ) + u := by simp [tu]
  have hvers : ∀ t : ℝ≥0, IsBandVersion P W K.1 ((2 : ℝ) ^ (-(t : ℝ))) 1 (H t) := hH
  have hv₁ : IsBandVersion P W K.1 ((2 : ℝ) ^ (-((n : ℝ) + 1))) 1 (H t₁) := by
    have := hvers t₁; rwa [ht₁] at this
  have hvu : IsBandVersion P W K.1 ((2 : ℝ) ^ (-((n : ℝ) + u))) 1 (H tu) := by
    have := hvers tu; rwa [htu] at this
  have hu0' : (0 : ℝ) ≤ u := u.2
  have hu1' : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
  have hab : (2 : ℝ) ^ (-((n : ℝ) + 1)) ≤ (2 : ℝ) ^ (-((n : ℝ) + u)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hb1 : (2 : ℝ) ^ (-((n : ℝ) + u)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hZ := SupB.sub_isBandVersion K.2 hW (by positivity) hab hb1 hv₁ hvu
  let bad := {ω | ∃ z ∈ cbox c R, Cb * Real.sqrt ((n : ℝ) + 1) <
    |H t₁ z ω - H tu z ω|}
  have hbad : P bad ≤ ENNReal.ofReal ε := hband hW n u hu0' hu1' hZ
  let M := ξ * (Cb * Real.sqrt ((n : ℝ) + 1))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hm : ∀ t : ℝ≥0, Measurable fun ω => Φ fun z => H t z ω := fun t =>
    measurable_of_logLipschitz_of_pos (hvers t) (isCompact_cbox c R) hLip hpos
  have hlogs : ∀ ω ∉ bad,
      |Real.log (Φ fun z => H tu z ω) - Real.log (Φ fun z => H t₁ z ω)| ≤ M := by
    intro ω hω
    have hh := hLip _ _ ((hvers tu).continuous ω) ((hvers t₁).continuous ω)
      (Cb * Real.sqrt ((n : ℝ) + 1)) (by positivity) (fun z hz => ?_)
    · simpa only [abs_of_pos hξ] using hh
    · rw [abs_sub_comm]
      exact le_of_not_gt fun h => hω ⟨z, hz, h⟩
  let σ := ξ * Real.sqrt (((n : ℝ) + 1) * Real.log 2)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσsq : σ ^ 2 = ξ ^ 2 * (((n : ℝ) + 1) * Real.log 2) := by
    dsimp [σ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hlogb : Real.log (1 / (2 : ℝ) ^ (-((n : ℝ) + 1))) = ((n : ℝ) + 1) * Real.log 2 := by
    rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
  have htail : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (Φ fun z => H t₁ z ω) -
      ∫ ω, Real.log (Φ fun z => H t₁ z ω) ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    intro t ht
    have hh := measure_abs_log_sub_ge_le_of_logLipschitz K.2 hW (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) hv₁
      (isCompact_cbox c R) ξ hLip ht
    have hden : 2 * ξ ^ 2 * (((n : ℝ) + 1) * Real.log 2) = 2 * σ ^ 2 := by
      rw [hσsq]; ring
    rw [hlogb, hden] at hh
    exact hh
  have he := e22_log_quantile_cutoff_transfer (hm tu).aemeasurable (hm t₁).aemeasurable
    (ae_of_all _ fun ω => hpos _ ((hvers tu).continuous ω))
    (ae_of_all _ fun ω => hpos _ ((hvers t₁).continuous ω))
    hbad hM
    (fun ω hω => ?_) (fun ω hω => ?_)
    (p := ENNReal.ofReal q) (lo := ENNReal.ofReal (q / 2))
    (hi := ENNReal.ofReal ((1 + q) / 2))
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
    (ENNReal.ofReal_pos.mpr (by positivity)) (ENNReal.ofReal_lt_one.mpr (by linarith))
    (ENNReal.ofReal_pos.mpr (by linarith)) (ENNReal.ofReal_lt_one.mpr (by linarith))
    (by rw [← ENNReal.ofReal_add hq0.le hε.le]; exact ENNReal.ofReal_le_ofReal (by linarith))
    (by rw [← ENNReal.ofReal_add (by positivity) hε.le];
        exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr (by linarith))
    hσ htail
  · -- assemble the two steps
    have hA : |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H tu z ω)
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H t₁ z ω)
          (ENNReal.ofReal q))| ≤ M + σ * F := by
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ q / 2 by positivity),
        ENNReal.toReal_ofReal (show 0 ≤ (1 + q) / 2 by linarith),
        ENNReal.toReal_ofReal hq0.le] using he
    have hB := hshift hW (fun k : ℕ => H (k : ℝ≥0)) (fun k => hH (k : ℝ≥0)) n (n + 1)
      (Nat.lt_succ_self n)
    have hcast : (((n + 1 : ℕ) : ℝ≥0)) = t₁ := by simp [t₁]
    simp only [hcast, Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at hB
    have hsqrt2 : Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hn1.le]
      push_cast
      nlinarith
    have hσle : σ * F ≤ ξ * Real.sqrt (Real.log 2) * F * Real.sqrt ((n : ℝ) + 1) := by
      dsimp [σ]
      rw [Real.sqrt_mul hn1.le]
      nlinarith [mul_nonneg (mul_nonneg hξ.le (Real.sqrt_nonneg (Real.log 2))) hF]
    have htri := abs_sub_le
      (Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H tu z ω)
        (ENNReal.ofReal q)))
      (Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H t₁ z ω)
        (ENNReal.ofReal q)))
      (Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H (n : ℝ≥0) z ω)
        (ENNReal.ofReal q)))
    change |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H tu z ω)
        (ENNReal.ofReal q)) -
      Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H (n : ℝ≥0) z ω)
        (ENNReal.ofReal q))| ≤ _
    refine htri.trans ?_
    have hM' : M = ξ * Cb * Real.sqrt ((n : ℝ) + 1) := by dsimp [M]; ring
    nlinarith [mul_le_mul_of_nonneg_left hsqrt2 hC₂.le]
  · have hh := (abs_le.mp (hlogs ω hω)).2
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_sub, Real.exp_log (hpos _ ((hvers tu).continuous ω)),
      Real.exp_log (hpos _ ((hvers t₁).continuous ω))] at he
    exact (div_le_iff₀ (hpos _ ((hvers t₁).continuous ω))).mp he
  · have hh := (abs_le.mp (hlogs ω hω)).1
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_sub, Real.exp_log (hpos _ ((hvers tu).continuous ω)),
      Real.exp_log (hpos _ ((hvers t₁).continuous ω))] at he
    exact (le_div_iff₀ (hpos _ ((hvers t₁).continuous ω))).mp he

/-- Discharge of the former named input: SV-04.4's fractional-cutoff estimate
for every fixed annulus and interior quantile of every sharp model. -/
theorem i03_fractional_holds (p : Parameters) : S04AnnularFractionalInput p := by
  intro Ω _ P W K H hW hH A q hq0 hq1
  have hqtop : q ≠ ∞ := (hq1.trans ENNReal.one_lt_top).ne
  have hr0 : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqtop
  have hr1 : q.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hqtop ENNReal.one_ne_top).mpr hq1
    simpa using this
  obtain ⟨C, hC, hshift⟩ := i03_sharp_fractional_shift p.dimension K p.ξ.2 A.center
    A.inner.2 A.lt hr0 hr1
  refine ⟨C, hC, fun n u hu => ?_⟩
  have h := hshift hW H hH n u hu
  rw [ENNReal.ofReal_toReal hqtop] at h
  exact h

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i03_sharp_fractional_shift
#print axioms PositiveQMetric.Interfaces.i03_fractional_holds
