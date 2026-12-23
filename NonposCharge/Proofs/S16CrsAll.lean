import NonposCharge.Proofs.S16Crs
import NonposCharge.Proofs.S16Hig

/-!
# Lemma 16.8 (`lem:crosstail`): crossings at all scales

Part (c): Borel-Cantelli with (a) and (b), and the high values of Lemma 16.7.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem tendsto_quarter : Tendsto (fun i : ℕ => (i : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The probabilities in (c) are summable. -/
theorem summable_quarter {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Summable fun i : ℕ => Real.exp (-c * (a * (i : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / Real.log (a * (i : ℝ) ^ (1 / 4 : ℝ) + 2)) := by
  have h1 : Summable fun i : ℕ => Real.exp (-(c * a) * (i : ℝ) ^ (1 / 4 : ℝ)) := by
    refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1)) ?_
    have h2 := ((isLittleO_exp_neg_mul_rpow_atTop (mul_pos hc ha) (-8)).comp_tendsto tendsto_quarter).isBigO
    refine h2.congr_right fun i => ?_
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg i)]
    norm_num
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun i => ?_) (h1.mul_left (Real.exp (2 * c)))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set v := a * (i : ℝ) ^ (1 / 4 : ℝ) with hv
  have hv0 : 0 ≤ v := by positivity
  have hl : 0 < Real.log (v + 2) := Real.log_pos (by linarith)
  have hl2 : Real.log (v + 2) ≤ v + 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h3 : v - 2 ≤ v ^ 2 / Real.log (v + 2) := by
    rcases le_or_gt v 2 with h | h
    · exact (sub_nonpos.2 h).trans (by positivity)
    · rw [le_div_iff₀ hl]
      nlinarith [mul_le_mul_of_nonneg_left hl2 (sub_nonneg.2 h.le)]
  have h4 := mul_le_mul_of_nonneg_left h3 hc.le
  rw [neg_mul, neg_div, mul_div_assoc, neg_mul, mul_assoc c a, ← hv]
  linarith

section

variable [NeZero d] {K : NoiseKernel d}

/-- (c) along any sequence of radii with `r_i^{ξq} ≥ 1`. -/
theorem crossings_often (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hr1 : ∀ i, 1 ≤ r i ^ (ξ * charge K ξ))
    (hhigh : ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, (i : ℝ) ^ (1 / 4 : ℝ) ≤ sphereAvg (S.h ω) (r i) z) :
    ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, ENNReal.ofReal (Real.exp (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))) ≤ S.crossAt X (r i) z ω := by
  obtain ⟨c, C, hc, hC, htail⟩ := crossing_tail hd hξ hq hX
  let T : ℕ → Ω → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (r i ^ (-(ξ * charge K ξ)) * Real.exp (-ξ * sphereAvg (S.h ω) (r i) z)) * S.crossAt X (r i) z ω
  have hTm : ∀ i, Measurable (T i) := fun i => by
    have h1 : Measurable fun ω => sphereAvg (S.h ω) (r i) z := (measurable_sphereAvg_left (r i) z).comp (S.measurable_hp .sphere)
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (measurable_crossAt hX S (r i) z)
  have hprob : ∀ i : ℕ, P {ω | T i ω < ENNReal.ofReal (Real.exp (-(ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))))} ≤
      ENNReal.ofReal (C * Real.exp (-c * (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / Real.log (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ) + 2))) := fun i => by
    refine le_trans (le_of_eq ?_) (htail S _ (by positivity))
    have h1 := congrArg (fun μ : Measure ℝ≥0∞ => μ (Iio (ENNReal.ofReal (Real.exp (-(ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))))))) (crossing_law hd hX S (r i) z (hr i))
    beta_reduce at h1
    rwa [Measure.map_apply (hTm i) measurableSet_Iio, Measure.map_apply (measurable_crossAt hX S 1 0) measurableSet_Iio] at h1
  have hsum : ∑' i : ℕ, P {ω | T i ω < ENNReal.ofReal (Real.exp (-(ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))))} ≠ ∞ :=
    ne_top_of_le_ne_top ((summable_quarter (half_pos hξ) hc).mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hprob)
  filter_upwards [hhigh, ae_eventually_notMem hsum] with ω h1 h2
  refine (h1.and_eventually h2).mono fun i ⟨h3, h4⟩ => ?_
  have h5 : ENNReal.ofReal (Real.exp (-(ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ)))) ≤ T i ω := not_lt.1 h4
  set m := sphereAvg (S.h ω) (r i) z with hm
  have h6 : S.crossAt X (r i) z ω = ENNReal.ofReal (r i ^ (ξ * charge K ξ) * Real.exp (ξ * m)) * T i ω := by
    change _ = _ * (ENNReal.ofReal (r i ^ (-(ξ * charge K ξ)) * Real.exp (-ξ * m)) * S.crossAt X (r i) z ω)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos (hr i) _) (Real.exp_pos _)).le,
      show r i ^ (ξ * charge K ξ) * Real.exp (ξ * m) * (r i ^ (-(ξ * charge K ξ)) * Real.exp (-ξ * m)) =
        (r i ^ (ξ * charge K ξ) * r i ^ (-(ξ * charge K ξ))) * (Real.exp (ξ * m) * Real.exp (-ξ * m)) by ring,
      ← Real.rpow_add (hr i), ← Real.exp_add, add_neg_cancel, Real.rpow_zero, neg_mul, add_neg_cancel, Real.exp_zero, one_mul, ENNReal.ofReal_one, one_mul]
  rw [h6]
  refine le_trans ?_ (mul_le_mul_right h5 _)
  rw [← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos (hr i) _) (Real.exp_pos _)).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, ← Real.exp_add]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (hr1 i))
  exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h3 hξ.le])

end

/-- **Lemma 16.8** (`lem:crosstail`), crossings at all scales. -/
theorem crossings_all_scales [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | S.crossAt X 1 0 ω < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2)))) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      (∀ (r : ℝ) (z : Space d), 0 < r →
        P.map (fun ω => ENNReal.ofReal (r ^ (-(ξ * charge K ξ)) * Real.exp (-ξ * sphereAvg (S.h ω) r z)) * S.crossAt X r z ω) = P.map (S.crossAt X 1 0)) ∧
      (∀ z : Space d, ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop,
        ENNReal.ofReal (Real.exp (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))) ≤ S.crossAt X ((2 : ℝ) ^ (-(i : ℝ))) z ω) ∧
      (charge K ξ = 0 → ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop,
        ENNReal.ofReal (Real.exp (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))) ≤ S.crossAt X ((2 : ℝ) ^ i) 0 ω) := by
  refine ⟨?_, fun {Ω} _ {P} S => ⟨fun r z hr => crossing_law hd hX S r z hr, fun z => ?_, fun hq0 => ?_⟩⟩
  · obtain ⟨c, C, hc, hC, h⟩ := crossing_tail hd hξ hq hX
    exact ⟨c, C, hc, hC, fun S v hv => h S v hv⟩
  · refine crossings_often hd hξ hq hX S z (r := fun i => (2 : ℝ) ^ (-(i : ℝ))) (fun i => by positivity) (fun i => ?_) ((high_values hd S).2 z)
    rw [← Real.rpow_mul two_pos.le]
    exact Real.one_le_rpow one_le_two (mul_nonneg_of_nonpos_of_nonpos (by simp) (mul_nonpos_of_nonneg_of_nonpos hξ.le hq))
  · exact crossings_often hd hξ hq hX S 0 (r := fun i => (2 : ℝ) ^ i) (fun i => by positivity) (fun i => by simp [hq0]) (high_values hd S).1

end NonposCharge.Proofs
