import PositiveQMetric.S05.FieldLaws
import PositiveQMetric.S05.CenterBarrier
import PositiveQMetric.Prelim.E21LocalOscillation

/-!
# The fixed-enlargement cell oscillation for the actual sharp field (second prover)

Discharges `CellOscillationTailAllInput` (declared in `S05/Inputs.lean`; producing
steps SV-02.3–.6, Lemma 2.5 with a fixed enlargement, as used in Lemma 5.4,
paper text lines 1327–1331) for the actual sharp field of (2.1): any family of
continuous sharp versions `H k` (F-0's `IsSharpVersion`) on a white noise.

For every center `z`, every `m`, every `j < C₀` and every `u ≥ 0`,
`P[∃ x ∈ ball(z, Crad 2^-m), A + u < |H_(m+j)(x) - H_m(z)|] ≤ 2 exp(-u²/(2σ²))`,
with `A, σ` depending only on `K, d, Crad, C₀`. The route is the blueprint's
(SV-05.12): split `H_(m+j)(x) - H_m(z)` into

* the local spatial increment `H_(m+j)(x) - H_(m+j)(z)` over a box of radius
  `Crad 2^-m` at cutoff `2^-(m+j)`: E-21's proved
  `sharp_field_enlarged_oscillation_tail` (mean and variance scale
  `C(log(b/a)+1) = C(j log 2 + 1)`, uniformly in `m` and the center);
* the fixed-width band `H_(m+j)(z) - H_m(z) ~ N(0, j log 2)` at the center
  (F-0 band law `centerBandLaw_sharp`, Chernoff bound `gaussian_abs_tail`).

A shift of the mean absorbs the constant factor `6` of the two tails into the
input's prefactor `2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace PositiveQMetric

theorem B_rscale_eq_rpow (m : ℕ) : rscale m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [rscale, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- **`CellOscillationTailAllInput` for the actual sharp field.** -/
theorem cellOscillationTailAll_sharp {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Wn : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P Wn) (K : NoiseKernel d)
    (H : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P Wn K (k : ℝ≥0) (H k))
    (Kz : Set (Space d)) {Crad : ℝ} (hCrad : 0 < Crad) (C0 : ℕ) :
    CellOscillationTailAllInput P H Kz Crad C0 := by
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Cosc, hCosc, hosc⟩ := sharp_field_enlarged_oscillation_tail K.2 hCrad
  have hband := centerBandLaw_sharp hW K H hH
  set V₁ := Cosc * ((C0 : ℝ) * Real.log 2 + 1) with hV₁
  have hV₁0 : 0 < V₁ := by positivity
  set V := 4 * V₁ + 8 * (C0 : ℝ) * Real.log 2 with hV
  have hV0 : 0 < V := by positivity
  set u₀ := Real.sqrt (2 * V) with hu₀
  have hu₀0 : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hu₀sq : u₀ ^ 2 = 2 * V := Real.sq_sqrt (by positivity)
  refine ⟨V₁ + u₀, Real.sqrt (V / 2), by positivity, Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro m z _ j hj u hu
  have hσ : 2 * Real.sqrt (V / 2) ^ 2 = V := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [hσ]
  set s := u + u₀ with hs
  have hs0 : 0 ≤ s := by positivity
  -- the two cutoffs
  set a := (2 : ℝ) ^ (-(((m + j : ℕ)) : ℝ)) with ha
  set b := (2 : ℝ) ^ (-(m : ℝ)) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith)
  have hlog : Real.log (b / a) = j * Real.log 2 := by
    rw [Real.log_div hb0.ne' ha0.ne', ha, hb, Real.log_rpow (by norm_num),
      Real.log_rpow (by norm_num)]
    push_cast
    ring
  have hHa : HigherDimLFPP.IsBandVersion P Wn K.1 a 1 (H (m + j)) := by
    have h := hH (m + j)
    simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] at h
    exact h
  have hjC : (j : ℝ) ≤ C0 := by exact_mod_cast hj.le
  have hc₁ : Cosc * (Real.log (b / a) + 1) ≤ V₁ := by
    rw [hlog, hV₁]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hCosc.le
  -- the decomposition of the event
  set S₁ := {ω | ∃ x ∈ HigherDimLFPP.Osc.box z (Crad * b),
      ∃ w ∈ HigherDimLFPP.Osc.box z (Crad * b),
      Cosc * (Real.log (b / a) + 1) + s / 2 < |H (m + j) x ω - H (m + j) w ω|} with hS₁
  set S₂ := {ω | s / 2 ≤ |H (m + j) z ω - H m z ω|} with hS₂
  have hsub : {ω | ∃ x ∈ Metric.ball z (Crad * rscale m),
      V₁ + u₀ + u < |H (m + j) x ω - H m z ω|} ⊆ S₁ ∪ S₂ := by
    rintro ω ⟨x, hx, hlt⟩
    by_contra hno
    simp only [hS₁, hS₂, mem_union, mem_ofPred_eq, not_or, not_exists, not_and,
      not_lt, not_le] at hno
    obtain ⟨h1, h2⟩ := hno
    have hxbox : x ∈ HigherDimLFPP.Osc.box z (Crad * b) := by
      intro i
      have hi := PiLp.norm_apply_le (x - z) i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hi
      rw [Metric.mem_ball, dist_eq_norm, B_rscale_eq_rpow] at hx
      linarith
    have hzbox : z ∈ HigherDimLFPP.Osc.box z (Crad * b) := by
      intro i
      simp only [sub_self, abs_zero]
      positivity
    have e1 := h1 x hxbox z hzbox
    have e3 : |H (m + j) x ω - H m z ω| ≤
        |H (m + j) x ω - H (m + j) z ω| + |H (m + j) z ω - H m z ω| := by
      have := abs_sub_le (H (m + j) x ω) (H (m + j) z ω) (H m z ω)
      linarith
    linarith
  -- the spatial part
  have hP₁ : P.real S₁ ≤ 4 * Real.exp (-s ^ 2 / V) := by
    have h := hosc hW ha0 hab hb1 hHa z (t := s / 2) (by positivity)
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hc0 : 0 < Cosc * (Real.log (b / a) + 1) := by
      rw [hlog]; positivity
    have hcV : Cosc * (Real.log (b / a) + 1) ≤ V / 4 := by
      have : 0 ≤ 8 * (C0 : ℝ) * Real.log 2 := by positivity
      linarith
    rw [div_pow, neg_div, neg_div, neg_le_neg_iff, div_div]
    calc s ^ 2 / V = s ^ 2 / (2 ^ 2 * (V / 4)) := by ring_nf
      _ ≤ s ^ 2 / (2 ^ 2 * (Cosc * (Real.log (b / a) + 1))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  -- the band part at the center
  have hP₂ : P.real S₂ ≤ 2 * Real.exp (-s ^ 2 / V) := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have hempty : S₂ ⊆ ∅ := by
        intro ω hω
        simp only [hS₂, mem_ofPred_eq, Nat.add_zero, sub_self, abs_zero] at hω
        by_cases hs' : s = 0
        · simp only [hs, hu₀] at hs'
          have : 0 < u₀ := Real.sqrt_pos.mpr (by positivity)
          linarith
        · have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs')
          linarith
      rw [Set.subset_empty_iff.mp hempty, measureReal_empty]
      positivity
    · have hv : (0 : ℝ) < ((Real.toNNReal ((j : ℝ) * Real.log 2) : ℝ≥0) : ℝ) := by
        rw [Real.coe_toNNReal _ (by positivity)]
        have : (0 : ℝ) < j := by exact_mod_cast hj0
        positivity
      have h := gaussian_abs_tail (hband z m j) hv (u := s / 2) (by positivity)
      refine h.trans ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
      have hcV : 2 * ((j : ℝ) * Real.log 2) ≤ V / 4 := by
        have h8 : 8 * (j : ℝ) * Real.log 2 ≤ 8 * (C0 : ℝ) * Real.log 2 := by
          have := mul_le_mul_of_nonneg_right hjC hL0.le
          nlinarith
        linarith
      rw [div_pow, neg_div, neg_div, neg_le_neg_iff, div_div]
      calc s ^ 2 / V = s ^ 2 / (2 ^ 2 * (V / 4)) := by ring_nf
        _ ≤ s ^ 2 / (2 ^ 2 * (2 * ((j : ℝ) * Real.log 2))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  -- combine and absorb the constant `6`
  have hsq : u ^ 2 + 2 * V ≤ s ^ 2 := by
    rw [hs, ← hu₀sq]
    nlinarith
  have hexp : Real.exp (-s ^ 2 / V) ≤ Real.exp (-u ^ 2 / V) * Real.exp (-2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [div_add' _ _ _ hV0.ne', div_le_div_iff_of_pos_right hV0]
    linarith
  have he2 : 6 * Real.exp (-2) ≤ 2 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  calc P.real {ω | ∃ x ∈ Metric.ball z (Crad * rscale m),
        V₁ + u₀ + u < |H (m + j) x ω - H m z ω|}
      ≤ P.real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ P.real S₁ + P.real S₂ := measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-s ^ 2 / V) + 2 * Real.exp (-s ^ 2 / V) := add_le_add hP₁ hP₂
    _ = 6 * Real.exp (-s ^ 2 / V) := by ring
    _ ≤ 6 * (Real.exp (-u ^ 2 / V) * Real.exp (-2)) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (6 * Real.exp (-2)) * Real.exp (-u ^ 2 / V) := by ring
    _ ≤ 2 * Real.exp (-u ^ 2 / V) :=
        mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le

/-- **`CellOscillationTailInput` for the actual sharp field**, for every
predetermined mesh and the Euclidean target cells `ball(z, Crad 2^-m)`
(through the first prover's `cellOscillationTail_of_all`). -/
theorem cellOscillationTail_sharp {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Wn : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P Wn) (K : NoiseKernel d)
    (H : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P Wn K (k : ℝ≥0) (H k))
    {Crad : ℝ} (hCrad : 0 < Crad) (C0 : ℕ) (mesh : ℕ → Finset (Space d)) :
    CellOscillationTailInput P H mesh (fun m z => Metric.ball z (Crad * rscale m)) C0 :=
  cellOscillationTail_of_all (cellOscillationTailAll_sharp hW K H hH univ hCrad C0) mesh
    (fun _ _ _ => mem_univ _)

end PositiveQMetric

#print axioms PositiveQMetric.cellOscillationTailAll_sharp
#print axioms PositiveQMetric.cellOscillationTail_sharp
