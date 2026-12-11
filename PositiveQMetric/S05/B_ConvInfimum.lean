import PositiveQMetric.S05.B_ConvShell
import PositiveQMetric.S05.B_CoarseInfimum

/-!
# The coarse half of `CoarseInfimumTailInput` for the convolution model (second prover)

`CoarseInfimumTailInput P X G V` (producing steps SV-02.1–.6, Lemmas 2.4–2.5, used at paper
text lines 1245–1250) has two clauses: the lower tail of `inf_V G_(ℓ,n)` (coarse field) and
of `inf_V X_n` (full cutoff field), with one constant `K`.

* `coarseInfimumTail_of_parts`: the two clauses may be proved with different constants;
  both clauses are monotone in `K`, so `max K₁ K₂` works.
* `convCoarse_infimum_tail`: the coarse clause for the F-0 convolution model
  `G_(ℓ,n) = H_ℓ * ρ_(2^-n)` (`convCoarse` of PR-SV-05's `FieldSplit`), from the SHARP
  infimum tail `sharp_infimum_lower_tail` on the `R_ρ`-enlarged ball (nonnegative unit-mass
  mollifier, `B_le_integral_mollifierTest_mul`) — as the blueprint says, "nonnegativity and
  unit mass of `ρ` bound its infimum by that of `H_ℓ` on a fixed expanded region".

The remaining `X_n` clause for the convolution field needs estimates of the convolution
field itself (E-21's open kernel bounds P1–P3); it is not proved here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- The coarse and full clauses of `CoarseInfimumTailInput` with separate constants. -/
theorem coarseInfimumTail_of_parts {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {X : ℕ → Ω → C(Space d, ℝ)} {G : ℕ → ℕ → Ω → C(Space d, ℝ)} {V : Set (Space d)}
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hG : ∀ ℓ n : ℕ, ℓ ≤ n → ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ V, G ℓ n ω x < -K₁ * ((ℓ : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * K₁ * ((ℓ : ℝ) + 1))))
    (hX : ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ V, X n ω x < -K₂ * ((n : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * K₂ * ((n : ℝ) + 1)))) :
    CoarseInfimumTailInput P X G V := by
  have hmono : ∀ {Ki : ℝ}, 0 < Ki → Ki ≤ max K₁ K₂ → ∀ (Y : Ω → C(Space d, ℝ)) (k : ℕ) (u : ℝ),
      0 ≤ u → P.real {ω | ∃ x ∈ V, Y ω x < -Ki * ((k : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * Ki * ((k : ℝ) + 1))) →
      P.real {ω | ∃ x ∈ V, Y ω x < -max K₁ K₂ * ((k : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * max K₁ K₂ * ((k : ℝ) + 1))) := by
    intro Ki hKi hle Y k u hu h
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine (measureReal_mono ?_).trans (h.trans ?_)
    · rintro ω ⟨x, hx, hlt⟩
      refine ⟨x, hx, lt_of_lt_of_le hlt ?_⟩
      have := mul_le_mul_of_nonneg_right hle hk1.le
      linarith
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
      have := mul_le_mul_of_nonneg_right hle hk1.le
      nlinarith
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, fun ℓ n hℓn u hu => ?_, fun n u hu => ?_⟩
  · exact hmono hK₁ (le_max_left _ _) (G ℓ n) ℓ u hu (hG ℓ n hℓn u hu)
  · exact hmono hK₂ (le_max_right _ _) (X n) n u hu (hX n u hu)

/-- **The coarse clause of `CoarseInfimumTailInput` for the convolution model.** -/
theorem convCoarse_infimum_tail {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) (Hk : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k))
    (V : Set (Space d)) (hV : Bornology.IsBounded V) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ ℓ n : ℕ, ℓ ≤ n → ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ V, convCoarse ρ Hk hH ℓ n ω x < -K₁ * ((ℓ : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * K₁ * ((ℓ : ℝ) + 1))) := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : Space d)
  obtain ⟨Rρ, hRρ0, hRρ⟩ := B_exists_support_radius ρ.1.hasCompactSupport
  set R' := max R 0 + Rρ with hR'
  have hR'0 : 0 ≤ R' := by positivity
  obtain ⟨Kc, hKc, htail⟩ := sharp_infimum_lower_tail K hR'0
  refine ⟨Kc, by linarith, fun ℓ n hℓn u hu => ?_⟩
  have hBV : HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-(ℓ : ℝ))) 1 (Hk ℓ) := by
    have h := hH ℓ
    simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] at h
    exact h
  have hscale : (dyadicScale (n : ℝ≥0)).1 ≤ 1 := dyadicScale_le_one _
  refine (measureReal_mono ?_).trans (htail hW ℓ hBV u hu)
  rintro ω ⟨y, hy, hlt⟩
  by_contra hno
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
  apply (lt_irrefl _ (lt_of_le_of_lt ?_ hlt))
  show -Kc * ((ℓ : ℝ) + 1) - u ≤ coarseMollification ρ (n : ℝ≥0) (coarseCont Hk hH ℓ ω) y
  rw [coarseMollification_eq_integral]
  refine B_le_integral_mollifierTest_mul ρ _ y ((hH ℓ).continuous ω) hRρ fun x hx => ?_
  have hxball : x ∈ closedBall (0 : Space d) (R' * 1) := by
    rw [mul_one, mem_closedBall, dist_zero_right]
    have hy' := hR hy
    rw [mem_closedBall, dist_zero_right] at hy'
    rw [mem_closedBall, dist_eq_norm] at hx
    have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      have := norm_add_le (x - y) y
      rwa [sub_add_cancel] at this
    have h2 : Rρ * (dyadicScale (n : ℝ≥0)).1 ≤ Rρ := by
      have := mul_le_mul_of_nonneg_left hscale hRρ0
      linarith
    rw [hR']
    linarith [le_max_left R 0]
  exact hno x hxball

end PositiveQMetric

#print axioms PositiveQMetric.coarseInfimumTail_of_parts
#print axioms PositiveQMetric.convCoarse_infimum_tail
