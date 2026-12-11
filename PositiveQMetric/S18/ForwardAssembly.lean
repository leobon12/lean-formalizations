import PositiveQMetric.S18.BufferedExtraction
import PositiveQMetric.S18.B_25

/-!
# SV-18.13 → SV-18.25: assembly of the forward results with the backward prover

Proposition 13.31, paper text lines 4392–4512. This file feeds the forward
results of this packet into the backward prover's conditional providers
(`B_24.lean`, `B_25.lean`, read-only):

* SV-18.13 `exists_optimal_comparison_constants` for both orders gives
  `C = optUpper D E`, `C' = optUpper E D`, `c* = C'⁻¹`, `0 < c* ≤ C`, and
  `S18OptimalComparisonBoundsInput` (`optimal_bounds_input`);
* SV-18.2 `optimal_buffered_witness` gives both `S18OptimalBufferedWitnessInput`s;
* SV-18.5 `capped_density_of_buffered` gives both `S18UniformCappedDensityInput`s;
* SV-18.6 `capped_to_buffered` gives the reverse `S18CappedToBufferedInput`.

`s18_forward_scalar_unique` is then Proposition 13.31's scalar identity on
all pairs and under every continuous perturbation, conditional on the
other-part inputs listed in `Inputs.lean`, Corollary 13.9 (one deterministic
two-sided comparison), Definition 1.1(iii) (simultaneous Weyl scaling) — and
on the SV-18.23 fixed-threshold suppression `hsuppression`, the one remaining
SV-18-internal conclusion (the backward prover's `s18_fixed_threshold_suppression`
derives it from the SV-18.14–SV-18.22 counting inputs, which are not yet
proved here).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- Reversing an upper comparison. -/
theorem lowerConst_swap_of_upperConst {P : Measure Ω} {D E : Ω → ExtMetric X} {K : ℝ}
    (hK : 0 < K) (h : UpperConst P D E K) : LowerConst P E D K⁻¹ := by
  refine ⟨inv_nonneg.mpr hK.le, ?_⟩
  filter_upwards [h.2] with ω hω x y
  calc ENNReal.ofReal K⁻¹ * E ω (x, y) ≤ ENNReal.ofReal K⁻¹ * (ENNReal.ofReal K * D ω (x, y)) :=
        mul_le_mul' le_rfl (hω x y)
    _ = D ω (x, y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le), inv_mul_cancel₀ hK.ne',
          ENNReal.ofReal_one, one_mul]

/-- Reversing a lower comparison. -/
theorem upperConst_swap_of_lowerConst {P : Measure Ω} {D E : Ω → ExtMetric X} {k : ℝ}
    (hk : 0 < k) (h : LowerConst P D E k) : UpperConst P E D k⁻¹ := by
  refine ⟨inv_nonneg.mpr hk.le, ?_⟩
  filter_upwards [h.2] with ω hω x y
  calc D ω (x, y) = ENNReal.ofReal k⁻¹ * (ENNReal.ofReal k * D ω (x, y)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal k⁻¹ * E ω (x, y) := mul_le_mul' le_rfl (hω x y)

/-- Non-degeneracy transfers along a two-sided comparison. -/
theorem nondeg_swap {P : Measure Ω} {D E : Ω → ExtMetric X} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞) :
    ¬ ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) = 0 ∨ E ω (x, y) = ∞ := by
  intro hE
  apply hnd
  filter_upwards [hE, hlow.2, hup.2] with ω hω h1 h2 x y
  rcases hω x y with h | h
  · left
    have := h1 x y
    rw [h] at this
    exact (mul_eq_zero.mp (le_zero_iff.mp this)).resolve_left (by simpa using hc₀)
  · right
    have := h2 x y
    rw [h, top_le_iff] at this
    exact (ENNReal.mul_eq_top.mp this).elim (fun h' => h'.2) (fun h' => absurd h'.1
      ENNReal.ofReal_ne_top)

/-- The optimal constants of the two orders: `C'⁻¹ ≤ C`, and the bounds input
of the backward prover with `c* = C'⁻¹`. -/
theorem optimal_bounds_input {P : Measure Ω} {D E : Ω → ExtMetric X} {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞) :
    0 < optUpper P E D ∧
    S18OptimalComparisonBoundsInput P D E (optUpper P E D)⁻¹ (optUpper P D E) ∧
    (∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal (optUpper P D E) * D ω (x, y)) ∧
    (∀ᵐ ω ∂P, ∀ x y, D ω (x, y) ≤ ENNReal.ofReal (optUpper P E D) * E ω (x, y)) := by
  have hC₀ : 0 < C₀ := by
    have := lower_le_upper_of_nondeg hnd hlow hup
    linarith
  obtain ⟨hcpos, hcC, hDE, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup hnd
  obtain ⟨hcpos', hcC', hED, -, -⟩ := exists_optimal_comparison_constants (inv_pos.mpr hC₀)
    (lowerConst_swap_of_upperConst hC₀ hup) (upperConst_swap_of_lowerConst hc₀ hlow)
    (nondeg_swap hc₀ hlow hup hnd)
  set C := optUpper P D E
  set C' := optUpper P E D
  have hC'pos : 0 < C' := lt_of_lt_of_le hcpos' hcC'
  have hCpos : 0 < C := lt_of_lt_of_le hcpos hcC
  have hupDE : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y) :=
    hDE.mono fun ω h x y => (h x y).2
  have hupED : ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) ≤ ENNReal.ofReal C' * E ω (x, y) :=
    hED.mono fun ω h x y => (h x y).2
  have hlowc : LowerConst P D E C'⁻¹ :=
    lowerConst_swap_of_upperConst hC'pos ⟨hC'pos.le, hupED⟩
  have hcle : C'⁻¹ ≤ C := lower_le_upper_of_nondeg hnd hlowc ⟨hCpos.le, hupDE⟩
  refine ⟨hC'pos, ⟨inv_pos.mpr hC'pos, hcle, ?_⟩, hupDE, hupED⟩
  filter_upwards [hlowc.2, hupDE] with ω h1 h2 x y
  exact ⟨h1 x y, h2 x y⟩

/-- Proposition 13.31 (scalar identity on all pairs and under every continuous
perturbation), assembled from SV-18.2/.5/.6/.13 of this packet and the backward
prover's SV-18.24/.25. Conditional on the other-part inputs and on the SV-18.23
suppression `hsuppression`. -/
theorem s18_forward_scalar_unique {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d)) (ξ : ℝ)
    (hs0 : ∀ r z ω, 0 ≤ s r z ω) (hspos : ∀ R z ω, 0 < R → 0 < s R z ω)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hgeoD : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (D ω))
    (hgeoE : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (E ω))
    (htransDE : S18BufferedTranslationInput P D E s)
    (htransED : S18BufferedTranslationInput P E D s)
    {aUp AUp pUp aRev ARev pRev : ℝ}
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hlabelUp : S18LocalLabelConcentrationInput P D E s (optUpper P D E) aUp AUp pUp)
    (hspanUp : S18SpanEnvelopeInput P D s AUp)
    (hlabelRev : S18LocalLabelConcentrationInput P E D s (optUpper P E D) aRev ARev pRev)
    (hspanRev : S18SpanEnvelopeInput P E s ARev)
    (hcrossRev : S18MiddleCrossingQuantileInput P E s)
    (hoccRev : S18ParentOccupationInput P E s)
    (hsuppression : ∀ b₂ : ℝ, (optUpper P D E)⁻¹ < b₂ →
      ((optUpper P E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((optUpper P E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput P D E (fun R ω => s R 0 ω) (optUpper P D E)
        AUp pUp ARev pRev b₂)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  obtain ⟨hC'pos, hbounds, hupDE, hupED⟩ := optimal_bounds_input hc₀ hlow hup hnd
  have hCpos : 0 < optUpper P D E :=
    lt_of_lt_of_le (inv_pos.mpr hC'pos) hbounds.2.1
  have hoptUp := optimal_buffered_witness P D E s hspos hgeoD htransDE
  have hoptRev : S18OptimalBufferedWitnessInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ := by
    rw [inv_inv]; exact optimal_buffered_witness P E D s hspos hgeoE htransED
  have hdenUp := capped_density_of_buffered P D E s hCpos haUp (lt_of_lt_of_le haUp haAUp)
    haAUp hs0 hupDE hlabelUp hspanUp
  have hdenRev : S18UniformCappedDensityInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ aRev ARev pRev := by
    rw [inv_inv]
    exact capped_density_of_buffered P E D s hC'pos haRev (lt_of_lt_of_le haRev haARev)
      haARev hs0 hupED hlabelRev hspanRev
  have hbufRev : S18CappedToBufferedInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ ARev pRev :=
    capped_to_buffered P E D s (lt_of_lt_of_le haRev haARev) hpRev hcrossRev hoccRev
  exact s18_scalar_unique_of_density_and_suppression P D E (fun R ω => s R 0 ω) Df Ef ξ
    hbounds haUp haAUp hpUp haRev haARev hpRev hoptUp hoptRev hdenUp hdenRev hbufRev
    hsuppression hDweyl hEweyl

/-- Monotonicity of the extraction input in its threshold bound. -/
theorem optimalBufferedWitnessInput_mono {d : ℕ} {P : Measure Ω}
    {D E : Ω → ExtMetric (Space d)} {s : ℝ → Ω → ℝ} {C₁ C₂ : ℝ} (hle : C₁ ≤ C₂)
    (h : S18OptimalBufferedWitnessInput P D E s C₂) :
    S18OptimalBufferedWitnessInput P D E s C₁ :=
  fun v hv hvC => h v hv (lt_of_lt_of_le hvC hle)

/-- `1/c* ≤ optUpper E D`: every upper constant of the reverse order is the
inverse of a lower constant of the forward order. -/
theorem inv_optLower_le_optUpper_swap {P : Measure Ω} {D E : Ω → ExtMetric X} {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞) :
    (optLower P D E)⁻¹ ≤ optUpper P E D := by
  obtain ⟨hcpos, -, -, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup hnd
  have hbddA : BddAbove {k | LowerConst P D E k} :=
    ⟨C₀, fun k hk => lower_le_upper_of_nondeg hnd hk hup⟩
  have hneB : ({K | UpperConst P E D K} : Set ℝ).Nonempty :=
    ⟨c₀⁻¹, upperConst_swap_of_lowerConst hc₀ hlow⟩
  apply le_csInf hneB
  intro K hK
  have hKpos : 0 < K := by
    rcases lt_or_eq_of_le hK.1 with h | h
    · exact h
    · exfalso
      apply hnd
      filter_upwards [hK.2] with ω hω x y
      left
      have := hω x y
      rw [← h, ENNReal.ofReal_zero, zero_mul] at this
      exact le_zero_iff.mp this
  have hlowK : LowerConst P D E K⁻¹ := lowerConst_swap_of_upperConst hKpos hK
  have hle : K⁻¹ ≤ optLower P D E := le_csSup hbddA hlowK
  calc (optLower P D E)⁻¹ ≤ (K⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hKpos) hle
    _ = K := inv_inv K

/-- SV-18.2 for the reverse order at the threshold `1/c*` used by
PR-SV-18-B's assembly (`hoptRev` of `s18_prop_13_31_of_section_inputs`). -/
theorem optimal_buffered_witness_rev {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (hspos : ∀ R z ω, 0 < R → 0 < s R z ω)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hgeoE : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (E ω))
    (htransED : S18BufferedTranslationInput P E D s) :
    S18OptimalBufferedWitnessInput P E D (fun R ω => s R 0 ω) (optLower P D E)⁻¹ :=
  optimalBufferedWitnessInput_mono (inv_optLower_le_optUpper_swap hc₀ hlow hup hnd)
    (optimal_buffered_witness P E D s hspos hgeoE htransED)

end PositiveQMetric

#print axioms PositiveQMetric.optimal_bounds_input
#print axioms PositiveQMetric.s18_forward_scalar_unique
#print axioms PositiveQMetric.inv_optLower_le_optUpper_swap
#print axioms PositiveQMetric.optimal_buffered_witness_rev
