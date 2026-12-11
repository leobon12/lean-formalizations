import PositiveQMetric.S18.B_25
import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S18.OptimalConstants

/-!
# Proposition 13.31 from the landed SV-18 producers (backward prover assembly)

Paper text lines 4388–4512; corrected blueprint SV-18.13 and SV-18.23–SV-18.25.
This file only composes checked theorems:

* SV-18.13 (forward prover, `OptimalConstants`): `exists_optimal_comparison_constants`
  gives `0 < c* ≤ C` and the simultaneous comparison from Corollary 13.9;
* SV-18.5 (forward prover, `CappedDensity`): `capped_density_of_buffered`, applied
  to the upper pair `(D,E)` with `C₀ = C` and to the reverse pair `(E,D)` with
  `C₀ = 1/c*`;
* SV-18.6 (forward prover, `CappedToBuffered`): `capped_to_buffered` for `(E,D)`;
* SV-18.23–SV-18.25 (this prover): `s18_scalar_unique_of_predecessors`.

The remaining hypotheses are the named inputs of other parts or of SV-18 steps
not yet produced (the SV-18.2/SV-18.13 buffered extraction, and the SV-18.3–22
conclusions bundled in `S18SuppressionPredecessors`). The common raw unit is the
center-zero restriction `fun R ω => s R 0 ω` of the forward prover's unit.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Reverse comparison: `c D ≤ E` with `c > 0` gives `D ≤ c⁻¹ E`, including
infinite distances. -/
theorem s18_reverse_comparison {X : Type*} {c : ℝ} (hc : 0 < c) (D E : ExtMetric X)
    (h : ∀ x y, ENNReal.ofReal c * D (x, y) ≤ E (x, y)) (x y : X) :
    D (x, y) ≤ ENNReal.ofReal c⁻¹ * E (x, y) := by
  have hone : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one]
  calc D (x, y) = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * D (x, y)) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal c⁻¹ * E (x, y) := by gcongr; exact h x y

open HigherDimLQGMetric in
/-- Proposition 13.31 (scalar uniqueness with the same-event Weyl extension)
with SV-18.5, SV-18.6 and SV-18.13 discharged by the forward prover's
theorems. The optimal constants are the literal `optLower`/`optUpper` of the
deterministic all-pair comparisons; Corollary 13.9 enters only as one
two-sided deterministic comparison `hlow`, `hup`. -/
theorem s18_prop_13_31_of_section_inputs {d : ℕ} (hd : 2 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (ι β L : Type*)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d)) (ξ : ℝ)
    {c₀ C₀ aUp AUp pUp aRev ARev pRev : ℝ}
    -- Corollary 13.9 (one deterministic two-sided comparison) and non-degeneracy
    (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    -- SV-18.2/SV-18.13: positive-probability buffered extraction (not yet produced)
    (hoptUp : S18OptimalBufferedWitnessInput P D E (fun R ω => s R 0 ω) (optUpper P D E))
    (hoptRev : S18OptimalBufferedWitnessInput P E D (fun R ω => s R 0 ω)
      (optLower P D E)⁻¹)
    -- inputs of the SV-18.5 producer (Lemma 2.9 labels, Lemma 13.14 spans)
    (hlabelUp : S18LocalLabelConcentrationInput P D E s (optUpper P D E) aUp AUp pUp)
    (hspanUp : S18SpanEnvelopeInput P D s AUp)
    (hlabelRev : S18LocalLabelConcentrationInput P E D s (optLower P D E)⁻¹ aRev ARev pRev)
    (hspanRev : S18SpanEnvelopeInput P E s ARev)
    -- inputs of the SV-18.6 producer (§13 consequence 4, Lemma 13.13)
    (hcrossRev : S18MiddleCrossingQuantileInput P E s)
    (hoccRev : S18ParentOccupationInput P E s)
    -- SV-18.3–SV-18.22 conclusions consumed by SV-18.23, at each inner threshold
    (hpred : ∀ b₂ : ℝ, (optUpper P D E)⁻¹ < b₂ → (optLower P D E)⁻¹ / 2 ≤ b₂ →
      b₂ < (optLower P D E)⁻¹ →
      S18SuppressionPredecessors ι β L P h D E (fun R ω => s R 0 ω)
        (optUpper P D E) AUp pUp ARev pRev b₂)
    -- Definition 1.1(iii) / simultaneous weighted identities
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  obtain ⟨hcpos, hcC, hboth, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup hnd
  have hbounds : S18OptimalComparisonBoundsInput P D E (optLower P D E) (optUpper P D E) :=
    ⟨hcpos, hcC, hboth⟩
  have hCpos : 0 < optUpper P D E := hcpos.trans_le hcC
  have hupper : ∀ᵐ ω ∂P, ∀ x y,
      E ω (x, y) ≤ ENNReal.ofReal (optUpper P D E) * D ω (x, y) :=
    hboth.mono fun ω hω x y => (hω x y).2
  have hreverse : ∀ᵐ ω ∂P, ∀ x y,
      D ω (x, y) ≤ ENNReal.ofReal (optLower P D E)⁻¹ * E ω (x, y) :=
    hboth.mono fun ω hω x y =>
      s18_reverse_comparison hcpos (D ω) (E ω) (fun x y => (hω x y).1) x y
  have hdensityUp := capped_density_of_buffered P D E s hCpos haUp
    (haUp.trans_le haAUp) haAUp hs hupper hlabelUp hspanUp
  have hdensityRev := capped_density_of_buffered P E D s (inv_pos.mpr hcpos) haRev
    (haRev.trans_le haARev) haARev hs hreverse hlabelRev hspanRev
  have hbufferRev := capped_to_buffered (C₀ := (optLower P D E)⁻¹) P E D s
    (haRev.trans_le haARev) hpRev hcrossRev hoccRev
  exact s18_scalar_unique_of_predecessors hd P h hh ι β L D E (fun R ω => s R 0 ω)
    Df Ef ξ hbounds haUp haAUp hpUp haRev haARev hpRev hoptUp hoptRev
    hdensityUp hdensityRev hbufferRev hpred hDweyl hEweyl

end PositiveQMetric

#print axioms PositiveQMetric.s18_reverse_comparison
#print axioms PositiveQMetric.s18_prop_13_31_of_section_inputs
