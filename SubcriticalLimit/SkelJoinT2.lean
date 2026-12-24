import SubcriticalLimit.SkelJoinT1
import SubcriticalLimit.SkelT2
import SubcriticalLimit.Cn1Mod

/-!
# Theorem B from Theorem A and `StB07`

`subcritical_limit_of : StA16 d → StB07 d → (the type of subcritical_limit)`. Theorem B itself is `Proofs.subcritical_limit`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ContMetric)
open scoped ENNReal

namespace SubcriticalLimit.Skel

variable {d : ℕ}

/-- **Theorem B from `StA16` and `StB07`**: the type of `subcritical_limit`. -/
theorem subcritical_limit_of (hd : 3 ≤ d) (h16 : ∀ [NeZero d], StA16 d) (h07 : StB07 d) :
    ∃ (Dhat : ℝ → Distribution d → ContMetric d) (ε : ℝ → ℝ), IsModification d Dhat ∧ (∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), 0 < ε θ ∧ ε θ < zetaC d) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, HasSubcriticalLimit ε fun ζ => Dhat ζ (h ω) := by
  obtain ⟨D, hD⟩ := ST.exists_isMedianMetric hd (right_mem_Ioc.2 (ST.zetaC_pos (d := d) (by omega)))
  obtain ⟨Dhat, h1, h2⟩ := Cn1.N4_of_ae hd hD (ae_contMetric hd h16 hD.strong)
  obtain ⟨ε, h3, h4⟩ := h07 Dhat h1 h2
  refine ⟨Dhat, ε, h1, h3, fun P _ h hh => ?_⟩
  filter_upwards [ae_field_of_law hd (h2.and h4) P h hh] with ω hω
  exact ⟨hω.1, hω.2.1, hω.2.2⟩

end SubcriticalLimit.Skel
