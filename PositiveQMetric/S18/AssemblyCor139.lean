import PositiveQMetric.Interfaces.I11Close4

/-!
# Corollary 13.9 for a canonical pair from IF-11's density inputs

`s18_cor139_of_density`: the comparison constants and non-degeneracy that the record's consumers
take (`LowerConst`, `UpperConst`, `¬ (D ∈ {0, ∞} a.s.)`) from Lemma 2.9's mixed-success density
in both orders (`I11DensityInput`, IF-11's per-pair input), Theorem 11.1's estimates
(`UniformEstimates`) and XFER-1's bundle. Composition of IF-11's landed theorems
`i11_denseSplit_of_density` (SV-14.2 for canonical rules), `i11_profileDense_of_split`
(SV-14.18), `i11_pointFiniteness_of_xfer` (Corollary 12.12) and `i11_comparison` (SV-14.19).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **Corollary 13.9 for a canonical pair** from IF-11's per-pair density inputs. -/
theorem s18_cor139_of_density (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {cD cE : ℝ → ℝ}
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hdDE : I11DensityInput p D E cD cE) (hdED : I11DensityInput p E D cE cD) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀ ∧
      UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀ ∧
      ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤ := by
  have hDE := i11_profileDense_of_split H hD hDpre hE hEpre
    (i11_denseSplit_of_density H est hD hE hdDE)
  have hED := i11_profileDense_of_split H hE hEpre hD hDpre
    (i11_denseSplit_of_density H est hE hD hdED)
  obtain ⟨C, hC, hlow, hup, hnd⟩ := i11_comparison hcD hcE hDE hED
    (i11_pointFiniteness_of_xfer H hD) (i11_pointFiniteness_of_xfer H hE)
  exact ⟨C⁻¹, C, inv_pos.mpr hC, hlow, hup, hnd⟩

end PositiveQMetric

#print axioms PositiveQMetric.s18_cor139_of_density
