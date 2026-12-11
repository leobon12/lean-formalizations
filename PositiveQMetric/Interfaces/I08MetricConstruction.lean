import PositiveQMetric.Interfaces.I08Separation
import PositiveQMetric.Interfaces.I08Triangle

/-!
# I08: coupled subsequential metric construction (Proposition 12.3)

§§12.1–12.2, Proposition 12.3, paper pp. 40–42, text lines 2186–2282.

Assembly of the four I08 modules:
* `I08Coupling` — SV-11.2 enhanced extraction (A.4/A.6) and restriction to the metric event;
* `I08Separation` — SV-11.7 separation, from I06's inverse crossing moments (no input);
* `I08Triangle` — SV-11.8 triangle inequality, from PR-SV-11's `S11.epiLimit_triangle` and
  `s11_annular_density_on_coupling`;
* `I08Inputs` — the two remaining named inputs: `I08FieldRealizationInput` (Lemma A.1) and
  `I08SuccessBitsInput` (Proposition 11.2 / Lemma 2.9 at the law level).

Zero diagonal and symmetry are closed under epigraph limits (`i08_self_symm_of_epiConverges`).
No strong covariance, field determination or finite-valued global metric is assumed or claimed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- **I08** under the architecture's standing positive-Q hypothesis, conditional only on the two
named unfinished source inputs of `I08Inputs`: Lemma A.1's field model with continuous test
pairings, and the law-level Proposition 11.2 / Lemma 2.9 success bits. The consumed I01/I06/I07
conclusions are exactly those in the interface; I01 and I06 are used directly (positivity of `a`,
inverse crossing moments), I07 is passed to the success-bit producer. -/
theorem i08_holds (p : Parameters) (hQ : 0 < Q p)
    (hmodel : I08FieldRealizationInput p) (hbits : I08SuccessBitsInput p) :
    MetricConstructionStatement p := by
  intro hnormal huniform hconnectors ε hε
  obtain ⟨φ, C, hφ, hC, htri⟩ :=
    i08_triangle p hQ hnormal huniform hconnectors hmodel hbits ε hε
  obtain ⟨D, hD⟩ := i08_metricCoupling_of_raw p (ε ∘ φ) C hC
    (i08_separation p hnormal huniform (ε ∘ φ) C hC) htri
  exact ⟨φ, D, hφ, hD⟩

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i08_separation
#print axioms PositiveQMetric.Interfaces.i08_triangle
#print axioms PositiveQMetric.Interfaces.i08_metricCoupling_of_raw
#print axioms PositiveQMetric.Interfaces.i08_holds
