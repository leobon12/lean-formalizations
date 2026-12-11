import PositiveQMetric.Assembly.Interfaces
import LQGMetric.Prob.Quantile

/-!
# I02: the sharp-to-pinned reference comparison (SV-02.12 at the reference geometry)

The statement of the predecessor consumed by `i02_holds`. It is now a theorem:
`PositiveQMetric.Interfaces.i02_referenceComparison` (`Interfaces/I02Reference.lean`), proved
from E-22's Lemma 2.7 transfer and the field error of `Interfaces/I02FieldError.lean`.
The sharp exponent itself is proved by `HigherDimLFPP.prop31`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Producing step **SV-02.12**, Lemma 2.7, (2.16), specialized to the
reference point geometry, the sharp model, `p = 1/2`, and `V₀ = 1`:

For a family with SV-02.11's fixed data, fixed `p∈(0,1)` and `V₀≥0`, there
is `C>0`, depending only on that data and `d,K,ρ,ξ,p,V₀`, such that for every
`n≥0`, deterministic `v` with `|v|≤V₀,n+v≥0`, and each family member,
`|log q_p(D_{n+v}^model(x,y;U))-log a_{2^{-n}}|≤C sqrt(n+1)`.

Here the family has the single member `(0,e₁;B₂(0))`. Both observables are
the actual open-cube internal distances. The bound retains all real base
cutoffs and bounded deterministic shifts. It assumes no exponent limit,
crossing exponent, bounded normalizer ratio, or positive-Q estimate.
Producer: E-22 with SV-02.7–10/F-0's sharp-to-pinned coupling; proved as
`Interfaces.i02_referenceComparison` (IF-02). -/
def I02ReferenceQuantileComparisonInput (p : Parameters) : Prop :=
  ∀ K : NoiseKernel p.d, ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex p.d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℝ≥0 → Space p.d → Ω → ℝ,
        (∀ t, IsSharpVersion P W K t (H t)) →
        ∀ (t : ℝ≥0) (v : ℝ) (_hv : |v| ≤ 1) (htv : 0 ≤ (t : ℝ) + v),
          |Real.log (LQGMetric.lowerQuantile
              (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
                (fun z => H ⟨(t : ℝ) + v, htv⟩ z ω)) (2⁻¹ : ℝ≥0∞)) -
            Real.log (a p (dyadicScale t))| ≤ C * Real.sqrt ((t : ℝ) + 1)

end PositiveQMetric.Interfaces
