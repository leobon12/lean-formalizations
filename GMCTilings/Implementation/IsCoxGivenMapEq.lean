import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `IsCoxGiven.map_eq`

Implementation module of the theorem anchor `GMCTilings/Frozen/IsCoxGivenMapEq.lean` (packet GST-FROZEN). It declares
`GMCTilings.IsCoxGiven.map_eq_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.IsCoxGiven.map_eq_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.IsCoxGiven.map_eq_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- E3 (GST-SA SA#07): `IsCoxGiven` pins down the joint law of `(h, N)` for a measurable σ-finite intensity kernel (T1 Def 1.K(c),
Remark 1.T(i)). For `poissonIntensity γ ε` the measurability of `I` comes from `measurable_gmc_spec`. -/
theorem IsCoxGiven.map_eq_impl {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {h : Ω → DistRd d} {h' : Ω' → DistRd d}
    {N : Ω → Config (Euc d)} {N' : Ω' → Config (Euc d)} {I : DistRd d → Measure (Euc d)}
    (hIm : Measurable I) (hIσ : ∀ f, SigmaFinite (I f)) (hh : Measurable h) (hh' : Measurable h')
    (hlaw : P.map h = P'.map h') (hN : IsCoxGiven h N I P) (hN' : IsCoxGiven h' N' I P') :
    P.map (fun ω => (h ω, N ω)) = P'.map (fun ω => (h' ω, N' ω)) :=
  by apply GMCTilings.IsCoxGiven.map_eq_proof <;> assumption

end GMCTilings
