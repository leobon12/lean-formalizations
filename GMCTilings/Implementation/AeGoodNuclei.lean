import GMCTilings.Spec.Held

/-!
# Provider of the frozen theorem `ae_good_nuclei`

Implementation module of the theorem anchor `GMCTilings/Frozen/AeGoodNuclei.lean` (packet GST-FROZEN). It declares
`GMCTilings.ae_good_nuclei_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.ae_good_nuclei_proof` (`GMCTilings.Spec.Held`, GST-SPEC (GST-W4, GST-W5, GST-CONEMASS)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.ae_good_nuclei_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- A (GST-SA SA#03): T1 Lemma 1.U(b), i.e. Lemma 3.2 with `c = ε⁻¹`. For a Cox pair over the cone, almost surely the nuclei are good,
the root is the unique nucleus whose closed cell contains `0`, the walk law is the cylinder law from it, and `π(o)/ν_h(P̄_o) ∈ (0,∞)`.
So off a null event the walk kernels are the true walk laws. -/
theorem ae_good_nuclei_impl {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)} (hN : IsCoxGiven h N (poissonIntensity γ ε) P) :
    ∀ᵐ ω ∂P, (nuclei (N ω)).Countable ∧ (nuclei (N ω)).Nonempty ∧
      (∀ R : ℝ, (nuclei (N ω) ∩ Metric.ball 0 R).Finite) ∧
      (∀ v ∈ nuclei (N ω), Bornology.IsBounded (voronoiCell (nuclei (N ω)) v)) ∧
      (∀ v ∈ nuclei (N ω), voronoiPi (nuclei (N ω)) v ≠ 0 ∧ voronoiPi (nuclei (N ω)) v ≠ ⊤) ∧
      (∃! o, o ∈ nuclei (N ω) ∧ (0 : Euc d) ∈ voronoiCell (nuclei (N ω)) o) ∧
      IsWalkLaw (nuclei (N ω)) (rootNucleus (nuclei (N ω))) (walkTrajLaw (nuclei (N ω))) ∧
      rootRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) ≠ 0 ∧
      rootRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) ≠ ⊤ :=
  by apply GMCTilings.ae_good_nuclei_proof <;> assumption

end GMCTilings
