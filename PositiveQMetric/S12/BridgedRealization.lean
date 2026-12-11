import PositiveQMetric.S11.Realization
import PositiveQMetric.S12.Inputs
import PositiveQMetric.S12.IntrinsicPaths
import PositiveQMetric.S12.OriginalSpaceExtraction

/-!
# Bridges: the named §§12.1–12.4 inputs of PR-SV-12 from the landed SV-11 realization

PR-SV-12 stated the conclusions of §§12.1–12.4 (blueprint SV-11) that it consumes as
named `…Input` predicates in `S12/Inputs.lean`. PR-SV-11 has landed (commit e54312de3):
on one realization `ρ : S11.S11Realization d` of the enhanced coupling, with limit
`ρ.metric hd` (the literal boundary envelope (12.3)) and prelimit metrics `ρ.Dext n`,
every one of them is a proved theorem. This file restates each as the exact S12 predicate:

| S12 input | landed producer (`S11.S11Realization.…`) |
|---|---|
| `LengthMetricInput` | `metric_isLength` (SV-11.14) |
| `MetricBallsBoundedInput` | `bounded_balls` (SV-11.15) |
| `FiniteComponentCompleteInput` | `finiteComponent_complete` (SV-11.15) |
| `LocalIntrinsicRationalDensityInput` | `local_rational_density` (SV-11.16) |
| `BoundedPathGermAccessInput` | `germAccess` (SV-11.23, `3 ≤ d`) |
| `EpigraphConvergenceInput` | `lscTendsto` (SV-11.7, Prop. 12.3) |
| `CompactPathExtractionInput` | `compactPathExtractionInput_of_epigraph` (SV-12.18) from `lscTendsto` |
| `FinitePathRecoveryInput` | `pathRecovery` (SV-11.19, Lemma 12.8) |
| `BoundedCostConfinementInput` | `confine` (SV-11.12) |

Not covered by the realization: `FiniteRationalCubeCoordinateInput` (internal cube
coordinates are not retained in `S11Realization`; see the report).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

namespace S11.S11Realization

variable {d : ℕ} (ρ : S11Realization d)

/-- The limit metric `D` of a realization, in V-0's carrier. -/
abbrev limit (hd : 0 < d) : ExtMetric (Space d) := (ρ.metric hd).toExtMetric

theorem continuous_Dext_val (n : ℕ) : Continuous (ρ.Dext n).val :=
  continuous_contExtMetric_val _

theorem Dext_isLength (n : ℕ) : LengthMetricInput (ρ.Dext n) :=
  contExtMetric_isLength _ (ρ.isLength n)

theorem lengthMetricInput (hd : 0 < d) : LengthMetricInput (ρ.limit hd) :=
  ρ.metric_isLength hd

theorem metricBallsBoundedInput (hd : 0 < d) : MetricBallsBoundedInput (ρ.limit hd) :=
  fun x R hR => ρ.bounded_balls hd x R hR

theorem finiteComponentCompleteInput (hd : 0 < d) :
    FiniteComponentCompleteInput (ρ.limit hd) := by
  intro x
  have h := ρ.finiteComponent_complete hd x
  exact h

theorem localIntrinsicRationalDensityInput (hd : 0 < d) :
    LocalIntrinsicRationalDensityInput (ρ.limit hd) := by
  intro U hU x hxU hx η hη
  obtain ⟨q, hq, -, -, -, -, -, -, hint⟩ := ρ.local_rational_density hd hx hU hxU hη
  exact ⟨q, hq, hint⟩

theorem boundedPathGermAccessInput (hd : 3 ≤ d) :
    BoundedPathGermAccessInput (ρ.limit (by omega)) := by
  intro x hx U W hU hxU hW hxW T η hη
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hcl, hP⟩ := ρ.germAccess hd hx hU hxU hW hxW T hη
  refine ⟨r₁, r₂, hr₁, hr₁₂, hcl, fun P a b hcurve hfin hT hin hout => ?_⟩
  obtain ⟨t, ht, hPt⟩ := hin
  obtain ⟨t', ht', hPt'⟩ := hout
  obtain ⟨y, ⟨s, hs, rfl⟩, hy, -, -, -, hint⟩ :=
    hP P a b hcurve hfin hT ⟨P t, ⟨t, ht, rfl⟩, hPt⟩ ⟨P t', ⟨t', ht', rfl⟩, hPt'⟩
  exact ⟨s, hs, hy, hint⟩

theorem epigraphConvergenceInput (hd : 0 < d) :
    EpigraphConvergenceInput ρ.Dext (ρ.limit hd) :=
  ρ.lscTendsto hd

theorem compactPathExtractionInput (hd : 0 < d) :
    CompactPathExtractionInput ρ.Dext (ρ.limit hd) :=
  compactPathExtractionInput_of_epigraph (ρ.metric hd) ρ.Dext ρ.continuous_Dext_val
    (ρ.epigraphConvergenceInput hd)

theorem finitePathRecoveryInput (hd : 0 < d) :
    FinitePathRecoveryInput ρ.Dext (ρ.limit hd) := by
  intro P a b hP hfin O hO hPO
  obtain ⟨Pn, hall, hunif, hlen, ha, hb⟩ := ρ.pathRecovery hd P a b hP hfin O hO hPO
  exact ⟨Pn, fun n => ⟨(hall n).1, (hall n).2.2⟩, hunif, hlen, ha, hb⟩

theorem boundedCostConfinementInput : BoundedCostConfinementInput ρ.Dext := by
  intro K₀ hK₀ L
  obtain ⟨K, hK, hev⟩ := ρ.confine K₀ hK₀ (ENNReal.ofReal L) ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨K, hK, N, fun n hn P a b hP hPa hlen t ht => ?_⟩
  obtain ⟨γ, hγlen, -⟩ := exists_path_of_curve ht.1 (hP.2.mono (Icc_subset_Icc le_rfl ht.2))
  have hγL : pathLength γ ≤ ENNReal.ofReal L := by
    rw [hγlen]
    exact ((ρ.Dext n).len_subinterval_le P le_rfl ht.2).trans hlen
  have h := hN n hn (P a) (P t) γ hPa hγL 1
  simp only [Path.target] at h
  exact h

/-- (12.4) with finite limits for the realization, in the S12 form. -/
theorem rational_pairs (hd : 0 < d) (p q : Fin d → ℚ) :
    ρ.limit hd (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞ ∧
    Tendsto (fun n => ρ.Dext n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
      (𝓝 (ρ.limit hd (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))) :=
  ⟨((ρ.prop_12_3 hd).2.2.2.2 p q).2, ((ρ.prop_12_3 hd).2.2.2.2 p q).1⟩

end S11.S11Realization

end PositiveQMetric

#print axioms PositiveQMetric.S11.S11Realization.finiteComponentCompleteInput
#print axioms PositiveQMetric.S11.S11Realization.boundedPathGermAccessInput
#print axioms PositiveQMetric.S11.S11Realization.finitePathRecoveryInput
#print axioms PositiveQMetric.S11.S11Realization.boundedCostConfinementInput
#print axioms PositiveQMetric.S11.S11Realization.compactPathExtractionInput
