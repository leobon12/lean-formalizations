import ThickPoints.StatementBDefs
import ThickPoints.StatementCheckField
import LBMHigherDim.Frozen.IsGMCOfCanonGMC
import LBMHigherDim.GMC.L1Phase.Inputs

/-!
# Checks: the chaos of Corollary 9.2 exists and is not zero

`exists_isChaos`: for every `d ≥ 2` and `0 < b < √(2d)`, on a probability space there are the field `h` and its chaos `M` of parameter `b`, and almost surely `M` charges every nonempty open set. So the hypotheses of Corollary 9.2 hold together, and "full mass" is not a statement about the measure `0`.
Everything is from the library `LBMHigherDim`.
-/

set_option autoImplicit false
open MeasureTheory Set
open PositiveQMetric

namespace ThickPoints.ST2

variable {d : ℕ}

theorem isChaos_canonGMC (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsNormalizedLGF h P) :
    IsChaos P b h (fun ω => LBMHigherDim.canonGMC b (h ω)) ∧ ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → 0 < LBMHigherDim.canonGMC b (h ω) U :=
  ⟨LBMHigherDim.isGMCOf_canonGMC hd hb hb' hh, LBMHigherDim.canonFullSupportInput_of_lt_sqrt hd hb.le hb' hh⟩

theorem exists_isChaos (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → Distribution d) (M : Ω → Measure (Space d)),
      IsLogField h P ∧ IsChaos P b h M ∧ ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → 0 < M ω U := by
  obtain ⟨Ω, _, P, _, h, hh⟩ := AlmostSureLFPP.ST.exists_isNormalizedLGF hd
  exact ⟨Ω, _, P, ‹_›, h, _, hh.1, isChaos_canonGMC hd hb hb' hh⟩

end ThickPoints.ST2
