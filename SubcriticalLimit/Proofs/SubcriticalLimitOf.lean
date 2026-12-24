import SubcriticalLimit.Proofs.CriticalTopology
import SubcriticalLimit.SkelJoinB06
import SubcriticalLimit.SkelJoinB07
import SubcriticalLimit.SkelJoinT2
import SubcriticalLimit.B01Main
import SubcriticalLimit.B03Main
import SubcriticalLimit.B04Main
import SubcriticalLimit.B02Main

/-!
# Theorem B from the continuity in the parameter

`subcritical_limit_of_B00`: Theorem B from the two statements `Skel.StB00a`, `Skel.StB00`: existence of the normalized strong metrics for all parameters, and their modification which is continuous in the parameter. `Bridge.lean` proves both.
-/

set_option autoImplicit false
open MeasureTheory Set
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsNormalizedLGF ContMetric)

namespace SubcriticalLimit.Proofs

theorem stB07_of {d : ℕ} [NeZero d] (hd : 3 ≤ d) (h0a : Skel.StB00a d) (h0 : Skel.StB00 d) : Skel.StB07 d :=
  have h4 : Skel.StB04 d := B04.main_of hd (B03.main_of hd (B02.main hd))
  Skel.join_B07 hd (A16.of_A06_A09 hd (A06.main hd) (A09.main hd)) (B01.of_B00 hd h0a h0) h4 (Skel.join_B06 hd h4)

theorem subcritical_limit_of_B00 {d : ℕ} [NeZero d] (hd : 3 ≤ d) (h0a : Skel.StB00a d) (h0 : Skel.StB00 d) :
    ∃ (Dhat : ℝ → Distribution d → ContMetric d) (ε : ℝ → ℝ), IsModification d Dhat ∧ (∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), 0 < ε θ ∧ ε θ < zetaC d) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, HasSubcriticalLimit ε fun ζ => Dhat ζ (h ω) :=
  Skel.subcritical_limit_of hd (A16.of_A06_A09 hd (A06.main hd) (A09.main hd)) (stB07_of hd h0a h0)

end SubcriticalLimit.Proofs
