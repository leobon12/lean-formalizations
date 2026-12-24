import ThickPoints.OdMain
import ThickPoints.OcMain
import ThickPoints.ObFinal

/-!
# E6 and E6b without hypotheses

E3a is `Ob.main_E3a`, E3b from E3a is `Oc.main_E3b`, E6 and E6b from E3b are in `OdMain`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositiveQMetric NonposCharge

namespace ThickPoints.Od

/-- E3b, without hypotheses. -/
theorem stE3b : RT3.StE3b := Oc.main_E3b Ob.main_E3a

/-- E6. -/
theorem main_E6 : RT3.StE6 := main_E6_of stE3b

/-- E6b. -/
theorem main_E6b : RT3.StE6b := main_E6b_of stE3b

/-- E6b with the word `RT4.GoodBands`. -/
theorem goodBands_RT4 {d : ℕ} [NeZero d] (K : NoiseKernel d) (a : ℝ) (hd : 3 ≤ d) (hSL : RT3.SlopeBelow K a)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hH : IsBandSequence P W K.1 H) : ∀ᵐ ω ∂P, RT4.GoodBands (fun n x => H n x ω) a :=
  goodBands_RT4_of stE3b K a hd hSL P W H hW hH

end ThickPoints.Od
