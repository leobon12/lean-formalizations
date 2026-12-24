import HigherDimLFPP.Field.SymmetryLaw
import HigherDimLFPP.Paths.Measurable

/-!
# L3a: scaling in law of the distance between two points
-/

set_option autoImplicit false
open MeasureTheory Set


namespace ThickPoints.Lc
open HigherDimLFPP

variable {d : ℕ}

/-- The distance from `u` to `v` in `V₀` for `x ↦ H(z + r x)`, `H` a band `(a, b)`, has the law of the one for a band `(a/r, b/r)`. -/
theorem measure_lt_scaled_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W : WN d → Ω → ℝ} {W' : WN d → Ω' → ℝ} {κ : Rd d → ℝ} {a b r : ℝ} {H : Rd d → Ω → ℝ} {H' : Rd d → Ω' → ℝ}
    (hH : IsBandVersion P W κ a b H) (hH' : IsBandVersion P' W' κ (a / r) (b / r) H') (hW : IsWhiteNoise P W)
    (hW' : IsWhiteNoise P' W') (hκ : IsLFPPKernel κ) (z : Rd d) (hr : 0 < r) (ha : 0 < a) {V₀ : Set (Rd d)} (hV : IsOpen V₀)
    (ξ : ℝ) (u v : Rd d) (c : ℝ) :
    P {ω | c < lfppDistOn ξ (fun x => H (z + r • x) ω) V₀ u v} = P' {ω | c < lfppDistOn ξ (fun x => H' x ω) V₀ u v} := by
  have hlaw : P.map (fun ω => lfppDistOn ξ (fun x => H (z + r • x) ω) V₀ u v) = P'.map fun ω => lfppDistOn ξ (fun x => H' x ω) V₀ u v :=
    hH.map_comp_sim_eq_of_measurable (G := fun f => lfppDistOn ξ f V₀ u v) hH' hW hW' hκ (LinearIsometryEquiv.refl ℝ (Rd d)) z hr ha
      (measurable_lfppDistOn_continuousMap hV ξ u v)
  have hm : Measurable fun ω => lfppDistOn ξ (fun x => H (z + r • x) ω) V₀ u v :=
    measurable_lfppDistOn (fun ω => (hH.continuous ω).comp (continuous_const.add (continuous_id.const_smul r)))
      (fun x => hH.measurable _) hV ξ u v
  have hm' : Measurable fun ω => lfppDistOn ξ (fun x => H' x ω) V₀ u v := measurable_lfppDistOn hH'.continuous hH'.measurable hV ξ u v
  have h := congrArg (fun μ : Measure ℝ => μ (Ioi c)) hlaw
  rwa [Measure.map_apply hm measurableSet_Ioi, Measure.map_apply hm' measurableSet_Ioi] at h

end ThickPoints.Lc
