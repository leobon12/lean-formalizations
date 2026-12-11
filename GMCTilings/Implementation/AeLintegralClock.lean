import GMCTilings.Clock.Revuz

/-!
# Provider of the frozen theorem `ae_lintegral_clock`

Implementation module of the theorem anchor `GMCTilings/Frozen/AeLintegralClock.lean` (packet GST-FROZEN). It declares
`GMCTilings.ae_lintegral_clock_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.ae_lintegral_clock_proof` (`GMCTilings.Clock.Revuz`, GST-W9). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.ae_lintegral_clock_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- B (GST-SA SA#04, SA#01(b)): for a.e. cone field, the time change `lbmPath ν_h` is a.e. measurable in the Wiener path, and the clock
satisfies the Revuz identity of `½Δ` in finite-time form, `E_x 𝖥[f ν_h]_t = ∫ f(y) ∫_0^t p_s(x,y) ds ν_h(dy)` for `f ≥ 0` in `C_c`,
which characterizes the PCAF (T1 Def 1.P(a),(b); T5 Lemmas 6.F(d), 6.H). -/
theorem ae_lintegral_clock_impl {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, AEMeasurable (lbmPath (gmc (alpha d γ) (h ω))) (euclideanWienerLaw d) ∧
      ∀ (x : Euc d) (t : ℝ≥0) (f : Euc d → ℝ≥0), Continuous f → HasCompactSupport f →
        ∫⁻ w, (clock ((gmc (alpha d γ) (h ω)).withDensity fun y => (f y : ℝ≥0∞))
            (ContinuousMap.const ℝ≥0 x + w) t : ℝ≥0∞) ∂euclideanWienerLaw d =
          ∫⁻ y, (f y : ℝ≥0∞) * (∫⁻ s in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * s))))
            ∂(gmc (alpha d γ) (h ω)) :=
  by apply GMCTilings.ae_lintegral_clock_proof <;> assumption

end GMCTilings
