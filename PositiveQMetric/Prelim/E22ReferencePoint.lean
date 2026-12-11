import PositiveQMetric.Prelim.E22BufferedPoints
import PositiveQMetric.Prelim.E22ReferenceFamily

/-! Lemma 2.7 for the reference geometry `(0, e₁; B₂(0))` itself: any fixed quantile of the
reference point distance of any tagged approximation (sharp, stationary convolution, bounded
fractional cutoff) differs in logarithm from any fixed quantile of the pinned reference point
distance (q = 1/2: `a_(2^-n)`, (2.8)) by `O(√(n+1))`. Used for `|log b_n - log a_(2^-n)|`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

theorem e22_reference_point_quantiles
    {d : ℕ} (hd : 3 ≤ d) {α Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    {ξ : ℝ} (hξ : 0 < ξ)
    (H : ℕ → Rd d → Ω → ℝ)
    (hH : ∀ n, IsBandVersion P W κ ((2 : ℝ)⁻¹ ^ (n + 1)) 1 (H n))
    (field : α → ℕ → Rd d → Ω → ℝ) (tag₀ : α)
    (pinned : ℕ → Rd d → Ω → ℝ)
    (hc : ∀ tag n ω, Continuous fun z => field tag n z ω)
    (hm : ∀ tag n z, Measurable (field tag n z))
    (hpc : ∀ n ω, Continuous fun z => pinned n z ω)
    (hpm : ∀ n z, Measurable (pinned n z))
    (ν : ℕ → Measure (Rd d)) (g : Rd d → Ω → ℝ) (pin : Ω → ℝ) (T : ℝ)
    (happrox : E22ApproximationInput P H field (max (2 * Real.sqrt (d : ℝ)) 2))
    (hpin : E22PinningInput P (field tag₀) pinned ν g pin (max (2 * Real.sqrt (d : ℝ)) 2) T)
    {p q : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (tag : α),
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistance d ξ (fun z => field tag n z ω)) p) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistance d ξ (fun z => pinned n z ω)) q)| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨C, hC, hbound⟩ := e22_buffered_point_geometries hd (e22ReferenceFamily d (by omega))
    hκ hW hξ H hH field tag₀ pinned hc hm hpc hpm ν g pin T happrox hpin hp0 hp1 hq0 hq1
  refine ⟨C, hC, fun n tag => ?_⟩
  have h := hbound n tag ()
  simp only [e22ReferenceFamily, ← lfppDistance_eq_lfppDistOn] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.e22_reference_point_quantiles
