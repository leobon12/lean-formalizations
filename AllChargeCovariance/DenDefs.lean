import AllChargeCovariance.FewDefs

/-!
# The statement which the compactness argument gives

`GridRare K ξ X R₀`: as `Few.FarRare`, for the centres `centerAt j x` of the grid of depth `j`, `x` ANY point. The certificates (`Cer.CertifiedWindows`, `Ske.LowerWindows`) are about these centres only,
and in the coordinates of the label `(z, j)` the centres of the deeper labels are centres of the grid only if `z` is one. `Ske.FewFar` is about `centerAt j x`, so nothing more is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge
open scoped NNReal ENNReal

namespace AllChargeCovariance.Den

variable {d : ℕ} [NeZero d]

/-- **A deep label is rarely far**, for the centres of the grid. -/
def GridRare (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (R₀ : ℝ) : Prop :=
  ∀ ε A p₀ : ℝ, 0 < ε → 1 ≤ A → 0 < p₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
    ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M →
      ∃ j₀ : ℕ, ∀ (x : Space d) (j : ℕ), j₀ ≤ j → P (Few.farEvent K ξ X S M ε A (centerAt j x) j) ≤ ENNReal.ofReal p₀

/-- It is enough to consider sequences of labels with centres near the window. -/
theorem gridRare_of_seq {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)} {R₀ : ℝ}
    (h : ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
      ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M → ∀ (x : ℕ → Space d) (j : ℕ → ℕ), Tendsto j atTop atTop →
        Tendsto (fun k => P (Few.farEvent K ξ X S M ε A (centerAt (j k) (x k)) (j k))) atTop (𝓝 0)) : GridRare K ξ X R₀ := by
  intro ε A p₀ hε hA hp₀ Ω _ P S p hp hR M hM
  by_contra! hno
  choose x j hj hP using hno
  have h1 := h ε A hε hA S hp hR M hM x j (tendsto_atTop_mono hj tendsto_id)
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hp₀))).exists
  exact absurd hk (not_lt.2 (hP k).le)

end AllChargeCovariance.Den
