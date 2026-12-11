import PositiveQMetric.Prelim.E22FamilyApproximation
import PositiveQMetric.Prelim.E22PinnedApproximation

/-! Lemma 2.7, including arbitrary reference quantiles and uniform cutoff tags.
The only conditional inputs are field statements from §2.1: approximation
supremum errors and the literal smooth correction/pinning of (2.3). All
geometry, scale transport, quantile chaining, pinning coupling and uniform
constant assembly are proved in this packet. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

/-- Lemma 2.7 in its arbitrary fixed reference-quantile form. For the paper,
take tags `Bool × Icc 0 F` for the sharp/convolution choice and bounded
fractional cutoff, and take q=1/2 for the median a_(2^-n). -/
theorem e22_buffered_point_geometries
    {d : ℕ} (hd : 3 ≤ d) {ι α Ω : Type*} (G : E22BufferedFamily d ι)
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
    (happrox : E22ApproximationInput P H field (max G.R 2))
    (hpin : E22PinningInput P (field tag₀) pinned ν g pin (max G.R 2) T)
    {p q : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (tag : α) (i : ι),
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (fun z => field tag n z ω) (G.domain i) (G.x i) (G.y i)) p) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistance d ξ (fun z => pinned n z ω)) q)| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
  let fields := Sum.elim field (fun _ : Unit => pinned)
  have hinput : E22ApproximationInput P H fields (max G.R 2) :=
    e22_pinned_approximation tag₀ happrox hpin
  have hfc : ∀ tag n ω, Continuous fun z => fields tag n z ω := by
    intro tag n ω
    cases tag with
    | inl a => exact hc a n ω
    | inr a => exact hpc n ω
  have hfm : ∀ tag n z, Measurable (fields tag n z) := by
    intro tag n z
    cases tag with
    | inl a => exact hm a n z
    | inr a => exact hpm n z
  obtain ⟨C, hC, hbound⟩ := e22_buffered_family_of_approximation (by omega) G hκ hW hξ H hH
    fields (Sum.inr ()) hfc hfm hinput hp0 hp1 hq0 hq1
  exact ⟨C, hC, fun n tag i => hbound n (Sum.inl tag) i⟩

end PositiveQMetric

#print axioms PositiveQMetric.e22_buffered_point_geometries
