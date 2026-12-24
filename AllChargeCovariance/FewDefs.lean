import AllChargeCovariance.SkeDefs

/-!
# A deep label is rarely far: the statement for all centres

`FarRare K ξ X R₀`: fix a setup, a chart `ψ_p`, `|p| ≥ R₀`, and its pulled-back metric `M`. The probability that the label `(z, j)` is far for the pair `(M, D̄)` tends to `0` as `j → ∞`, uniformly in the
centres `z ∈ cbox 0 3`. The event is the plain one, with the label metrics and the levels of `S`, literally as in `Ske.FewFar`. In particular

* no version of the event which depends on the noise near the label only: `FewLab` constructs it (the coarse field over `b` depths is small outside an event of probability `exp(-c 4^b)`);
* no uniformity in `S`, `p`, `M`: `j₀` may depend on them;
* no certificates: the events of `Cer.CertifiedWindows` and `Ske.LowerWindows` are hypotheses of the theorem `Den.gridRare_of`.

`farRare_of_seq`: it is enough to prove that the probabilities tend to `0` along every sequence `(z_k, j_k)`, `j_k → ∞`, on ONE probability space, for ONE `S`, `p`, `M`. This is the form of the conclusion of `Clo.far_rare`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Few

variable {d : ℕ} [NeZero d]

/-- The label `(z, j)` is far for `(M, D̄)`. -/
def farEvent (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (M : Ω → ExtMetric (Space d))
    (ε A : ℝ) (z : Space d) (j : ℕ) : Set Ω :=
  {ω | IsFar ε A (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (M ω) z j) (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (S.barMet X ω) z j)}

/-- **A deep label is rarely far**, for all centres. The proof uses the version `Den.GridRare` for the centres of the grid. -/
def FarRare (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (R₀ : ℝ) : Prop :=
  ∀ ε A p₀ : ℝ, 0 < ε → 1 ≤ A → 0 < p₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
    ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M →
      ∃ j₀ : ℕ, ∀ z ∈ cbox (0 : Space d) 3, ∀ j : ℕ, j₀ ≤ j → P (farEvent K ξ X S M ε A z j) ≤ ENNReal.ofReal p₀

/-- `FarRare` along sequences of labels. -/
theorem farRare_of_seq {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)} {R₀ : ℝ}
    (h : ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
      ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M → ∀ (z : ℕ → Space d) (j : ℕ → ℕ), (∀ k, z k ∈ cbox (0 : Space d) 3) → Tendsto j atTop atTop →
        Tendsto (fun k => P (farEvent K ξ X S M ε A (z k) (j k))) atTop (𝓝 0)) : FarRare K ξ X R₀ := by
  intro ε A p₀ hε hA hp₀ Ω _ P S p hp hR M hM
  by_contra! hno
  choose z hz j hj hP using hno
  have h1 := h ε A hε hA S hp hR M hM z j hz (tendsto_atTop_mono hj tendsto_id)
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hp₀))).exists
  exact absurd hk (not_lt.2 (hP k).le)

end AllChargeCovariance.Few
