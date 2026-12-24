import ChargeContinuity.Closing
import ChargeContinuity.Q4All
import ChargeContinuity.R2

/-!
# The main theorems

The Main theorem (`continuous_modification`), Corollary 9.2 (`canonical_continuous_modification`) and Corollary 8.3 (`continuousAt_values`, `canonical_continuousAt_values`), with the two theorems on the
canonical metrics; no further hypothesis. Theorem 7.2 is `Close.thm7_2`.
-/

set_option autoImplicit false
noncomputable section

namespace ChargeContinuity.Close
open ChargeContinuity.Skel PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- Proposition 7.1 -/
theorem prop7_1 (hd : 2 ≤ d) : StR8 d :=
  SkelR.stR8_of hd (R1.main hd) (R2.main hd fun K => q10 hd K (Q4.closed hd K)) (R2b.main hd) (R3.closed hd) (R4.main hd) (R5.main hd) (R6.main hd)

/-- Theorem 7.2 (`StR9`) -/
theorem thm7_2 (hd : 2 ≤ d) : StR9 d :=
  SkelR.stR9_of (SkelR.needB7a_of hd fun K => b7 K) (fun K => (S2.p7_closed hd K).1) (fun K => (S2.p7_closed hd K).2) (prop7_1 hd)

theorem all (d : ℕ) [NeZero d] (hd : 2 ≤ d) : SkelS.Open d := open_of9 hd (thm7_2 hd)

end ChargeContinuity.Close

namespace ChargeContinuity.Proofs
open MeasureTheory
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped ENNReal

/-- **Main theorem.** Let `d ≥ 2`. Suppose that for each `ψ > 0` the map `g ↦ D ψ g` is a metric assignment at the parameter `ψ` (Definition 1.1), with some exponent `χ ψ ∈ ℝ`, and has the normalization (N). Then there is a modification `D̂`, jointly measurable in the field and
`ψ ∈ (0,∞)`, such that `D̂_ψ^h = D_ψ^h` almost surely for each fixed `ψ`, and such that on one event of probability one every `D̂_ψ^h`, `ψ > 0`, is a separating lower semicontinuous extended length metric and `(0,∞) ∋ ψ ↦ D̂_ψ^h` is continuous in the lsc topology: (L) and (R)
hold for every sequence `ψ_n → ψ > 0`. -/
theorem continuous_modification {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) :
    ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat :=
  SkelS.t1 Close.all hd K χ D hD hN

/-- **Corollary 8.3 on the whole axis.** Let `D` be as in the Main theorem, and let `D̂` be a continuous modification (any two are equal at all `ψ > 0` on one event of probability one, `ST.modification_unique`). Fix the smooth probability density `φ`, supported in the unit ball, which
defines the averages `h_k` and `ᾱ_h(x) = limsup h_k(x)/(k log 2)`. Almost surely, simultaneously for all `t > 0` and all `x, y` with `max{ᾱ_h(x), ᾱ_h(y)} < q(t) = χ(t)/t`: the value `D̂_t(x,y)` is finite and `s ↦ D̂_s(x,y)` is continuous at `t`. -/
theorem continuousAt_values {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ))
    (Dhat : Distr d → ℝ → LSCMetric (Space d)) (hDhat : IsContinuousModification D Dhat)
    (φ : PinDensity (Space d)) (hφ : tsupport φ.toFun ⊆ Metric.closedBall 0 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < ((χ t / t : ℝ) : EReal) →
      Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t :=
  SkelS.t3 Close.all hd K χ D hD hN Dhat hDhat φ hφ P h hh

/-- **Section 9.2**: every canonical metric satisfies Definition 1.1, with the exponent `χ = ψ q`, for every kernel `K` of the noise. -/
theorem canonical_isMetricAssignment {d : ℕ} [NeZero d] (K : NoiseKernel d) {ψ q : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsCanonicalMetric ψ d q D) :
    IsMetricAssignment K ψ (ψ * q) D :=
  SkelS.canonical_isMetricAssignment' K hD

/-- **The canonical metrics normalized by (N) exist**, for every `d ≥ 2` and all `ψ > 0`. -/
theorem exists_canonical_normalized {d : ℕ} (hd : 2 ≤ d) :
    ∃ (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ) ∧ IsNormalized (D ψ) :=
  SkelS.exists_canonical_normalized' hd

/-- **Corollary 9.2, with no assumption.** For each `d ≥ 2`, the canonical metrics of a single field `h`, normalized by (N), have a modification as in the Main theorem on all of `(0,∞)`, "including every parameter where the set charge vanishes". -/
theorem canonical_continuous_modification {d : ℕ} (hd : 2 ≤ d) (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) :
    ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat :=
  SkelS.t2 Close.all hd q D hD hN

/-- **Corollary 8.3 for the canonical metrics**: `q(t)` is their charge. -/
theorem canonical_continuousAt_values {d : ℕ} (hd : 2 ≤ d) (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ))
    (Dhat : Distr d → ℝ → LSCMetric (Space d)) (hDhat : IsContinuousModification D Dhat)
    (φ : PinDensity (Space d)) (hφ : tsupport φ.toFun ⊆ Metric.closedBall 0 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < (q t : EReal) →
      Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t :=
  SkelS.t3c Close.all hd q D hD hN Dhat hDhat φ hφ P h hh

end ChargeContinuity.Proofs
