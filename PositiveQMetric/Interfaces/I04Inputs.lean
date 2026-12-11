import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S06.Inputs
import PositiveQMetric.Prelim.E21TailMoment
import HigherDimLFPP.Frozen.FieldExists

/-!
# Outstanding source results for interface I04

These are conditional predecessor statements, not proved analytic results.
They retain the integer cutoff in SV-04.15. In particular the real-cutoff
conclusion of I04 is not an input. All fields below are actual white-noise
sharp versions or actual normalized log-correlated fields.
-/

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The sharp reference point quantile at the fixed level `1/2`.
SV-04.4 makes its upper growth rate the same as that of the high reference
quantile used for chaining. This is the actual cube-internal LFPP distance. -/
def i04SharpReference {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ) (H : ℕ → Space d → Ω → ℝ) (n : ℕ) : ℝ :=
  HigherDimLQGMetric.lowerMedian P
    (fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => H n z ω))

/-- Producing steps SV-04.15, “point moments from limsup growth, (4.10)”,
and SV-04.4's fixed-quantile invariance. For each model, every
`0 < q < 2 * Qp / ξ`, every `δ > 0`, and every buffered point geometry,
there exists `C > 0` such that for all integers `n ≥ 0`,
`(E D_n(x,y;U)^q)^(1/q) ≤ C * 2^(-(χp-δ)*n)`.
This is the sharp-model, single-geometry specialization of that exact bound.
Open joined bounded domains are buffered deterministic point problems;
no connectedness of the entire constraint is needed. -/
def I04SharpPointMomentsInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex p.d → Ω → ℝ), IsWhiteNoise P W →
    ∀ H : ℕ → Space p.d → Ω → ℝ,
      (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      ∀ Qp : ℝ, 0 < Qp →
        S04PointLimsupInput (i04SharpReference P p.ξ.1 H) p.ξ.1 Qp →
        ∀ U : Opens (Space p.d), Bornology.IsBounded (U : Set (Space p.d)) →
          ∀ x y : Space p.d, HigherDimLFPP.PcwJoined U x y → x ≠ y →
            ∀ q : ℝ, 0 < q → q < 2 * Qp / p.ξ.1 → ∀ δ : ℝ, 0 < δ →
              ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
                (∫⁻ ω, (weightedDistanceIn p.ξ.1 (fun z => H n z ω) U x y) ^ q
                  ∂P) ^ (1 / q) ≤
                    ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 - p.ξ.1 * Qp - δ) * n))

/-- Producing steps SV-02.9, “pinning, common-field kernel coupling, and
the indicator”, and SV-04.4. “Their upper exponents, defined with denominator
`t log 2`, agree.” The elementary upper boundedness required by real `limsup`
is retained via the existing `S04PointLimsupInput`. This does not assume a
point-exponent limit or a bounded comparison of normalizers. -/
def I04UpperPointExponentInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex p.d → Ω → ℝ), IsWhiteNoise P W →
    ∀ H : ℕ → Space p.d → Ω → ℝ,
      (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      S04PointLimsupInput (i04SharpReference P p.ξ.1 H) p.ξ.1 (Q p)

/-- Producing steps SV-02.7, “bounded-variance sharp/convolution difference”,
and SV-02.9, the pinned correction. On every fixed bounded region the error
between `H_n` and the pinned convolution field at `t ∈ [n,n+1)` has a
Gaussian tail above `A * sqrt(n+1)`. This is the `V₀ = 1` specialization of
SV-02.7 combined with SV-02.9's cutoff-uniform Gaussian correction.
The constants are normalized to the equivalent shifted tail `2 exp(-s²/(2V))`.
The bound is for each deterministic cutoff, not a supremum over cutoffs.
`g` is one normalized field coupled to the actual sharp versions. -/
def I04RegularizationInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex p.d → Ω → ℝ), IsWhiteNoise P W →
    ∀ H : ℕ → Space p.d → Ω → ℝ,
      (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      ∃ g : Ω → Distribution p.d, HigherDimLQGMetric.IsNormalizedLGF g P ∧
        ∀ U : Opens (Space p.d), Bornology.IsBounded (U : Set (Space p.d)) →
          ∃ A V : ℝ, 0 < A ∧ 0 < V ∧ ∀ t : ℝ≥0,
            ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
              (∀ᵐ ω ∂P, ∀ z ∈ U,
                |mollify p.ρ (dyadicScale t) (g ω) z - H ⌊(t : ℝ)⌋₊ z ω| ≤ S ω) ∧
              ∀ s : ℝ, 0 ≤ s →
                P.real {ω | A * Real.sqrt ((⌊(t : ℝ)⌋₊ : ℝ) + 1) + s ≤ S ω} ≤
                  2 * Real.exp (-s ^ 2 / (2 * V))

end PositiveQMetric.Interfaces
