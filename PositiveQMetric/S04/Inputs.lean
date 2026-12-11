import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.Field.Stationary
import HigherDimLFPP.Field.OscBlock

/-!
# Exact predecessor inputs for §4

`E21LocalSupMomentInput` is the outstanding §2 Lemma 2.5(2), equation
(2.13), including its stationary convolution version.  SV-04.13 identifies
(4.13) with this predecessor verbatim (paper text lines 1155–1163).
The fields are parameters until the shared vocabulary constructs their
joint continuous versions. No metric or moment theorem of §4 is assumed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace PositiveQMetric

/-- Producing step: §2 Lemma 2.5(2), (2.13), sharp and stationary
convolution forms. On each polynomially enlarged cutoff cube the
exponential supremum moment has the sharp variance exponent `u² k / 2`.
The same positive constants may serve both models by increasing them.
Here `H` and `X` denote precisely the sharp and stationary convolution
fields, respectively; identifying these parameters with their joint
construction is a predecessor obligation. -/
def E21LocalSupMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H X : ℕ → Space d → Ω → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ A : ℝ, 0 < A → ∀ a : ℝ, 0 ≤ a →
    ∀ V : Set (Space d), Bornology.IsBounded V →
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ k : ℕ, ∀ x ∈ V,
      (Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
          (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω))) P ∧
        (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
          (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω)) ∂P) ≤
          C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2)) ∧
      (Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
          (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), X k z ω))) P ∧
        (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
          (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), X k z ω)) ∂P) ≤
          C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2))

/-- Producing step SV-02, the standing stationary point-variance estimate
`Var X_t(x) = t log 2 + O(1)`, uniformly in deterministic `x`. White-noise
isometry identifies the squared norm here with the literal stochastic
integral's variance. This input contains no concentration conclusion. -/
def StationaryPointVarianceInput {d : ℕ} [NeZero d]
    (K : NoiseKernel d) (ρ : Mollifier d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ x : Space d,
    |‖convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) x‖ ^ 2 -
      (t : ℝ) * Real.log 2| ≤ C

/-- Producing step SV-02, Lemma 2.5(1), paper lines 421–426: the compact
absolute supremum exponential moment of the stationary convolution field.
The field is the shared literal mollification of the fine distribution;
this input is an integrability estimate, not a distance concentration result. -/
def E21StationaryCompactSupInput {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ρ : Mollifier d)
    (Hfine : Ω → Distribution d) : Prop :=
  ∀ V : Set (Space d), Bornology.IsBounded V → ∀ u : ℝ, 0 < u →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ω => Real.exp
        (u * (⨆ z : V, |stationaryField ρ (n : ℝ≥0) (Hfine ω) z|))) P ∧
      (∫ ω, Real.exp (u * (⨆ z : V,
        |stationaryField ρ (n : ℝ≥0) (Hfine ω) z|)) ∂P) ≤
          Real.exp (C * ((n : ℝ) + 1))

/-- Producing step SV-02, Lemma 2.6, (2.15), paper lines 470–478,
including the explicitly stated bounded cutoff shift. On a fixed bounded
region, sharp depth `n` and stationary depth `n+u`, `0≤u≤1`, differ by
`O_P(sqrt(n+1))`, with a constant uniform in the cutoff and its shift.
The probability is of the literal existential event, so no measurability
or quantitative Gaussian tail is silently added to the source statement. -/
def E21RegularizationCouplingInput {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ρ : Mollifier d)
    (Hfine : Ω → Distribution d) (H : ℕ → Space d → Ω → ℝ) : Prop :=
  ∀ V : Set (Space d), Bornology.IsBounded V → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ u : ℝ≥0, u ≤ 1 →
      P {ω | ∃ z ∈ V, C * Real.sqrt ((n : ℝ) + 1) <
        |stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z - H n z ω|} ≤
          ENNReal.ofReal ε

/-- Producing step SV-02, Lemma 2.5(1), paper lines 421–426, for the terminal
field of §3's convolution model: on a fixed cube the exponential moment of the
supremum grows at most exponentially in the cutoff. Used only for the fallback
event of SV-04.14 (no good depth below the cutoff). It also follows from the
convolution half of `E21LocalSupMomentInput` by a cube cover. -/
def E21TerminalGlobalSupInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Space d → Ω → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    Integrable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, X n z ω)) P ∧
    (∫ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, X n z ω) ∂P) ≤
      Real.exp (C * ((n : ℝ) + 1))

end PositiveQMetric
