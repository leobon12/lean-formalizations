import PositiveQMetric.S20.B2_09Deterministic

/-!
# Named inputs of PR-SV-20-B2 (SV-20.8, SV-20.9, SV-20.10)

Results of other parts enter the B2 theorems as the hypotheses below. Inputs reused from
earlier packets are not redefined: `S18UnitSpeedGeodesicInput` (`S18/Inputs.lean`, Proposition 12.7,
derivable from `IsLength` and `MetricBallsBoundedInput` by `i11_unitSpeedGeodesic_of_balls`),
`S16RationalBufferedBoxInput` and `S16LocalRationalDensityInput` (`S16/Inputs.lean`, SV-12.2 and
Proposition 12.7). Each definition states its producing step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}

/-- SV-20.8 with the annular block inequality (Lemma 2.3 / 12.1): per-center failure of
every candidate radius has exponentially small probability, `4^d q₀ < 1`. -/
def S20AnnularBlockInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E D : Ω → ExtMetric (Space d)) (c₀ K : ℝ) (sc : Ω → ℝ → Space d → ℝ) : Prop :=
  ∃ C₀ q₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ q₀ ∧ (4 : ℝ) ^ d * q₀ < 1 ∧ ∀ (n : ℕ) (w : Space d),
    P {ω | ∀ m, n ≤ m → m ≤ 2 * n →
      ¬ S20LocalDetours (E ω) (D ω) c₀ K (sc ω (s20rad m) w) w (s20rad m)} ≤
      ENNReal.ofReal (C₀ * q₀ ^ n)

/-- All inverse crossing moments (§13), through Markov's inequality. -/
def S20InverseCrossingMomentInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric (Space d)) (sc : Ω → ℝ → Space d → ℝ) : Prop :=
  ∀ p : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (w : Space d) (m : ℕ) (η : ℝ), 0 < η →
    P {ω | ¬ S20ShellCrossing (E ω) (s20rad m ^ η * sc ω (s20rad m) w) w (s20rad m)} ≤
      ENNReal.ofReal (Cp * (s20rad m ^ η) ^ p)

/-- Lemma 13.13 (SV-15.13) for every canonical geodesic, almost surely. -/
def S20GeodesicOccupationInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric (Space d)) : Prop :=
  ∀ᵐ ω ∂P, S20GeodesicOccupation (E ω)

/-- SV-20.3–.7 at the normalized location `(0, 1)`: for every failure tolerance, an event of
probability `> 1 - ε` carrying a finite random bound `F` such that every finite canonical
geodesic through the inner test cube with endpoints outside the outer buffer has a protected
replacement in the buffer of cost `≤ F`. -/
def S20CertifiedDetourBoundInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E D : Ω → ExtMetric (Space d)) (c₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (G : Set Ω) (F : Ω → ℝ), ENNReal.ofReal (1 - ε) < P G ∧
    ∀ ω ∈ G, S20LocalDetours (E ω) (D ω) c₀ (F ω) 1 0 1

/-- Exact covariance (Definition 1.1, Lemma 2.1): the local detour event at `(z, r)` with cost
`K s_r(z)` has the probability of the normalized event at `(0, 1)` with cost `K`. -/
def S20DetourScalingInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E D : Ω → ExtMetric (Space d)) (c₀ : ℝ) (sc : Ω → ℝ → Space d → ℝ) : Prop :=
  ∀ (K : ℝ) (z : Space d) (r : ℝ), 0 < r →
    P {ω | S20LocalDetours (E ω) (D ω) c₀ K (sc ω r z) z r} =
      P {ω | S20LocalDetours (E ω) (D ω) c₀ K 1 0 1}

end PositiveQMetric
