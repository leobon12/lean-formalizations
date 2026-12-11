import PositiveQMetric.S13.Cubical
import PositiveQMetric.Field.WholeSpace
import HigherDimLQGMetric.Frozen.RestrictTo
import Mathlib.Probability.IdentDistrib

/-!
# Explicit unfinished predecessor statements for the backwards SV-13 prover

Each `Input` is a conclusion of the indicated earlier blueprint step, never
an additional axiom of a strong metric. These are conditional internal
interfaces authorized by packet PR-SV-13-B; no closed source theorem is claimed.
The fine field remains a distribution-valued parameter until its producer lands.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S13

/-- The literal strong normalizing unit, not a new field or metric. -/
def crossingUnit {d : ℕ} (ξ Q : ℝ) (h : Distribution d) (r : Scale)
    (z : Space d) : ℝ :=
  r.1 ^ (ξ * Q) * Real.exp (ξ * HigherDimLQGMetric.sphereAvg h r.1 z)

/-- SV-13.14: the exact displayed superpolynomial lower tail, including its
`exp(exp 1)` cutoff and `log(log T)` denominator. -/
def SV13_14Input {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ≥0∞) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : ℝ, Real.exp (Real.exp 1) ≤ T →
    P {ω | X ω < ENNReal.ofReal T⁻¹} ≤
      ENNReal.ofReal (C * Real.exp (-c * (Real.log T) ^ 2 / Real.log (Real.log T)))

/-- SV-13.13: outside an event of probability at most
`C 2^(d*m) exp(-c 2^m)`, the unit crossing is at least
`a 2^(-m ξ Q) exp(ξ inf_W G_m)`. Here `g m ω` is the actual compact
infimum of the whole smooth correction, including its pinning scalar. -/
def SV13_13Input {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ≥0∞) (d : ℕ) (ξ Q : ℝ) (g : ℕ → Ω → ℝ) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ,
    ∃ F : ℕ → Set Ω, ∀ m : ℕ, m₀ ≤ m →
      P (F m) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (d * m) *
        Real.exp (-c * (2 : ℝ) ^ m)) ∧
      ∀ ω, ω ∉ F m → ENNReal.ofReal (a * (2 : ℝ) ^ (-(m : ℝ) * ξ * Q) *
        Real.exp (ξ * g m ω)) ≤ X ω

/-- Lemmas 2.1/2.4/2.5, as used in SV-13.14: concentration of the compact
infimum of the full centered Gaussian smooth correction. No independence
between the smooth correction and the fine noise is assumed. -/
def CoarseGaussianInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : ℕ → Ω → ℝ) : Prop :=
  ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∀ m : ℕ, ∀ u : ℝ, 0 ≤ u →
    P {ω | g m ω < -C₀ * ((m : ℝ) + 1) - u} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (C₂ * ((m : ℝ) + 1))))

/-- SV-13.6, exact normalized crossing law. The quotient need not be
independent of the spherical average. -/
def SV13_6LawInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Distribution d → LSCMetric (Space d)) (h : Ω → Distribution d)
    (ξ Q a b : ℝ) : Prop :=
  ∀ (r : Scale) (z : Space d), ProbabilityTheory.IdentDistrib
    (fun ω => cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1) /
      ENNReal.ofReal (crossingUnit ξ Q (h ω) r z))
    (fun ω => cross (D (h ω)).toExtMetric 0 a b) P P

/-- SV-13.12's own-scale law, at arbitrary positive physical cutoff as used
in SV-13.15. This is the fine white-noise scaling conclusion; there is no
global pinning factor in the quotient. -/
def SV13_12LawInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Distribution d → LSCMetric (Space d))
    (fine : Scale → Ω → Distribution d) (ξ Q a b : ℝ) : Prop :=
  ∀ (s : Scale) (z : Space d), ProbabilityTheory.IdentDistrib
    (fun ω => cross (D (fine s ω)).toExtMetric z (a * s.1) (b * s.1) /
      ENNReal.ofReal (s.1 ^ (ξ * Q)))
    (fun ω => cross (D (fine ⟨1, one_pos⟩ ω)).toExtMetric 0 a b) P P

/-- Lemma 2.1's smooth scale-one coarse factor: the exponential of its
compact supremum is measurable and has all positive moments. `A` is that
factor, kept as a parameter until the full smooth correction is available.
There is no independence hypothesis. -/
def Lemma21SmoothInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ℝ≥0∞) : Prop :=
  AEMeasurable A P ∧ (∀ ω, 0 < A ω ∧ A ω < ⊤) ∧
    ∀ p : ℝ, 0 < p → (∫⁻ ω, A ω ^ p ∂P) < ⊤

/-- SV-13.11's local continuous Weyl comparison, with the whole scale-one
smooth correction: the base crossing is at most the exponential coarse
supremum times the unpinned fine crossing on the same compact shell. -/
def SV13_11FineComparisonInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Distribution d → LSCMetric (Space d))
    (h : Ω → Distribution d) (fine : Scale → Ω → Distribution d)
    (A : Ω → ℝ≥0∞) (a b : ℝ) : Prop :=
  ∀ᵐ ω ∂P, cross (D (h ω)).toExtMetric 0 a b ≤
    A ω * cross (D (fine ⟨1, one_pos⟩ ω)).toExtMetric 0 a b

/-- SV-13.15: every inverse crossing moment, uniformly in positive real scale
and center, both for the base field and for the unpinned fine field at its own
scale. The fine field is the actual distribution-valued parameter of SV-13.12. -/
def SV13_15Input {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Distribution d → LSCMetric (Space d)) (h : Ω → Distribution d)
    (fine : Scale → Ω → Distribution d) (ξ Q a b : ℝ) : Prop :=
  (∀ p : ℝ, 0 < p → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ r : Scale, ∀ z : Space d,
      ∫⁻ ω, (ENNReal.ofReal (crossingUnit ξ Q (h ω) r z) /
        cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1)) ^ p ∂P ≤ C) ∧
  (∀ p : ℝ, 0 < p → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ s : Scale, ∀ z : Space d,
      ∫⁻ ω, (ENNReal.ofReal (s.1 ^ (ξ * Q)) /
        cross (D (fine s ω)).toExtMetric z (a * s.1) (b * s.1)) ^ p ∂P ≤ C)

/-- SV-13.16: a positive deterministic inverse Hölder exponent; one event
works for every compact set, including compacts chosen after the realization.
Infinite distances retain their extended values. -/
def SV13_16Input {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → LSCMetric (Space d)) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ᵐ ω ∂P, ∀ K : Set (Space d), IsCompact K →
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * M ω (x, y) ^ α

/-- SV-13.11 (geometry and local-version export of Lemma 13.1): all finite
components are complete and geodesic, finite curves are Euclidean continuous,
metric-bounded sets are Euclidean bounded; each fixed shell has a positive
finite crossing equal to its constrained crossing and a local measurable
version. Fixed shells/buffers precede their almost-sure quantifier. -/
def SV13_11Input {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → LSCMetric (Space d)) (h : Ω → Distribution d) : Prop :=
  (∀ᵐ ω ∂P,
    (∀ (curve : ℝ → Space d) (a b : ℝ),
      (M ω).toExtMetric.IsCurve curve a b → (M ω).toExtMetric.len curve a b < ⊤ →
        Bornology.IsBounded (curve '' Icc a b) ∧ ContinuousOn curve (Icc a b)) ∧
    (∀ A : Set (Space d), (∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ x ∈ A, ∀ y ∈ A, M ω (x, y) ≤ B) → Bornology.IsBounded A) ∧
    (∀ x : Space d, CompleteSpace ((M ω).toExtMetric.Component x)) ∧
    (∀ x y : Space d, M ω (x, y) < ⊤ →
      ∃ γ : ℝ → Space d, γ 0 = x ∧ γ (M ω (x, y)).toReal = y ∧
        ContinuousOn γ (Icc 0 (M ω (x, y)).toReal) ∧
        ∀ s ∈ Icc 0 (M ω (x, y)).toReal,
        ∀ t ∈ Icc 0 (M ω (x, y)).toReal,
          M ω (γ s, γ t) = ENNReal.ofReal |s - t|)) ∧
  (∀ (z : Space d) (a b : ℝ), 0 < a → a < b →
    ∀ U : TopologicalSpace.Opens (Space d),
      HigherDimLFPP.DGZ.cbox z b \ HigherDimLFPP.DGZ.obox z a ⊆ U →
      ∃ Y : Ω → ℝ≥0∞,
        Measurable[MeasurableSpace.comap
          (fun ω => HigherDimLQGMetric.restrictTo U (h ω)) inferInstance] Y ∧
        ∀ᵐ ω ∂P, 0 < cross (M ω).toExtMetric z a b ∧
          cross (M ω).toExtMetric z a b < ⊤ ∧
          cross (M ω).toExtMetric z a b = internalCross (M ω).toExtMetric U z a b ∧
          Y ω = cross (M ω).toExtMetric z a b)

end PositiveQMetric.S13
