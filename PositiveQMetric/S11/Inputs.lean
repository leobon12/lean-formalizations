import PositiveQMetric.S11.Events
import PositiveQMetric.S11.Extraction
import PositiveQMetric.Field.Normalizer

/-!
# The quantitative predecessors used by §§12.1–12.2

SV-11.3–4, Lemmas 12.1–12.2, paper pp. 40–41, text lines 2154–2228.
These are the generic hypothesis forms used by the abstract theorems of SV-11.3, SV-11.4 and
SV-11.9 (`AnnularDensity`, `LargeBarriers`, `MenuErrors`, `Bridges`). No limiting metric, annular
stage, or large-crossing conclusion occurs here.

For the actual LFPP every one of them is DISCHARGED in the realization wiring
(`LFPPAlmostSure.lean`, `LFPPRealization.lean`): `S11ScaleLawInput` and
`S11SphericalAverageInput` (Lemma 2.1) are proved from F-0 (`boundaryVal_bigCube_scaling`,
`sphereG_gaussian`); `S11AnnularBlockInput` (Lemma 2.9) from E-24 (`prop112_block`);
`S11NormalizerRatioInput`, `S11InverseCrossingInput`, `S11SuccessEventInput` and
`S11SmallPointMomentInput` from the source-form inputs owned by §§10–11 in `LFPPInputs.lean`
(Theorem 11.1(1), (2), Proposition 11.2, (12.1)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric

/-- Lemma 2.9, fixed geometric separation before the exponential rate.
For each rate one common event parameter works for every finite deterministic
separated collection and every sufficiently fine cutoff. Restriction to one
rational center and dyadic radii is a specialization of the producing lemma;
there is no spatial grid or stage conclusion in this input. -/
def S11AnnularBlockInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ)
    (success : ℕ → ℕ → (Fin d → ℚ) → ℕ → Ω → Bool) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C0 : ℕ,
    ∀ (z : Fin d → ℚ) (N : ℕ) (m : Fin N → ℕ),
      (∀ i j, i < j → m i + L ≤ m j) →
      ∀ᶠ n in atTop,
        P {ω | (((Finset.univ.filter (fun i => success C0 n z (m i) ω = true)).card : ℕ) : ℝ)
            < (N : ℝ) / 2} ≤ ENNReal.ofReal (2 * Real.exp (-B * N))

/-- The normalizer-ratio conclusion of Theorem 11.1(1), specialized to
r=2^j. The scalar is r a_(ε_n/r)/a_(ε_n). The exponent is the paper's ξQ,
not an independently chosen crossing exponent. -/
def S11NormalizerRatioInput (A : ℕ → ℕ → ℝ) (ξ Q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
    ∀ᶠ n in atTop, c * (2 : ℝ) ^ ((j : ℝ) * (ξ * Q - η)) ≤ A n j

/-- Theorem 11.1's arbitrary inverse crossing moments, applied to the
unit-scale crossing in the scaling representation. -/
def S11InverseCrossingInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ j : ℕ,
    ∀ᶠ n in atTop, ∫⁻ ω, Y n j ω ^ (-q) ∂P ≤ K

/-- Lemma 2.1: the joint scaling representation for the crossing of the
annulus B_(2^(j+1))\B_(2^j). Equality in law preserves dependence between
G and Y; independence is deliberately absent. -/
def S11ScaleLawInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → ℕ → Ω → ℝ≥0∞)
    (A : ℕ → ℕ → ℝ) (G : ℕ → ℕ → Ω → ℝ) (ξ : ℝ) : Prop :=
  ∀ n j, ProbabilityTheory.IdentDistrib (X n j)
    (fun ω => ENNReal.ofReal (A n j * Real.exp (ξ * G n j ω)) * Y n j ω) P P

/-- Section 2, spherical-average part of Lemma 2.1: centered Gaussian
averages at r=2^j have variance at most log(r)+O(1), uniformly over copies.
The Gaussian tail and moment estimates themselves are proved from this law. -/
def S11SphericalAverageInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∃ V0 : ℝ, 0 ≤ V0 ∧ ∀ n j,
    ProbabilityTheory.HasGaussianLaw (G n j) P ∧
    (∫ ω, G n j ω ∂P) = 0 ∧
    ProbabilityTheory.variance (G n j) P ≤ Real.log 2 * j + V0

/-- Proposition 11.2 (producer SV-10.14–SV-10.16; imported by SV-11.1 as (12.2)), success-event
form, on one realization: whenever the success bit of an annular template is `true` at cutoff
index `n`, every crossing arm of its narrower band attaches to the template's deterministic finite
rational menu, and every pair of crossing arms has a connector confined to the compact working
set, each at cost at most `C0` times the arm lengths plus an arbitrarily small excess. This is a
pathwise all-arm implication; the probability lower bound of the bits is part of
`S11AnnularBlockInput` (Lemma 2.9). -/
def S11SuccessEventInput {d : ℕ} {A : Type*} (Dn : ℕ → ExtMetric (Space d))
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0) (bit : ℕ → A → Bool) : Prop :=
  ∀ n ann, bit n ann = true →
    S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0 ∧
    S11PrelimitConnectorEvent (Dn n) (inner ann) (outer ann) (work ann) C0

/-- (12.1), i.e. Theorem 11.1's normalized small-point moment (11.2) (producer SV-10.12),
specialized in SV-11.1 to the deterministic rational menu vertices `v ∈ F x j` at centre `x` and
radius `2^(-j)` (with `|v - x| ≤ Cmenu 2^(-j)`, so `C |x-v|^β ≤ C(x) θ^j` with `θ = 2^(-β) < 1`),
uniformly in all sufficiently fine cutoffs. -/
def S11SmallPointMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : (Fin d → ℚ) → ℕ → Finset (Fin d → ℚ))
    (Dn : ℕ → (Fin d → ℚ) → (Fin d → ℚ) → Ω → ℝ≥0∞) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∃ C : (Fin d → ℚ) → ℝ≥0∞, (∀ x, C x ≠ ∞) ∧ ∃ θ : ℝ≥0∞, θ < 1 ∧
    ∀ x j, ∀ v ∈ F x j, ∀ᶠ n in atTop, ∫⁻ ω, Dn n x v ω ^ p ∂P ≤ C x * θ ^ j

end PositiveQMetric
