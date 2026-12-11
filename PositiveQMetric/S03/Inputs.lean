import PositiveQMetric.Field.LFPP
import HigherDimLQGMetric.Field.Basic
import HigherDimLQGMetric.WNSplit.Sigma
import HigherDimLQGMetric.DGZ.Functionals
import Mathlib.Probability.IdentDistrib

/-!
# Explicit §2 inputs for SV-03

These are the unproved upstream inputs permitted by packet PR-SV-03. They are
specializations of §2, rather than hypotheses asserting any chaining conclusion.
The source is `positive-q-metric-2026-11-16.txt`, (2.10), lines 380–391,
Lemma 2.7 / (2.16), and the elementary growth bound preceding (2.9).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace PositiveQMetric

/-- The integer-cutoff radius `2⁻ⁿ` of §3 (SV-03.1). -/
def rscale (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

theorem rscale_pos (n : ℕ) : 0 < rscale n := by unfold rscale; positivity

theorem dyadicScale_nat (n : ℕ) : (dyadicScale n).1 = rscale n := by
  simp only [dyadicScale, NNReal.coe_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast, rscale, inv_pow]

/-- The source domain `0 ≤ k ≤ t` for the fine field; no values at `k > t`. -/
abbrev CutoffPair := {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2}

/-- Embed the ordered integer cutoffs in the source domain. -/
def natCutoffs (m n : ℕ) (hmn : m ≤ n) : CutoffPair :=
  ⟨(m, n), by change (m : ℝ≥0) ≤ (n : ℝ≥0); exact_mod_cast hmn⟩

/-- The coarse convolution in (2.10), using the shared distribution embedding and mollifier. -/
def coarseConvolution {d : ℕ} (ρ : Mollifier d) (H : ℝ≥0 → C(Space d, ℝ))
    (k t : ℝ≥0) : C(Space d, ℝ) :=
  mollifiedField ρ (dyadicScale t) (HigherDimLQGMetric.ofCont (H k))

/-- Spatial pullback of a continuous field, with the Euclidean spatial carrier. -/
def fieldPullback {d : ℕ} (r : ℝ) (z : Space d) (f : C(Space d, ℝ)) :
    C(Space d, ℝ) := ⟨fun x => f (z + r • x), by fun_prop⟩

/-- Producing packet F-0, equation (2.10): the exact independent split at every
ordered pair of real logarithmic cutoffs and its translated process scaling law.
`H`, `X`, and `F` are the smooth versions of the fields in that equation. -/
def ConvolutionDecompositionInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) : Prop :=
  ∀ p : CutoffPair,
    (∀ᵐ ω ∂P, X p.1.2 ω =
      coarseConvolution ρ (fun t => H t ω) p.1.1 p.1.2 + F p ω) ∧
    IndepFun (fun ω => coarseConvolution ρ (fun t => H t ω) p.1.1 p.1.2) (F p) P ∧
    ∀ z : Space d, IdentDistrib
      (fun ω => fieldPullback (dyadicScale p.1.1).1 z (F p ω))
      (X (p.1.2 - p.1.1)) P P

/-- Producing packet F-0 / SV-02.3, radial-kernel symmetries of the stationary convolution:
translation and orthogonal spatial changes preserve its entire process law. -/
def ConvolutionSymmetryInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ)) : Prop :=
  ∀ (t : ℝ≥0) (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d),
    IdentDistrib (fun ω => (X t ω).comp
      ⟨fun x => z + O x, continuous_const.add O.continuous⟩) (X t) P P

/-- Producing packet F-0: compact-support locality of the fine convolution.
Every value on an open cube is measurable for the noise in the cube enlarged
by `(R_K+Rρ)r_k`, up to scale `r_k`. This is the restriction-level field fact,
before any good label or path distance has been defined. -/
def FineRestrictionInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    (F : CutoffPair → Ω → C(Space d, ℝ)) (R_K Rρ : ℝ) : Prop :=
  ∀ (p : CutoffPair) (a : Space d) (R : ℝ), 0 ≤ R →
    ∀ x ∈ HigherDimLFPP.DGZ.cbox a R,
      Measurable[HigherDimLQGMetric.wnsSigma P W
        (HigherDimLFPP.DGZ.cbox a (R + (R_K + Rρ) * (dyadicScale p.1.1).1))
        (dyadicScale p.1.1).1] (fun ω => F p ω x)

/-- Producing step SV-02.12, Lemma 2.7 / (2.16), specialized to the reference
point geometry and uniformly bounded fractional cutoffs. -/
def BufferedPointComparisonInput (b : ℕ → ℝ) (a : Scale → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t → t < (n : ℝ) + 1 →
    |Real.log (b n) - Real.log (a ⟨(2 : ℝ) ^ (-t),
      Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤ C * (Real.sqrt (n : ℝ) + 1)

/-- Producing steps F-0 and SV-02.6, elementary fixed-region field supremum bounds and
the finiteness assertion preceding (2.9), source lines 355–369. -/
def ElementaryPointGrowthInput (a : Scale → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in
    Filter.comap (fun ε : Scale => ε.1) (𝓝[>] (0 : ℝ)),
    |Real.log (a ε) / Real.log (1 / ε.1)| ≤ C

end PositiveQMetric
