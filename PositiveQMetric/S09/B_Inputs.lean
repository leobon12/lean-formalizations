import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PositiveQMetric.Lit.LSICountableMGF

/-!
# Outstanding predecessors for the backward proof of §9

These propositions record unfinished earlier steps, as explicitly authorized
by packet PR-SV-09-B. They are conditional internal interfaces, not proofs of
the source propositions. In applications `Y` is the actual logarithm of the
network infimum and `g` is its actual coarse integral.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PositiveQMetric

open GaussianLQG GaussianLQG.GaussLp

/-- SV-06.11 / Lemma 6.1, producing the energy used in SV-09.22, paper pp. 26–27:
the full squared Cameron–Martin Lipschitz constant is at most
`C(n+1+λ²)`. The finite-coordinate-section formulation is the exact
interface of the proved countable-Gaussian Lemma 2.4 adapter. -/
def S06FullEnergyInput (Y : Coord → ℝ) (L : ℝ≥0)
    (n : ℕ) (lam C : ℝ) : Prop :=
  (∀ j : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
    (fun x : EuclideanSpace ℝ (Fin j) => Y (joinN j x.ofLp y))) ∧
    (L : ℝ) ^ 2 ≤ C * ((n : ℝ) + 1 + lam ^ 2)

/-- SV-06.11 / Lemma 6.1, producing the conditional energy used in SV-09.22,
paper pp. 26–27: for almost every fine sample the functional of coarse noise
has squared Lipschitz constant at most `C(K+1+λ²)`. The order of
quantifiers is that of the proved conditional Lemma 2.4 adapter. -/
def S06CoarseEnergyInput {F : Type*} [MeasurableSpace F]
    (μF : Measure F) (Y : Coord × F → ℝ) (L : ℝ≥0)
    (K : ℕ) (lam C : ℝ) : Prop :=
  (∀ᵐ f ∂μF, ∀ j : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
    (fun x : EuclideanSpace ℝ (Fin j) => Y (joinN j x.ofLp y, f))) ∧
    (L : ℝ) ^ 2 ≤ C * ((K : ℝ) + 1 + lam ^ 2)

/-- SV-09.20, (9.15), paper p. 36, text lines 1953–1956:
`gK(f)=∫H log F(H,f) dμH` is measurable and belongs to `L²(μF)`, its fine
expectation is `E log F`, and it satisfies the displayed three-term variance
bound. Here `mean` is that joint expectation and `R` is `Rₙ`, with
`s = 1 + log Rₙ`. The depths and all fixed constants remain explicit. -/
def S09FineVarianceInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : Ω → ℝ) (mean R s lam : ℝ) (m K L : ℕ)
    (C a₁ a₂ C₁ C₂ C₃ : ℝ) : Prop :=
  Measurable g ∧ MemLp g 2 P ∧ (∫ f, g f ∂P) = mean ∧
    variance g P ≤ C *
      (R ^ 2 * Real.exp (C₁ * L - a₁ * K + C₂ * Real.sqrt K) +
        R ^ 2 * Real.exp (-a₂ * L + C₃ * Real.sqrt K) +
        lam ^ 2 * (2 : ℝ) ^ ((m : ℝ) - K) *
          ((K : ℝ) + s + L + 1) ^ 2)

/-- SV-09.22, paper p. 36, text lines 1960–1966. With
`u=sₙ+λ²+t`, `K=ceil(Au)`, the conditional-coarse tail is used when `K≤n`;
when `K>n` the full-field tail is used directly. `g K` denotes the literal
coarse integral, pulled back to the original product realization. -/
def S09GaussianSplitInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (g : ℕ → Ω → ℝ)
    (n : ℕ) (s lam A Cg : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t →
    let u := s + lam ^ 2 + t
    let K := ⌈A * u⌉₊
    (K ≤ n → P {ω | t / 2 < |Y ω - g K ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (Cg * u)))) ∧
    (n < K → P {ω | t < |Y ω - ∫ ω', Y ω' ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (Cg * u))))

end PositiveQMetric
