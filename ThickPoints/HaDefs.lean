import ThickPoints.StatementDefs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Steps H0, H3, H4 of Section 11: the statements

`psi`, `Good`, `StH0`, `StH3`, `StH4` are those of `SkelRT7.lean`. `VarLE`, `VarEq` are short names for the two hypotheses on the variances in the additional theorems.

Extreme cases. `m = 0` in H3: `Space 0` is a point, all integrals are `1`, all right sides are `1` (`x / √0 = 0` in Lean). `σ = 0` in H3: `G = 0` almost surely. The upper bounds of H3 are
lower Lebesgue integrals, so no default value of the Bochner integral occurs; the integrand of `Good` is bounded for `δ ≤ 1/2` (`HaChoice.lean`, `integrable_good`), so its Bochner integral is not a default value either.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Ha

/-- `ψ_δ(r) = r²/(1+r) - δ r`. -/
def psi (δ r : ℝ) : ℝ := r ^ 2 / (1 + r) - δ * r
/-- The one-band estimate, a condition on numbers. -/
def Good (σ M : ℝ) (J m : ℕ) (θ η a : ℝ) : Prop :=
  Real.exp (a ^ 2 * m * (J * Real.log 2) / 2) *
    ∫ x : Space m, Real.exp (-(a * θ * m * psi (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) (σ * ‖x‖ / √m))) ∂(stdGaussian (Space m)) ≤ Real.exp (-(2 * a * η * m))

/-- H0. An almost sure property of `f` holds for almost every point of the law of `f`, measurable or not. -/
def StH0 : Prop := ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
  (f : X → Y), Measurable f → ∀ Φ : Y → Prop, (∀ᵐ x ∂μ, Φ (f x)) → ∀ᵐ y ∂(μ.map f), Φ y

/-- H3. Exponential moments of the squared norm of a Gaussian vector. -/
def StH3 : Prop := ∀ (m : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → Space m) (σ : ℝ), Measurable G → 0 ≤ σ → HasGaussianLaw G P →
  (∀ t, ∫ ω, ⟪t, G ω⟫ ∂P = 0) → (∀ t, Var[fun ω => ⟪t, G ω⟫; P] ≤ σ ^ 2 * ‖t‖ ^ 2) →
  (∀ c, 0 ≤ c → 2 * c * σ ^ 2 < 1 → ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖G ω‖ ^ 2)) ∂P ≤ ENNReal.ofReal ((1 - 2 * c * σ ^ 2) ^ (-(m : ℝ) / 2))) ∧
  ((∀ t, Var[fun ω => ⟪t, G ω⟫; P] = σ ^ 2 * ‖t‖ ^ 2) → ∀ c, 0 ≤ c → ∫ ω, Real.exp (-(c * ‖G ω‖ ^ 2)) ∂P = (1 + 2 * c * σ ^ 2) ^ (-(m : ℝ) / 2)) ∧
  ∀ θ, 0 ≤ θ → ∫⁻ ω, ENNReal.ofReal ((1 + 2 * θ * ‖G ω‖ / √m) ^ m) ∂P ≤ ENNReal.ofReal (Real.exp ((4 * θ ^ 2 * σ ^ 2 + 1 / 2) * m))

/-- H4. The choice of the constants. -/
def StH4 : Prop := ∀ σ₀ σ₁ M : ℝ, 0 < σ₀ → σ₀ ≤ σ₁ → 0 < M → ∃ (J : ℕ) (θ η a : ℝ) (m₀ : ℕ), 1 ≤ J ∧ 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < η ∧ 0 < a ∧ 1 ≤ m₀ ∧
  ∀ m ≥ m₀, ∀ σ ∈ Icc σ₀ σ₁, Good σ M J m θ η a

/-- `Var⟪t,G⟫ ≤ σ²|t|²` for all `t`. -/
def VarLE {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (G : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) (σ : ℝ) : Prop :=
  ∀ t : EuclideanSpace ℝ (Fin m), Var[fun ω => ⟪t, G ω⟫; P] ≤ σ ^ 2 * ‖t‖ ^ 2

/-- `Var⟪t,G⟫ = σ²|t|²` for all `t`. -/
def VarEq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (G : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) (σ : ℝ) : Prop :=
  ∀ t : EuclideanSpace ℝ (Fin m), Var[fun ω => ⟪t, G ω⟫; P] = σ ^ 2 * ‖t‖ ^ 2

end ThickPoints.Ha
