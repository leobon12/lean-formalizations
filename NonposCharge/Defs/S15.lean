import NonposCharge.Defs.ABAssign
import NonposCharge.Defs.S13

/-!
# Definitions for Section 15: Theorem A

Section 15 passes from the main theorem of the text (normalizer `a_t`, sphere pinning, cutoffs `t → ∞`) to Theorem A of the paper (normalizer `𝔞_ε`, any pinning, `ε ↓ 0`, distances of sets). The notions of the paper are
in `Defs/AB*.lean`.

| text | Lean |
|---|---|
| pinning `p`, `p(h)`; `h^p`, `h^p_t` (`ε = 2^{-t}`); `𝔞_ε` | `pin : Pinning d`, `pin.value`; `S.hp pin`, `S.hcut pin ε`; `S.aeps pin ρ ξ ε` |
| `D_{h^p_t}`, `D_{h^p_t}(A,B)`, `D(C_a,S_b)` | `S.distE pin ξ ε`, `setDist`, `crossT D a b` |
| `a_t^{-1} D_{h^p_t}` | `S.approxP pin ξ ε`, with `t = cutT ε` |
| contact limit metric, Definition 15.2 | `IsContactLimit K ξ D` |
| `r` is inner bad, outer bad for `(D,N,z)`, Definition 15.13 | `InnerBad D N z r`, `OuterBad D N z r` |
| `φ - p(φ)` | `pinShift pin φ` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- `a_t^{-1} D_{h^p_t}` with `ε = 2^{-t}`: the approximate metric of the paper with the normalizer of the text. For `ε ≤ 1` the time `cutT ε` is `log₂(1/ε)`; only the limit `ε ↓ 0` is used. The factor is a positive real number
(`Setup.a_pos`). -/
def Setup.approxP [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) (ω : Ω) : LSC d :=
  ⟨fun p => ENNReal.ofReal (S.a ξ (cutT ε))⁻¹ * S.distE pin ξ ε ω p,
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_plDist ξ (S.hcut pin ε ω).continuous)).lowerSemicontinuous⟩

/-- **Definition 15.2** (`def:contactlimit`). `D` is the metric of Theorem 13.8, as it is used in Section 15: a strong exponential metric with parameters `(ξ,q)`, `q = q(ξ)`, with `a_t^{-1}D_{h_t} → D_h` in probability (`IsLimitMetric`),
such that for every admissible input `η` almost surely `D_η` is locally regular and has the contact property. -/
def IsContactLimit [NeZero d] (K : NoiseKernel d) (ξ : ℝ) (D : Distribution d → LSCMetric (Space d)) : Prop :=
  IsLimitMetric K ξ D ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d),
    IsLGFPlusCont η P → ∀ᵐ ω ∂P, IsLocallyRegular (D (η ω)).toExtMetric ∧ HasContactProperty (D (η ω)).toExtMetric

/-- **Definition 15.13** (`def:levels`), inner: some nonsingular `x` with `N(x-z) = r` has positive `D`-distance from `{y : N(y-z) < r}`. In the text `N` is a norm on `ℝ^d`; here it is a seminorm, and the statements have the hypothesis
`N x = 0 → x = 0`. -/
def InnerBad (D : ExtMetric (Space d)) (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ) : Prop :=
  ∃ x ∈ nonsing D, N (x - z) = r ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, N (y - z) < r → e ≤ D (y, x)

/-- **Definition 15.13** (`def:levels`), outer: some nonsingular `x` with `N(x-z) = r` has positive `D`-distance from `{y : N(y-z) > r}`. -/
def OuterBad (D : ExtMetric (Space d)) (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ) : Prop :=
  ∃ x ∈ nonsing D, N (x - z) = r ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, r < N (y - z) → e ≤ D (y, x)

/-- A test function as a continuous function. -/
def testC (φ : Test d) : C(Space d, ℝ) := ⟨φ, φ.continuous⟩

/-- `φ - p(φ)`: the direction in which the pinned field can be shifted. `p(φ)` is `∫ φ ϱ` or the average of `φ` over the unit sphere, written with `Pinning.value` of the distribution of `φ`. For the sphere `Pinning.value` is a limit, which
exists for continuous functions (`sphereAvg_ofCont`). -/
def pinShift (pin : Pinning d) (φ : Test d) : C(Space d, ℝ) := testC φ - ContinuousMap.const (Space d) (pin.value (ofCont (testC φ)))

end NonposCharge
