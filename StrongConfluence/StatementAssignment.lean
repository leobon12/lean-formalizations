import StrongConfluence.StatementGeodesic
import AllChargeCovariance.StatementCheckForms

/-!
# The metric assignment and the hypotheses (M1), (M2), (M3)

`E` is `ℝ^d`: `Space d` for every `d`, and `ℂ` for the planar library. The field, the action of a weight and the lsc extended metrics are the ones of the finished libraries.

| notion | Lean |
|---|---|
| "whole-space log-correlated Gaussian field", covariance on tests of integral zero | `AllChargeCovariance.IsWholeSpaceField h P` |
| smooth compactly supported probability density | `PinDensity E` |
| the field, normalized by setting an average to zero | `IsPinnedField ρ h P` |
| `h + f`, `h + c` | `addF h f`, `addF h (fun _ => c)` |
| `h(z + r·)` | `similar hr z h` |
| `D_h`, a function of the field, with no auxiliary randomness | a function `D` from distributions to `LSCMetric E`, evaluated at `h ω` |
| separating, lsc for the Euclidean topology, extended metric | the type `LSCMetric E` |
| `w · D`, "integrating `w` against `D`-arclength" | `NonposCharge.weyl D w` |
| (M1), (M2), (M3) | `IsExponentialMetric ξ q ρ D` |

**The pin.** One density `ρ` is fixed, and the hypotheses speak only about fields pinned by `ρ`, shifted by deterministic constants and by deterministic test functions. So the hypotheses are as weak as possible, and since `ρ` is
arbitrary the results hold for every pin. Repinning: a second pin `ρ'` changes
`h` by the random constant `-(h,ρ')` and `D` by the factor `e^{-ξ(h,ρ')}`. This rule for random constants is NOT assumed here and does not follow from `add_const`. The conclusion is invariant under such a factor
(`HasStrongConfluence.of_smul`).

**The values of `D`.** `D` is a total function whose values are lsc separating metrics. An assignment which is defined, or has these properties, only almost surely can be changed to any fixed metric elsewhere. This does not touch the clauses:
each evaluates `D` at `h`, `h + c`, `h + f`, `h(z + r·) - m` only, and says "almost surely".

**Probability spaces** are in `Type`, as in the libraries. All clauses are about the law of `h`, and this law lives on the space of distributions, which is in `Type`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric AllChargeCovariance
open scoped Distributions ENNReal

namespace StrongConfluence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- `𝓓'(ℝ^d)`, the real distributions on the whole space. -/
abbrev Dist (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Type _ := 𝓓'((⊤ : Opens E), ℝ)

variable (E) in
/-- A smooth compactly supported probability density `ρ` on `ℝ^d`. -/
structure PinDensity where
  toFun : 𝓓((⊤ : Opens E), ℝ)
  nonneg : ∀ x, 0 ≤ toFun x
  mass : ∫ x, toFun x = 1

/-- **`h` is the whole-space log-correlated Gaussian field, pinned by `ρ`**: the pairings with test functions of integral zero are a centered Gaussian process with covariance `∬ φ(x) ψ(y) log(1/|x-y|)`, and `(h,ρ) = 0` almost surely. These two
clauses determine the law of `h`: `(h,φ) = (h, φ - (∫φ)ρ)`. The norm is the Euclidean one. -/
structure IsPinnedField {Ω : Type*} [MeasurableSpace Ω] (ρ : PinDensity E) (h : Ω → Dist E) (P : Measure Ω) : Prop where
  field : IsWholeSpaceField h P
  pinned : ∀ᵐ ω ∂P, h ω ρ.toFun = 0

/-- `h + f`, for a continuous function `f`. (`Distribution.ofFun` is `ψ ↦ ∫ f ψ` for locally integrable `f`, and `0` otherwise; below `f` is a constant or a test function, so the default value does not occur.) -/
def addF (h : Dist E) (f : E → ℝ) : Dist E := h + Distribution.ofFun ⊤ f volume ⊤

omit [MeasureSpace E] [BorelSpace E] in
/-- `h(z + r·)`, for `r > 0`: `⟨h(z + r·), ψ⟩ = r^{-d} ⟨h, ψ((· - z)/r)⟩`, the composition of `h` with the map `x ↦ r x + z` in the sense of `AllChargeCovariance.compDist`. -/
def similar {r : ℝ} (hr : 0 < r) (z : E) (h : Dist E) : Dist E := compDist (ST.simDiffeo hr z) h

/-- **The hypotheses (M1), (M2), (M3)** on the assignment `h ↦ D_h`, for `ξ > 0`, `q ∈ ℝ` and the pin `ρ`. In each clause `h` is the whole-space field pinned by `ρ`, on any probability space. `q` has no sign, and no
construction of `D`, no completeness, no moments and no locality are assumed. -/
structure IsExponentialMetric (ξ q : ℝ) (ρ : PinDensity E) (D : Dist E → LSCMetric E) : Prop where
  /-- (M1) `D_h` is a measurable metric. The metrics carry the Borel `σ`-algebra of the epigraph topology (encoded as a lower semicontinuous function by its closed epigraph). Up to null sets:
  measurable up to a null set. -/
  measurable : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist E), IsPinnedField ρ h P → AEMeasurable (fun ω => D (h ω)) P
  /-- (M1) "extended length metric": `D_h(x,y)` is the infimum of the `D_h`-lengths of `D_h`-continuous paths from `x` to `y`, for all pairs; `inf ∅ = ∞`. -/
  length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist E), IsPinnedField ρ h P → ∀ᵐ ω ∂P, (D (h ω)).toExtMetric.IsLength
  /-- (M1) Finite rectifiable curves are Euclidean continuous. -/
  curves : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist E), IsPinnedField ρ h P → ∀ᵐ ω ∂P, ∀ (γ : ℝ → E) (a b : ℝ),
    (D (h ω)).toExtMetric.IsCurve γ a b → (D (h ω)).toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b)
  /-- (M1) Almost surely `𝒞_h` is nonempty and is one finite-distance component. Off `𝒞_h` every component is a singleton. -/
  component : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist E), IsPinnedField ρ h P → ∀ᵐ ω ∂P, OneFiniteComponent (D (h ω)).toExtMetric
  /-- (M2) Adding a constant `c` multiplies lengths by `e^{ξc}`, for every deterministic `c`. -/
  add_const : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist E), IsPinnedField ρ h P → ∀ c : ℝ, ∀ᵐ ω ∂P, ∀ x y : E,
    D (addF (h ω) fun _ => c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D (h ω) (x, y)
  /-- (M2) For every deterministic smooth compactly supported `f`, almost surely `D_{h+f} = e^{ξf} · D_h`, for all pairs of points at once. -/
  add_smooth : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist E), IsPinnedField ρ h P → ∀ f : 𝓓((⊤ : Opens E), ℝ), ∀ᵐ ω ∂P, ∀ x y : E,
    D (addF (h ω) f) (x, y) = NonposCharge.weyl (D (h ω)).toExtMetric (fun z => Real.exp (ξ * f z)) (x, y)
  /-- (M3), the scaling rule: for deterministic `z` and `r > 0`, almost surely for all `u`, `v`: `D_h(z+ru, z+rv) = r^{ξq} e^{ξm} D_{h(z+r·)-m}(u,v)`, `m = (h(z+r·), ρ)`. The field on the right is pinned by the same `ρ`. -/
  scaling : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist E), IsPinnedField ρ h P → ∀ (z : E) (r : ℝ) (hr : 0 < r), ∀ᵐ ω ∂P, ∀ u v : E,
    D (h ω) (z + r • u, z + r • v) = ENNReal.ofReal (r ^ (ξ * q) * Real.exp (ξ * similar hr z (h ω) ρ.toFun)) *
      D (addF (similar hr z (h ω)) fun _ => -(similar hr z (h ω) ρ.toFun)) (u, v)

end StrongConfluence
