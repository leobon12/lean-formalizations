import AllChargeCovariance.StatementField
import AllChargeCovariance.StatementInversion
import NonposCharge.Defs.Axioms
import NonposCharge.Defs.Crossing
import SupercriticalLQGUniqueness.Frozen.IsStrongLQGMetric
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent

/-!
# The metric with one fixed normalization, and the assertion of Theorem 1.1

## The charge and the metric for `d ≥ 3`

* `Q̃_d(ψ)`, the set-to-set charge, is `setCharge K ψ` for every sign: the number `NonposCharge.charge K ψ`, which by definition is `PositiveQMetric.annularQ K ψ`. It
  is the only real number `q` with `-(1/n) log₂ Med(T_n) → 1 - ψ q`, `T_n` the crossing of the shell from `∂C_1` to `∂C_2` for the field at cutoff `2^{-n}` (`K` is
  the kernel of the cutoff; the number does not depend on it, `ST.setCharge_kernel`). If it is positive, it is the point-to-point exponent `Q(ψ)` of Theorem 1.2 of
  `PositiveQMetric` (`ST.setCharge_eq_Q`); if it is `≤ 0`, it is the charge `Q̃(ψ)` of Theorem A of `NonposCharge` (`ST.setCharge_eq_charge`), and Theorem A proves for every sign that it is a limit.
* The metric: "Fix one metric normalization". The theorem is stated for EVERY strong assignment `D` with parameters `(ψ, q)`. Strong assignments exist for every `ψ > 0`
  (`ST.exists_isStrongMetric`), and by the uniqueness theorems of the two libraries any two differ by one deterministic factor `c > 0`. So a choice of `D` is a choice of the normalization.

## The two libraries

`IsStrongMetric` is Definition 1.1 of the papers in both cases. The axioms (A1), (A2), (A4) are literally the same in the two libraries. The differences:

1. (A5). At positive charge the axiom is `D(K₁,K₂;U) < ∞` for disjoint nontrivial continua; at charge `≤ 0` this is false for thin continua, and the axiom is
   the weaker one for disjoint closed balls. Here: balls always, continua if `q > 0`. Balls are continua, so for `q > 0` this is the axiom of `PositiveQMetric`.
2. (A3). `NonposCharge.weyl` integrates `e^{ψf}` over paths of finite `D`-length; `ExtMetric.weightedDistOn` (`PositiveQMetric`) admits all `D`-paths and uses lower sums. They agree as soon as `D`-paths are Euclidean
   continuous, which is a consequence of the axioms.

`ST.isStrongMetric_iff_of_nonpos` and `ST.isStrongMetric_iff_of_pos` prove that `IsStrongMetric` is the notion of the library for the sign in question.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal

namespace AllChargeCovariance

/-- **The set-to-set charge `Q̃_d(ψ)`**, `d ≥ 3`, for all `ψ > 0` and with no restriction on its sign. (For `d < 3` or `ψ ≤ 0` Lean's value is `0`; the theorem excludes these.) -/
def setCharge {d : ℕ} (K : NoiseKernel d) (ψ : ℝ) : ℝ := NonposCharge.charge K ψ

/-- **A strong metric assignment with parameters `(ψ, q)`**, `d ≥ 3`, for every sign of `q`: a Borel map `g ↦ D_g` from distributions on `ℝ^d` to lower semicontinuous
separating extended metrics such that for every admissible input `g`: `D_g` is a length metric; the internal metric on `U` is a Borel function of `g|_U`; the Weyl law (2), for all continuous `f` simultaneously; the similarity law (3);
finite distance of disjoint balls in connected open sets, and, if `q > 0`, of disjoint nontrivial continua. -/
structure IsStrongMetric {d : ℕ} (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) : Prop where
  strong : NonposCharge.IsStrongExpMetric ψ q D
  continuum_finite : 0 < q → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution d),
    HigherDimLQGMetric.IsLGFPlusCont g P → ∀ U : Opens (Space d), IsConnected (U : Set (Space d)) →
      ∀ K₁ K₂ : Set (Space d), IsCompact K₁ → IsCompact K₂ → IsConnected K₁ → IsConnected K₂ → K₁.Nontrivial → K₂.Nontrivial →
        K₁ ⊆ U → K₂ ⊆ U → Disjoint K₁ K₂ → ∀ᵐ ω ∂P, (⨅ x ∈ K₁, ⨅ y ∈ K₂, intDist (D (g ω)).toExtMetric U x y) < ∞

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- **The assertion of Theorem 1.1** for a whole-space assignment `g ↦ D_g` on `E = ℝ^d` and a charge `q`. Throughout, `U`, `V` are arbitrary open sets (not necessarily connected), `φ : U → V` is a
deterministic conformal diffeomorphism, `h` is a locally admissible field, on any probability space (in `Type`), and `D_h^U` is any `d` with `IsDomainMetric D P h d`. Equalities are in `[0,∞]`, on one almost sure event
for all pairs of points; the event depends on `D`, `φ` and `h`. -/
structure CoordinateChange (D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E) (q : ℝ) : Prop where
  /-- "Coherent local restriction rules from the construction define its domain metric": a locally admissible field has a domain metric, and it is a Borel function `F` of the field.
  (`F` may depend on the law of the field; the values `F(h)(x,y)` are taken for all pairs at once.) -/
  exists_domainMetric : ∀ {U : Opens E} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)), IsLocallyAdmissible P h →
    ∃ (d : Ω → ExtMetric U) (F : 𝓓'(U, ℝ) → (U × U → ℝ≥0∞)), IsDomainMetric D P h d ∧ Measurable[cylinder U, MeasurableSpace.pi] F ∧
      ∀ᵐ ω ∂P, ∀ p : U × U, d ω p = F (h ω) p
  /-- The domain metric does not depend on choices: any two are almost surely equal. -/
  unique : ∀ {U : Opens E} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)), IsLocallyAdmissible P h →
    ∀ d d' : Ω → ExtMetric U, IsDomainMetric D P h d → IsDomainMetric D P h d' → ∀ᵐ ω ∂P, d ω = d' ω
  /-- `h^φ = h ∘ φ⁻¹ + q log λ_{φ⁻¹}` is a locally admissible field on `V`, so its domain metric is defined. -/
  admissible : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)),
    IsLocallyAdmissible P h → IsLocallyAdmissible P fun ω => confPush q φ (h ω)
  /-- **(4)**: almost surely `D_h^U(x,y) = D_{h^φ}^V(φ(x),φ(y))` for all `x, y ∈ U`. -/
  eq4 : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)),
    IsLocallyAdmissible P h → ∀ (dU : Ω → ExtMetric U) (dV : Ω → ExtMetric V), IsDomainMetric D P h dU →
      IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV → ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y)
  /-- **(5)**: for `h` on `V`, `h ∘ φ + q log λ_φ` is locally admissible on `U` and almost surely `D_{h∘φ + q log λ_φ}^U(x,y) = D_h^V(φ(x),φ(y))` for all `x, y ∈ U`. -/
  eq5 : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(V, ℝ)),
    IsLocallyAdmissible P h → IsLocallyAdmissible P (fun ω => confPull q φ (h ω)) ∧
      ∀ (dU : Ω → ExtMetric U) (dV : Ω → ExtMetric V), IsDomainMetric D P (fun ω => confPull q φ (h ω)) dU →
        IsDomainMetric D P h dV → ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y)
  /-- **(6)**: for `0 ∉ V` and `h` on `V`, with `I(x) = x/|x|²`, the field `h ∘ I - 2q log|·|` on `I⁻¹(V)` is locally admissible and almost surely
  `D_{h∘I - 2q log|·|}^{I⁻¹V}(x,y) = D_h^V(Ix,Iy)` for all `x, y ∈ I⁻¹(V)`. The pole `0` is not in `I⁻¹(V)`. -/
  eq6 : ∀ {V : Opens E} (h0 : (0 : E) ∉ V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(V, ℝ)), IsLocallyAdmissible P h →
    let hI : Ω → 𝓓'(invOpens V h0, ℝ) := fun ω =>
      compDist (inversion V h0) (h ω) + Distribution.ofFun (invOpens V h0) (fun x => -2 * q * Real.log ‖x‖) volume ⊤
    IsLocallyAdmissible P hI ∧ ∀ (dI : Ω → ExtMetric (invOpens V h0)) (dV : Ω → ExtMetric V), IsDomainMetric D P hI dI → IsDomainMetric D P h dV →
      ∀ᵐ ω ∂P, ∀ x y : invOpens V h0, dI ω (x, y) = dV ω (⟨inv0 x, x.2⟩, ⟨inv0 y, y.2⟩)
  /-- "A prescribed countable family can be intersected": (4) for countably many maps `φ_i : U_i → V_i` and fields `h_i` on one probability space, on one event. -/
  countable : ∀ {ι : Type} [Countable ι] {U V : ι → Opens E} (φ : ∀ i, ConformalDiffeo (U i) (V i)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ∀ i, Ω → 𝓓'(U i, ℝ)), (∀ i, IsLocallyAdmissible P (h i)) → ∀ (dU : ∀ i, Ω → ExtMetric (U i)) (dV : ∀ i, Ω → ExtMetric (V i)), (∀ i, IsDomainMetric D P (h i) (dU i)) →
      (∀ i, IsDomainMetric D P (fun ω => confPush q (φ i) (h i ω)) (dV i)) → ∀ᵐ ω ∂P, ∀ i, ∀ x y : U i, dU i ω (x, y) = dV i ω ((φ i).pt x, (φ i).pt y)

end
end AllChargeCovariance
