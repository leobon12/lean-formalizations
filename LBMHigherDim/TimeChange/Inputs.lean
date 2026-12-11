import LBMHigherDim.TimeChange.Semigroup

/-!
# Hypothesis L2A.1 and the named inputs of block TC (part a)

* `IsTCMeasure ν`: Hypothesis L2A.1 in the prototype's form (`IsKatoPB ν` and, for every start, `P_x`-a.s. strict increase
  and divergence of `pcafClock ν`; `2 ≤ d` is a separate hypothesis everywhere).
* Named inputs (the exact remaining propositions; mathematical reasons in `planning/reports/LBM-TC.md`):
  - `LBMStartContinuityInput d`: weak continuity of `x ↦ Law_{P_x}(X)` on the path space (Theorem L2.16(c)); needs the
    start-continuity (B5) of `(B, F)`, i.e. Theorem L2.10(e) (stability) and (g) (translation) of block PCAF (not on disk),
    and the continuous-mapping step through `(ω, F) ↦ ω ∘ F⁻¹`;
  - `LBMSymmetryInput d`: `µ`-symmetry of `(P_t)` (Proposition L2.17); needs Theorem L2.10(h) (reversal) and Lemma L2.12
    (Revuz identity for path functionals) of block PCAF;
  - `LBMStrongFellerInput d`: the strong Feller property of the resolvent (Theorem L2.18); needs Lemma L2.15 (small times,
    uniformly; block PCAF) and the coupling Lemma 5.13.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Hypothesis L2A.1** (prototype form): `ν ∈ 𝒦_pb`, and from every start the clock increases strictly and diverges
`P_x`-a.s. (`P_x(Λ) = 1` is Theorem L2.10(b)). -/
def IsTCMeasure (ν : Measure (Euc d)) : Prop :=
  IsKatoPB ν ∧ ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)

/-- Named input: Theorem L2.16(c), the weak continuity of `x ↦ Law_{P_x}(X)` (local-uniform topology). -/
def LBMStartContinuityInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsTCMeasure ν →
    ∀ F : BoundedContinuousFunction (PathSpace d) ℝ, Continuous fun x => ∫ p, F p ∂(lbmLawFrom ν x)

/-- Named input: Proposition L2.17, the `ν`-symmetry of the Liouville semigroup. -/
def LBMSymmetryInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsTCMeasure ν → IsSymmetricFamily (lbmLawFrom ν) ν

/-- Named input: Theorem L2.18, the strong Feller property of the Liouville resolvent. -/
def LBMStrongFellerInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsTCMeasure ν → HasStrongFellerResolvent (lbmLawFrom ν)

/-- **Theorem L2.16(c)** (`IsFellerFamily`), from the start-continuity input; every other clause is proved here
(probability laws: `isProbabilityMeasure_lbmLawFrom`; `P_t C_b ⊆ C_b`: `continuous_integral_eval_of`;
`P_t f(x) → f(x)`: `tendsto_integral_lbmLawFrom_zero`). -/
theorem isFellerFamily_lbmLawFrom (hd : 2 ≤ d) (hcont : LBMStartContinuityInput d) {ν : Measure (Euc d)}
    (hν : IsTCMeasure ν) : IsFellerFamily (lbmLawFrom ν) := by
  have := hν.1.1
  exact ⟨isProbabilityMeasure_lbmLawFrom hd hν.1 hν.2, hcont ν hν,
    continuous_integral_eval_of (hcont ν hν), tendsto_integral_lbmLawFrom_zero hd hν.1 hν.2⟩

end LBMHigherDim
