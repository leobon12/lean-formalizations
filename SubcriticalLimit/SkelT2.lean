import SubcriticalLimit.SkelT1
import SubcriticalLimit.Cn2Full

/-!
# The statements `StB00` to `StB07` of the proof of Theorem B: statements

| steps | place in the paper |
|---|---|
| `StB00`, `StB01` | continuity in the parameter at `c`, in place of Sections 5 to 8 |
| `StB02`, `StB03`, `StB04` | common modulus (9.2), Section 9 |
| `B05Epigraph` (`B05Epigraph.lean`) | end of Section 9 |
| `StB06` | Section 10 |
| `StB07` | (1.3) and (1.4) for all real parameters |

**`StB00`** is the main theorem of the library `ChargeContinuity` for `d ≥ 3`: `ChargeContinuity.Proofs.exists_canonical_normalized` and `ChargeContinuity.Proofs.canonical_continuous_modification`. Its words are repeated here in the namespace `CC`,
literally up to the following points; `Bridge.lean` derives `StB00a`, `StB00` from the library:
* `ChargeContinuity.Distr d` is `𝓓'((⊤ : Opens (Space d)), ℝ)`, which is `Distribution d` by definition;
* `IsCanonicalMetric ψ d q D` for `d ≥ 3` is by its constructor `higher`: `∃ K, q = setCharge K ψ ∧ IsStrongMetric ψ (setCharge K ψ) D`; `setCharge` does not depend on `K` (`AllChargeCovariance.ST.setCharge_kernel`), so one `K` is fixed here;
* `IsSpherePinnedField h P` is `IsNormalizedLGF h P` (`AllChargeCovariance.ST.isWholeSpaceField_iff_LGF`);
* the clauses `measurable` and `length` of `IsContinuousModification` are not used and are left out.

**The family.** `EpiFam D`: `D ζ` is a strong metric for every `ζ ∈ (0, c]` and almost surely `D ζ h → D c h` in the epigraph topology as `ζ → c` through the rational numbers below `c`. `StB01` says that there is one.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric setCharge)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ContMetric)
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf)
open scoped NNReal ENNReal

namespace SubcriticalLimit.Skel

/-! ### The words of `ChargeContinuity` -/

namespace CC
variable {d : ℕ}

/-- `ChargeContinuity.cube` -/
def cube (d : ℕ) (r : ℝ) : Set (Space d) := {x | ∀ i, |x i| ≤ r}

/-- `ChargeContinuity.rho` -/
def rho (d : ℕ) : ℝ := 1 / (200 * √d)

/-- `ChargeContinuity.shellCrossing` -/
def shellCrossing (D : LSCMetric (Space d)) : ℝ≥0∞ := ⨅ x ∈ cube d (rho d), ⨅ y ∈ frontier (cube d (2 * rho d)), D (x, y)

/-- `ChargeContinuity.lowerMedian` -/
def lowerMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ≥0∞) : ℝ≥0∞ := sInf {a | 1 / 2 ≤ P {ω | Y ω ≤ a}}

/-- `ChargeContinuity.IsNormalized`, the normalization (N) -/
def IsNormalized (D : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → lowerMedian P (fun ω => shellCrossing (D (h ω))) = 1

/-- `ChargeContinuity.LscConverges` -/
structure LscConverges (Dn : ℕ → LSCMetric (Space d)) (D : LSCMetric (Space d)) : Prop where
  lower : ∀ (x y : Space d) (xn yn : ℕ → Space d), Tendsto xn atTop (𝓝 x) → Tendsto yn atTop (𝓝 y) → D (x, y) ≤ liminf (fun n => Dn n (xn n, yn n)) atTop
  recovery : ∀ x y : Space d, ∃ xn yn : ℕ → Space d, Tendsto xn atTop (𝓝 x) ∧ Tendsto yn atTop (𝓝 y) ∧ Tendsto (fun n => Dn n (xn n, yn n)) atTop (𝓝 (D (x, y)))

/-- `ChargeContinuity.LscContinuous` -/
def LscContinuous (M : ℝ → LSCMetric (Space d)) : Prop :=
  ∀ (ψn : ℕ → ℝ) (ψ : ℝ), (∀ n, 0 < ψn n) → 0 < ψ → Tendsto ψn atTop (𝓝 ψ) → LscConverges (fun n => M (ψn n)) (M ψ)

/-- the clauses `modification` and `continuous` of `ChargeContinuity.IsContinuousModification` -/
structure IsContinuousModification (D : ℝ → Distribution d → LSCMetric (Space d)) (Dhat : Distribution d → ℝ → LSCMetric (Space d)) : Prop where
  modification : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ ψ : ℝ, 0 < ψ → ∀ᵐ ω ∂P, ∀ x y : Space d, Dhat (h ω) ψ (x, y) = D ψ (h ω) (x, y)
  continuous : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, LscContinuous (Dhat (h ω))

end CC

/-! ### The parameters below `c` -/

/-- the rational numbers below `c` -/
def ratBelow (d : ℕ) : Set ℝ := range ((↑) : ℚ → ℝ) ∩ Iio (zetaC d)

/-- `ℚ ∩ [c - a, c)` -/
def ratIn (d : ℕ) (a : ℝ) : Set ℝ := range ((↑) : ℚ → ℝ) ∩ Ico (zetaC d - a) (zetaC d)

/-- `ζ → c` through the rational numbers below `c` -/
abbrev ratF (d : ℕ) : Filter ℝ := 𝓝[ratBelow d] (zetaC d)

/-- a family of strong metrics with epigraph convergence at `c` along the rational numbers -/
structure EpiFam {d : ℕ} (D : ℝ → Distribution d → LSCMetric (Space d)) : Prop where
  strong : ∀ ζ ∈ Ioc 0 (zetaC d), IsStrongMetric ζ (Q d ζ) (D ζ)
  conv : ∀ᵐ g ∂normLGFLaw d, Tendsto (fun ζ => D ζ g) (ratF d) (𝓝 (D (zetaC d) g))

variable (d : ℕ) [NeZero d]

/-- **`StB00`, existence** (`ChargeContinuity.exists_canonical_normalized`, `d ≥ 3`) -/
def StB00a : Prop := ∀ K : NoiseKernel d, ∃ D : ℝ → Distribution d → LSCMetric (Space d), ∀ ψ : ℝ, 0 < ψ → IsStrongMetric ψ (setCharge K ψ) (D ψ) ∧ CC.IsNormalized (D ψ)

/-- **`StB00`** (`ChargeContinuity.canonical_continuous_modification`, `d ≥ 3`) -/
def StB00 : Prop := ∀ (K : NoiseKernel d) (D : ℝ → Distribution d → LSCMetric (Space d)), (∀ ψ : ℝ, 0 < ψ → IsStrongMetric ψ (setCharge K ψ) (D ψ)) → (∀ ψ : ℝ, 0 < ψ → CC.IsNormalized (D ψ)) →
  ∃ Dhat : Distribution d → ℝ → LSCMetric (Space d), CC.IsContinuousModification D Dhat

/-- **`StB01` Epigraph convergence at `c`** -/
def StB01 : Prop := ∃ D : ℝ → Distribution d → LSCMetric (Space d), EpiFam D

/-- **`StB02` Middle of an edge.** `N` and `A₁` are chosen before `r`; `a` after `r` (for large `r` take the `a` of `min r (1/4)`). The edge leads from `0` to `u`, `|u|₁ = 1`; `p_j = (j/N) u`. -/
def StB02 : Prop := ∀ (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)), EpiFam D → ∀ ε : ℝ, 0 < ε →
  ∃ (A₁ : ℝ) (N : ℕ), 0 < A₁ ∧ 0 < N ∧ ∀ r : ℝ, 0 < r → ∃ a : ℝ, 0 < a ∧ a ≤ zetaC d / 2 ∧ ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ ENNReal.ofReal ε ∧
    ∀ ω ∈ E, ∀ ζ ∈ ratIn d a, ∀ u : Zd d, LAdj 0 u → ∀ j < N, ∃ x y : Space d, x ∈ cbox (((j : ℝ) / N) • latPt 1 u) r ∧ y ∈ cbox ((((j + 1 : ℕ) : ℝ) / N) • latPt 1 u) r ∧
      intDist (D ζ (S.Hfine ω)).toExtMetric (cbox 0 2) x y ≤ ENNReal.ofReal (A₁ / N)

/-- **`StB03` Absorption.** `a` and `A` do not depend on the noise `S`: `pE` is the same for all Setups with the same kernel (`A01.pE_eq`). -/
def StB03 : Prop := ∀ (K : NoiseKernel d) (D : ℝ → Distribution d → LSCMetric (Space d)), EpiFam D → ∀ p₀ : ℝ, 0 < p₀ → ∃ a A : ℝ, 0 < a ∧ a ≤ zetaC d / 2 ∧ 0 < A ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), pE S D (ratIn d a) A ≤ ENNReal.ofReal p₀

/-- **`StB04` Common modulus** for the rational parameters near `c`; `a` depends on `θ` only (and on the family), it is deterministic. -/
def StB04 : Prop := ∀ D : ℝ → Distribution d → LSCMetric (Space d), EpiFam D → ∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), ∃ a : ℝ, 0 < a ∧ a < zetaC d ∧
  ∀ᵐ g ∂normLGFLaw d, ∀ R : ℕ, ∃ C : ℝ, ∀ ζ ∈ ratIn d a, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
    D ζ g (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))

/-- **`StB06` Normalization.** `m(ζ) = Cn2.med (D ζ)`, the lower median of `D^ζ_h(0,e₁)`. `Dhat` is any modification of the median-one metrics. -/
def StB06 : Prop := ∀ D : ℝ → Distribution d → LSCMetric (Space d), EpiFam D → ∀ Dhat : ℝ → Distribution d → ContMetric d, IsModification d Dhat →
  0 < (Cn2.med (D (zetaC d))).toReal ∧ Tendsto (fun ζ => (Cn2.med (D ζ)).toReal) (ratF d) (𝓝 (Cn2.med (D (zetaC d))).toReal) ∧
  (∀ ζ ∈ Ioc 0 (zetaC d), 0 < (Cn2.med (D ζ)).toReal ∧ ∀ᵐ g ∂normLGFLaw d, ∀ x y : Space d, D ζ g (x, y) = ENNReal.ofReal ((Cn2.med (D ζ)).toReal * (Dhat ζ g).1 (x, y))) ∧
  ∀ᵐ g ∂normLGFLaw d, ∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (Dhat ζ g) (Dhat (zetaC d) g)) (ratF d) (𝓝 0)

/-- **`StB07` All real parameters**: the clauses `limit` and `modulus` of Theorem B, with deterministic `ε(θ)`. -/
def StB07 : Prop := ∀ Dhat : ℝ → Distribution d → ContMetric d, IsModification d Dhat →
  (∀ᵐ g ∂normLGFLaw d, ∀ ζ₀ ∈ Ioo 0 (zetaC d), ∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (Dhat ζ g) (Dhat ζ₀ g)) (𝓝 ζ₀) (𝓝 0)) →
  ∃ ε : ℝ → ℝ, (∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), 0 < ε θ ∧ ε θ < zetaC d) ∧ ∀ᵐ g ∂normLGFLaw d,
    (∀ K : Set (Space d), IsCompact K → Tendsto (fun ζ => supDiff K (Dhat ζ g) (Dhat (zetaC d) g)) (𝓝[<] zetaC d) (𝓝 0)) ∧
    ∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ, ∀ ζ ∈ Icc (zetaC d - ε θ) (zetaC d), ∀ x ∈ K, ∀ y ∈ K,
      0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → (Dhat ζ g).1 (x, y) ≤ C * Real.log (1 / ‖x - y‖) ^ (-θ)

end SubcriticalLimit.Skel
