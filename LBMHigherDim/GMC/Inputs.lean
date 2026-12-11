import LBMHigherDim.GMC.L2Phase
import GMCTilings.Frozen.Gmc

/-!
# Named inputs of block GMC2 that remain (packet LBM-GMC2; LEAN-COMMON "named input" rule)

Everything else of the packet is proved in `GMC/` (see `planning/reports/LBM-GMC2.md`). The remaining components share one
mathematical step: **identifying the a.s. limit of the Gram–Schmidt martingale with a limit of regularized measures**
(spherical averages for Definition L0.5, GMCTilings' mollifier for `gmc`). The blueprint route (Proposition L1.10's proof) needs
(i) Theorem L1.7 in the `L²` phase for the regularization (`L²` Cauchy property of the regularized Wick masses),
(ii) the conditional-expectation identity `E[M^X_ε(f) | ℱ_n] = (Wick mass of E[X_ε | ℱ_n])(f)` (Gaussian conditioning of
exponentials plus conditional Fubini), (iii) `σ(h) ⊆ ℱ_∞` modulo null sets for every measurable functional of `h` (from (M3),
`IsCovField.aestronglyMeasurable_eval_gs`, by a monotone-class/completion argument), (iv) Lévy's upward theorem. Each input below
is stated exactly as its prototype lemma (or blueprint statement), for one GMC parameter.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- **(N1) Corollary L1.9(a) with Theorem L1.22(b)** (prototype `isGMCOf_canonGMC`): the canonical map is the spherical-average
GMC (Definition L0.5) of every normalized LGF. -/
def CanonIsGMCOfInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsNormalizedLGF h P → IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω)

/-- **(N2) Corollary L1.23 (a)** (prototype `ae_canonGMC_eq_gmc`; bridge to GMCTilings' `gmc`, ruling L14 (2)). -/
def CanonGmcBridgeInput (d : ℕ) (β : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsNormalizedLGF h P → ∀ᵐ ω ∂P, canonGMC β (h ω) = GMCTilings.gmc β (h ω)

/-- **(N3) Theorem L1.7(iii), no atoms**: a.s. `Ψ_α(h)` has no atoms. -/
def CanonNoAtomsInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ x : Rd d, canonGMC α (h ω) {x} = 0

/-- **(N4) Proposition L1.19 (GMC-8), full support**: a.s. `Ψ_α(h)(U) > 0` for every nonempty open `U`. -/
def CanonFullSupportInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ U : Set (Rd d), IsOpen U → U.Nonempty → 0 < canonGMC α (h ω) U

/-- The prototype lemma `isGMCOf_canonGMC`, from the named input (N1). -/
theorem isGMCOf_canonGMC_of_input {α : ℝ} (hin : CanonIsGMCOfInput.{u} d α) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω) :=
  hin hh

/-- The prototype lemma `ae_canonGMC_eq_gmc`, from the named input (N2). -/
theorem ae_canonGMC_eq_gmc_of_input {β : ℝ} (hin : CanonGmcBridgeInput.{u} d β) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, canonGMC β (h ω) = GMCTilings.gmc β (h ω) :=
  hin hh

end LBMHigherDim
