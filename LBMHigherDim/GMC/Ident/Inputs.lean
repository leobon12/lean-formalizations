import LBMHigherDim.GMC.Ident.NoAtoms

/-!
# The four named inputs of `GMC/Inputs.lean` (packet LBM-GMC2B)

* **(N2) `canonGmcBridgeInput`**: proved on its whole intended range (`d ≥ 3`, `β² + 2 < d`, Corollary L1.23 (a)); the
  prototype lemma `ae_canonGMC_eq_gmc` with its exact hypotheses is `ae_canonGMC_eq_gmc'`.
* **(N1) `canonIsGMCOfInput`, (N3) `canonNoAtomsInput`, (N4) `canonFullSupportInput`**: proved in the `L²` phase
  `α² < d` (every `d ≥ 2`). For `d ≥ 3` this contains every GMC parameter on the path of the targets (`α < ā(d)` gives
  `α² < 2 < d`, blueprint L1 "Phases"); for `d = 2` it is `|α| < √2`.
* The `L¹` phase `d ≤ α² < 2d` (needed only for `d = 2`, `α ∈ [√2, 2)`) is the named input `CanonL1PhaseInput d α`
  (Theorem L1.7 steps 1–5: good events, Cameron–Martin tilting, truncated second moments). The subcritical forms
  `*_of_subcritical` and the prototype form `isGMCOf_canonGMC'` follow from it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- **(N1) in the `L²` phase**: the canonical map is the spherical-average GMC (Definition L0.5) of every normalized LGF
(Corollary L1.9 (a), Theorem L1.22 (b)), for `d ≥ 2` and `α² < d`. -/
theorem canonIsGMCOfInput (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : CanonIsGMCOfInput.{u} d α :=
  canonIsGMCOfInput_of_sq_lt hd hα

/-- **(N2)**: on GST's range the canonical map agrees a.s. with `GMCTilings.gmc` (Corollary L1.23 (a)). -/
theorem canonGmcBridgeInput (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) : CanonGmcBridgeInput.{u} d β :=
  canonGmcBridgeInput_of hd hβ

/-- **(N3) in the `L²` phase**: a.s. `Ψ_α(h)` has no atoms (Theorem L1.7 (iii)), for `d ≥ 2` and `α² < d`. -/
theorem canonNoAtomsInput (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : CanonNoAtomsInput.{u} d α :=
  canonNoAtomsInput_of_sq_lt hd hα

/-- **(N4) in the `L²` phase**: a.s. `Ψ_α(h)(U) > 0` for every nonempty open `U` (Proposition L1.19, GMC-8), for
`d ≥ 2` and `α² < d`. -/
theorem canonFullSupportInput (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : CanonFullSupportInput.{u} d α :=
  canonFullSupportInput_of_sq_lt hd hα

/-- **Named input: the `L¹` phase of Theorem L1.7** (`d ≤ α² < 2d`; on the targets' path only `d = 2`,
`α ∈ [√2, 2)`). The `L²` arguments of this packet (second moments) do not apply there; the blueprint's proof (steps 1–5:
good events `{h_{e^{-n}}(x) ≤ ᾱ n}`, Cameron–Martin tilting, uniform convergence of tilted Gaussian probabilities,
truncated second moments) is not formalized. -/
def CanonL1PhaseInput (d : ℕ) (α : ℝ) : Prop :=
  CanonIsGMCOfInput.{u} d α ∧ CanonNoAtomsInput.{u} d α ∧ CanonFullSupportInput.{u} d α

/-- (N1) for every subcritical parameter, from the `L¹`-phase input. -/
theorem canonIsGMCOfInput_of_subcritical (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{u} d α) :
    CanonIsGMCOfInput.{u} d α := by
  rcases lt_or_ge (α ^ 2) d with h | h
  · exact canonIsGMCOfInput hd h
  · exact (hL1 h).1

/-- (N3) for every subcritical parameter, from the `L¹`-phase input. -/
theorem canonNoAtomsInput_of_subcritical (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{u} d α) :
    CanonNoAtomsInput.{u} d α := by
  rcases lt_or_ge (α ^ 2) d with h | h
  · exact canonNoAtomsInput hd h
  · exact (hL1 h).2.1

/-- (N4) for every subcritical parameter, from the `L¹`-phase input. -/
theorem canonFullSupportInput_of_subcritical (hd : 2 ≤ d) {α : ℝ}
    (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{u} d α) : CanonFullSupportInput.{u} d α := by
  rcases lt_or_ge (α ^ 2) d with h | h
  · exact canonFullSupportInput hd h
  · exact (hL1 h).2.2

/-- **The prototype lemma `ae_canonGMC_eq_gmc`** (statement verbatim; no input). -/
theorem ae_canonGMC_eq_gmc' (hd : 3 ≤ d) {β : ℝ} (_hβ : 0 < β) (hβ' : β ^ 2 + 2 < d) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, canonGMC β (h ω) = GMCTilings.gmc β (h ω) :=
  canonGmcBridgeInput hd hβ' hh

/-- **The prototype lemma `isGMCOf_canonGMC`** (statement verbatim, plus the `L¹`-phase input, used only when
`α² ≥ d`). -/
theorem isGMCOf_canonGMC' (hd : 2 ≤ d) {α : ℝ} (_hα : 0 < α) (_hα' : α < Real.sqrt (2 * d))
    (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{u} d α) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω) :=
  canonIsGMCOfInput_of_subcritical hd hL1 hh

/-- **The prototype lemma `isGMCOf_canonGMC` in the `L²` phase** (no input). -/
theorem isGMCOf_canonGMC_of_sq_lt (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω) :=
  canonIsGMCOfInput hd hα hh

end LBMHigherDim
