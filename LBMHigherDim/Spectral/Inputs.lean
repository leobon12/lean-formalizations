import LBMHigherDim.Spectral.Basic
import LBMHigherDim.GMC.Ident.Inputs

/-!
# Block SPEC, part 1: the named input that remains open (packet LBM-SPEC1)

`SpecPrereqs d` bundles the three statements that the structural part of Theorem B uses and that are not yet proved in a
landed block (each the EXACT remaining proposition; reasons in `planning/reports/LBM-SPEC1.md`). GMC1's
`CanonL1PhaseInput` (the `L¹` phase of GMC) is taken separately, under its own name.

* `OriginBallBoundInput d α` — blueprint L1, **Lemma A.4** (GMC-7; slice L3's input F3), on the canonical field: a.s., for
  every `ε' > 0` there is `C` with `µ(B(x,r)) ≤ C s^{√(2d) α − ε'} r^{a_α − ε'}` for `s ∈ (0,1]`, `r ∈ (0,s]`, `x ∈ B(0,s)`,
  `a_α = d + α²/2 − √(2d) α`. (Packet LBM-MOM2 left it open; route in its report.)
* `GMCStrictMonoInput d γ` — **Theorem 5.12 (B3)** for `µ_{h,α}` (blueprint L2): a.s., for every start, the clock of the
  LBM measure is strictly increasing. Proved by LBM-ASM (`ae_strictMono_pcafClock hγ (momFieldFacts hd) hL1`,
  `LBM/Increase.lean`, not landed when this packet ran).
* `SpecHeatKernelInput d` — **Proposition 2.5 / Theorem L2A.11 (b)** under Hypothesis L2A.1 (packet LBM-L2A; its statement
  was not on disk): the LBM of a measure satisfying Hypothesis L2A.1 has a Borel heat kernel at every `t > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Lemma A.4** (blueprint L1, GMC-7; slice L3's F3), on the canonical field `(DistRd d, normLGFLaw d)`. -/
def OriginBallBoundInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ᵐ g ∂(normLGFLaw d), ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) s,
    ∀ x ∈ Metric.ball (0 : Euc d) s,
      canonGMC α g (Metric.ball x r) ≤
        ENNReal.ofReal (C * s ^ (Real.sqrt (2 * d) * α - ε') * r ^ ((d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α - ε'))

/-- **Theorem 5.12 (B3)** for the LBM measure `µ_{h,α}` (blueprint L2), on the canonical field. -/
def GMCStrictMonoInput (d : ℕ) (γ : ℝ) : Prop :=
  ∀ᵐ g ∂(normLGFLaw d), ∀ x : Euc d, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (lbmGMC d γ g) b)

/-- **Proposition 2.5** (Theorem L2A.11 (b), blueprint L2A) under Hypothesis L2A.1 (`IsTCMeasure`). -/
def SpecHeatKernelInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsTCMeasure ν → HasHeatKernel (lbmLawFrom ν) ν

/-- **The named input of LBM-SPEC1** (one local input; packet LBM-SPEC1). -/
def SpecPrereqs (d : ℕ) : Prop :=
  (∀ α : ℝ, 0 < α → α < Real.sqrt (2 * d) → OriginBallBoundInput d α) ∧
  (∀ γ : ℝ, Subcritical d γ → GMCStrictMonoInput d γ) ∧
  SpecHeatKernelInput d

end LBMHigherDim
