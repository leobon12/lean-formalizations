import CriticalCase.Chaos.CDFacts
import CriticalCase.Chaos.LimitPlug

/-!
# CH-CD, unconditional (orchestration step PLUG-6)

The CH-EX-conditional results of `CriticalCase/Chaos/CDFacts.lean` (packet P-CD-CH-CD) with CH-EX's plan headline
`CriticalCase.Chaos.exists_critMeasure` (`CriticalCase/Chaos/LimitPlug.lean`, PLUG-6) supplied for `hCHEX`. Each theorem
has the binders of its `…_of` theorem after `hCHEX` and the same conclusion; in particular the CH-CD plan headline
`ae_forall_isCritLimit_add` (`planning/PACKETS-CD.md`, CH-CD block) is delivered at `Ω : Type` with `2 ≤ d` (ruling CR17).

Name: `ae_existsUnique_isCritLimit_of_chex` becomes `ae_existsUnique_isCritLimit_cd`, because the name
`ae_existsUnique_isCritLimit` is taken by CH-EX's (more general: no `IsProbabilityMeasure`) version in `LimitPlug.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ}

section Plug

/-- Unconditional `ae_forall_isCritLimit_add_of`.
**CH-CD headline** (node `ext.chaos.weyl`, contract `ext.chaos.weyl@crit-1`; CD l. 872,
CHAOS §4.8 / §4.1 (g)): on one almost-sure event, simultaneously for every continuous `g`, the critical derivative chaos
of `X + g` is `e^{γ g} μ_X`, i.e. `D_t^{X+g} → e^{γg} M` vaguely. Route: CH-EX gives `A_t → 0` a.s. (`IsVagueNull`),
then CH-DEF's pathwise `IsCritLimit.weyl`. `hd` and `Ω : Type` are GCR-CHCD-1 (ruling CR17). -/
theorem ae_forall_isCritLimit_add
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω)) :
    ∀ᵐ ω ∂P, ∀ g : Rd d → ℝ, Continuous g →
      IsCritLimit d γ (fun t x => bandPathFun P W ω t x + g x)
        ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * g x))) :=
  ae_forall_isCritLimit_add_of exists_critMeasure hd hW hγ hγd hM

/-- Unconditional `ae_isVagueNull_bandPath_of`.
**Ordinary critical chaos vanishes** (node `ext.chaos.ordinary-critical-vanishes`, contract
`ext.chaos.ordinary-critical-vanishes@crit-1`; CD l. 876–877): almost surely `e^{γ H_t(x) − dt} dx → 0` vaguely
(`IsVagueNull`), for the band field of every white noise (so for `X`, for `X − H_n` through the rescaled noise
`wnScale`, and for any other fine field built from a white noise). The IsVagueNull clause of CH-EX's headline. -/
theorem ae_isVagueNull_bandPath
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, IsVagueNull d γ (bandPathFun P W ω) :=
  ae_isVagueNull_bandPath_of exists_critMeasure hd hW hγ hγd

/-- Unconditional `ext_chaos_crit_measure_of`.
**The critical derivative chaos with its positive barrier approximation** (node
`ext.chaos.crit-measure`, contract `ext.chaos.crit-measure@crit-1`; CD l. 869–871, the barrier truncation `Z^L` of
l. 1146): there is a measurable, everywhere locally finite random measure `M` which is almost surely the vague limit of
`(γt − H_t(x)) e^{γH_t(x) − dt} dx` (the mode of convergence is almost sure, real `t → ∞`), and almost surely the only
one; and for every level `a > 0` the barrier truncations `1{alive^a_t} (a + γt − H_t) e^{γH_t − dt} dx` converge
vaguely almost surely to a random measure `Z^a` with `E Z^a(B) = a·|B|` (CH-NU's landed `exists_barrierLimit`). -/
theorem ext_chaos_crit_measure
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω) ∧
        ∀ M' : Measure (Rd d), IsCritLimit d γ (bandPathFun P W ω) M' → M' = M ω) ∧
    ∀ a : ℝ, 0 < a → ∃ Z : Ω → Measure (Rd d), (∀ B : Set (Rd d), MeasurableSet B → Measurable fun ω => Z ω B) ∧
      (∀ᵐ ω ∂P, IsBarrierLimit d γ a (bandPathFun P W ω) (Z ω)) ∧
      ∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, Z ω B ∂P = ENNReal.ofReal a * volume B :=
  ext_chaos_crit_measure_of exists_critMeasure hd hW hγ hγd

/-- Unconditional `ae_existsUnique_isCritLimit_of_chex`.
**Unique critical limit** (the plan's `ae_existsUnique_isCritLimit`, ProbeC statement with
`2 ≤ d`, `Ω : Type`; GCR-CHCD-1): almost surely the critical derivative measures `D_t` have exactly one vague limit.
Named `…_cd` because `ae_existsUnique_isCritLimit` is CH-EX's version (`LimitPlug.lean`, no `IsProbabilityMeasure`). -/
theorem ae_existsUnique_isCritLimit_cd
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, ∃! M : Measure (Rd d), IsCritLimit d γ (bandPathFun P W ω) M :=
  ae_existsUnique_isCritLimit_of_chex exists_critMeasure hd hW hγ hγd

end Plug

end CriticalCase.Chaos
