import CriticalCase.Chaos.Decomp
import CriticalCase.Chaos.LimitPlug

/-!
# CH-DEC, unconditional (orchestration step PLUG-6)

The CH-EX-conditional results of `CriticalCase/Chaos/Decomp.lean` (packet P-CD-CH-DEC) with CH-EX's plan headline
`CriticalCase.Chaos.exists_critMeasure` (`CriticalCase/Chaos/LimitPlug.lean`, PLUG-6) supplied for `hCHEX`. Each theorem
has the binders of its `…_of` theorem after `hCHEX` and the same conclusion, under the same name minus `_of`; in particular
the CH-DEC plan headline `ae_decomp` (`planning/PACKETS-CD.md`, CH-DEC block) is delivered at `Ω : Type` with `2 ≤ d`
(ruling CR17).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

section Plug

/-- Unconditional `ae_decomp_of`.
**CH-DEC headline** (node theorem of `cd.eq.6.2` in window form; CD l. 862–877, CHAOS §4.11):
for `t₀ ≥ 0` and `z`, if `M` is a.s. the critical limit of `X` and `M'` a.s. that of `X − H_{t₀}` read in the window
`T u = z + e^{−t₀} u` (noise `wnScale W e^{−t₀} z`), then a.s. `M = T_*(e^{γH_{t₀}∘T − 2dt₀} M')`. Route: CH-VER
(`ae_bandField_wnScale`) + CH-DEF (`IsCritLimit.rescale`) + the IsVagueNull clause of CH-EX for the white noise
`wnScale W e^{−t₀} z` (as in CH-CD's `ae_isVagueNull_bandPath_of`) + uniqueness of vague limits.
`hd` and `Ω : Type` follow CR17 (GCR-CHCD-1). Otherwise the binders and the conclusion are the ProbeC block verbatim. -/
theorem ae_decomp
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {M : Ω → Measure (Rd d)} (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) {M' : Ω → Measure (Rd d)}
    (hM' : ∀ᵐ ω ∂P, IsCritLimit d γ
      (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω)) :
    ∀ᵐ ω ∂P, M ω = Measure.map (fun u => z + Real.exp (-t₀) • u)
      ((M' ω).withDensity fun u => ENNReal.ofReal
        (Real.exp (γ * ConformalDimension.Chaos.bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀))) :=
  ae_decomp_of exists_critMeasure hd hW hγ hγd hM ht₀ z hM'

/-- Unconditional `cd_eq_6_2_of`.
**Node theorem `cd.eq.6.2`** (contract `cd.eq.6.2@crit-1`; CD l. 872–877): at `γ = γ_c`,
a.s. `μ_X(dx) = e^{γ_c H_n(x) − dn} μ_{X−H_n}(dx)` exactly (the extra derivative term is zero), for each fixed
`n = t₀ ≥ 0`. Here `μ_X = M` (critical limit of `X`) and `μ_{X−H_n} = e^{−dn} T_* M'` is the critical chaos of `X − H_n`
in the coordinates of `ℝ^d`, with `M'` its critical limit read in the window `T u = z + e^{−n} u` (any `z`; the window
form is `ae_decomp`). -/
theorem cd_eq_6_2
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {M : Ω → Measure (Rd d)} (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) {M' : Ω → Measure (Rd d)}
    (hM' : ∀ᵐ ω ∂P, IsCritLimit d γ
      (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω)) :
    ∀ᵐ ω ∂P, M ω =
      (ENNReal.ofReal (Real.exp (-(d * t₀))) • (M' ω).map (fun u => z + Real.exp (-t₀) • u)).withDensity
        fun x => ENNReal.ofReal (Real.exp (γ * bandField P W t₀ x ω - d * t₀)) :=
  cd_eq_6_2_of exists_critMeasure hd hW hγ hγd hM ht₀ z hM'

/-- Unconditional `exists_critMeasure_fineSigma_of`.
**Second deliverable: a fine-noise measurable version of `μ_{X−H_{t₀}}`** (CHAOS §4.11,
"Independence"). There is a family `M'` of critical limits of the band field of `W' = wnScale W e^{−t₀} z` that is
measurable for the completed fine noise `fineSigma P W t₀` (scales `< e^{−t₀}`). Witness: `M' ω = vagueLim (D⁺_k(ω))`,
`D⁺_k(dx) = (γk − H'_k)⁺ e^{γH'_k − dk} dx`. It is `fineSigma`-measurable because every `H'_k(u)` is
(CH-CD's `measurable_bandField_wnScale_fineSigma`) and `LBMHigherDim.measurable_vagueLim` applies. It is a.s. a critical
limit by CH-EX for `W'` (critical limit + `IsVagueNull`) and BAR (`ae_forall_compact_barrier` for `W'`), through
`isCritLimit_vagueLim_of_isCritLimit`. ProbeC block verbatim up to `hd` and `Ω : Type` (CR17). -/
theorem exists_critMeasure_fineSigma
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) :
    ∃ M' : Ω → Measure (Rd d), Measurable[MinkowskiContent.Field.fineSigma P W t₀] M' ∧
      ∀ᵐ ω ∂P, IsCritLimit d γ
        (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω) :=
  exists_critMeasure_fineSigma_of exists_critMeasure hd hW hγ hγd ht₀ z

/-- Unconditional `exists_critMeasure_fineSigma_indep_of`.
**Independence of `μ_{X−H_{t₀}}` from the coarse field** (CD l. 862–864, CHAOS §4.11): the
`fineSigma`-measurable version of `exists_critMeasure_fineSigma` is independent of `𝓕_{t₀}` (`filt P W t₀`, the noise of
scales `≥ e^{−t₀}`), by MinkowskiContent's (F4) `Field.indep_fineSigma_filt`. -/
theorem exists_critMeasure_fineSigma_indep
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) :
    ∃ M' : Ω → Measure (Rd d), Measurable[MinkowskiContent.Field.fineSigma P W t₀] M' ∧
      (∀ᵐ ω ∂P, IsCritLimit d γ
        (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω)) ∧
      Indep (MeasurableSpace.comap M' inferInstance) (MinkowskiContent.Field.filt P W t₀) P :=
  exists_critMeasure_fineSigma_indep_of exists_critMeasure hd hW hγ hγd ht₀ z

end Plug

end CriticalCase.Chaos
