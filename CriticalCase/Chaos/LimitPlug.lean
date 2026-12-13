import CriticalCase.Chaos.Limit
import CriticalCase.Chaos.BarrierPlug

/-!
# CH-EX, unconditional (orchestration step PLUG-6)

The CH-EX results of `CriticalCase/Chaos/Limit.lean` (packet P-MK-CH-EX) with BAR's landed headline
`CriticalCase.Chaos.prob_barrier_compl_le` (`CriticalCase/Chaos/BarrierPlug.lean`, PLUG-2) supplied for `hBAR`:
* the CH-EX plan headline `exists_critMeasure` (docstring and statement verbatim from the CH-EX block of
  `planning/PACKETS-MK.md`);
* every BAR-conditional `…_of` theorem of `Limit.lean`, under the same name minus `_of`, with the same binders after `hBAR`
  and the same conclusion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ}

section Plug

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β : ℝ}

/-- Unconditional `ae_bar_and_liminf_of`.
**(10.4) on every ball, at integer levels, plus Fatou on the survival bound**: almost surely
every `closedBall 0 j` lies under the barrier at some level `n + 1`, `n ∈ ℕ`, and the killed additive masses of every
ball at every level `n + 1` have `liminf = 0` along the integers. -/
theorem ae_bar_and_liminf
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, (∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t →
        0 < ((n : ℝ) + 1) + β * t - bandPathFun P W ω t x) ∧
      ∀ j n : ℕ, liminf (fun k : ℕ => ∫⁻ x in closedBall (0 : Rd d) j,
        ENNReal.ofReal (killedAddDens d β ((n : ℝ) + 1) (bandPathFun P W ω) k x)) atTop = 0 :=
  ae_bar_and_liminf_of prob_barrier_compl_le hβ hβd hW

/-- Unconditional `ae_isVagueNull_of`.
**`A_t → 0` almost surely** (node `MK:thm10.2#additive-vanishes`) (blueprint `ae_isVagueNull`). -/
theorem ae_isVagueNull
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, IsVagueNull d β (bandPathFun P W ω) :=
  ae_isVagueNull_of prob_barrier_compl_le hd hβ hβd hW

/-- **CH-EX headline** (Theorem 10.2 at δ = 0, measurable-family form; BP-CHAOS `FamilyShape`). -/
theorem exists_critMeasure (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W) :
    ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω) := by
  exact exists_critMeasure_of prob_barrier_compl_le d β hd hβ hβd P W hW

/-- Unconditional `ae_good_of`.
The good event of CHAOS §4.8 step 1, for any barrier limits at the integer levels `n + 1`. -/
theorem ae_good
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {ν : ℕ → Ω → Measure (Rd d)}
    (hν : ∀ n : ℕ, ∀ᵐ ω ∂P, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) :
    ∀ᵐ ω ∂P, (∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t →
        0 < ((n : ℝ) + 1) + β * t - bandPathFun P W ω t x) ∧
      (∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) ∧
      IsVagueNull d β (bandPathFun P W ω) :=
  ae_good_of prob_barrier_compl_le hβ hβd hW hν

/-- Unconditional `ae_barrierLimit_le_of`.
**`M ≥ ν^a`** (node `MK:thm10.2#monotone-limit-MX`, last clause; blueprint `ae_barrierLimit_le`):
for every family `M` of critical limits and every almost-sure barrier limit `ν` at a fixed real level `a`. -/
theorem ae_barrierLimit_le
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {a : ℝ} {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) :
    ∀ᵐ ω ∂P, ν ω ≤ M ω :=
  ae_barrierLimit_le_of prob_barrier_compl_le hd hβ hβd hW hM hν

/-- Unconditional `ae_monotone_limit_of`.
**The monotone limit** (node `MK:thm10.2#monotone-limit-MX`, MK l. 1439–1442): almost surely
the barrier limits at the integer heights `n + 1` increase, are dominated by `M`, and `ν^{n+1}(s) → M(s)` for every
set `s`; so `M` is the monotone limit `lim_n ν^{n+1}`. -/
theorem ae_monotone_limit
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {ν : ℕ → Ω → Measure (Rd d)}
    (hν : ∀ n : ℕ, ∀ᵐ ω ∂P, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) :
    ∀ᵐ ω ∂P, Monotone (fun n => ν n ω) ∧ (∀ n, ν n ω ≤ M ω) ∧
      ∀ s : Set (Rd d), Tendsto (fun n => ν n ω s) atTop (𝓝 (M ω s)) :=
  ae_monotone_limit_of prob_barrier_compl_le hβ hβd hW hM hν

/-- Unconditional `ae_localFinite_of`.
**Local finiteness** (node `MK:thm10.2#local-finiteness`, MK l. 1484–1485): almost surely, for
every compact `K` simultaneously, there is an integer level `n + 1` with `ω ∈ E_{n+1}(K)` and `M(K) = ν^{n+1}(K) < ∞`. -/
theorem ae_localFinite
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {ν : ℕ → Ω → Measure (Rd d)}
    (hν : ∀ n : ℕ, ∀ᵐ ω ∂P, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∃ n : ℕ,
      ω ∈ MinkowskiContent.Chaos.barrier P W β ((n : ℝ) + 1) K ∧ M ω K = ν n ω K ∧ M ω K < ⊤ :=
  ae_localFinite_of prob_barrier_compl_le hβ hβd hW hM hν

/-- Unconditional `ae_restrict_eq_of_mem_barrier_of`.
**The restriction identity (10.5) as measures** (node `MK:thm10.2#restriction-identity`, MK l. 1483–1484): for fixed `a > 0` and compact `K`, almost surely on `E_a(K)`, `M|_K = ν^a|_K`, for every family `M` of
critical limits and every almost-sure barrier limit `ν` at level `a`. -/
theorem ae_restrict_eq_of_mem_barrier
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {a : ℝ} (ha : 0 < a) {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) {K : Set (Rd d)} (hK : IsCompact K) :
    ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K → (M ω).restrict K = (ν ω).restrict K :=
  ae_restrict_eq_of_mem_barrier_of prob_barrier_compl_le hd hβ hβd hW hM ha hν hK

/-- Unconditional `ae_integral_eq_harmLim_of_mem_barrier_of`.
**(10.5), `H`-form at Borel tests** (node `MK:thm10.2#restriction-identity`, `M|_K = e^{βa} H^a_∞|_K`): for fixed `a > 0`, compact `K` and bounded Borel `w` vanishing off `K`, almost surely on `E_a(K)`,
`∫ w dM = e^{βa} H^a_∞(w)`, for every `H^a_∞` with `IsHarmLimCrit`. -/
theorem ae_integral_eq_harmLim_of_mem_barrier
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {a : ℝ} (ha : 0 < a) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : IsHarmLimCrit P W β a Hinf) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwb : ∃ C, ∀ x, |w x| ≤ C) (hwK : ∀ x ∉ K, w x = 0) :
    ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K → ∫ x, w x ∂(M ω) = Real.exp (β * a) * Hinf w ω :=
  ae_integral_eq_harmLim_of_mem_barrier_of prob_barrier_compl_le hd hβ hβd hW hM ha hH hK hwm hwb hwK

/-- Unconditional `ae_integral_eq_of_mem_barrier_of`.
**(10.5), `C_c` form** (CubeChaosFacts field `eq105`; blueprint `ae_integral_eq_of_mem_barrier`),
for every family `Hinf` of harmonic limits. -/
theorem ae_integral_eq_of_mem_barrier
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {Hinf : ℝ → (Rd d → ℝ) → Ω → ℝ}
    (hH : ∀ a : ℝ, 0 < a → IsHarmLimCrit P W β a (Hinf a)) :
    ∀ a : ℝ, 0 < a → ∀ K : Set (Rd d), IsCompact K → ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ K → ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K →
        ∫ x, f x ∂(M ω) = Real.exp (β * a) * Hinf a f ω :=
  ae_integral_eq_of_mem_barrier_of prob_barrier_compl_le hd hβ hβd hW hM hH

/-- Unconditional `ae_measure_null_of`.
**Null sets** (node `MK:thm10.2#null-sets`, MK l. 1488–1489; CubeChaosFacts field `null`; blueprint
`ae_measure_null`): a fixed Lebesgue-null `N` (not necessarily measurable) has `M(N) = 0` a.s. -/
theorem ae_measure_null
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {N : Set (Rd d)} (hN : volume N = 0) :
    ∀ᵐ ω ∂P, M ω N = 0 :=
  ae_measure_null_of prob_barrier_compl_le hd hβ hβd hW hM hN

/-- Unconditional `prob_pos_lintegral_of`.
**Positivity** (node `MK:thm10.2#positivity`, MK l. 1489–1490; CubeChaosFacts field `pos`; blueprint
`prob_pos_lintegral`): `P[M(g) > 0] > 0` for every Borel `g ≤ 1` vanishing off a compact set with
`∫ g > 0` (`M ≥ ν^1` and `E ν^1(g) = ∫ g` by (10.6)). -/
theorem prob_pos_lintegral
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {g : Rd d → ℝ≥0∞} {K : Set (Rd d)} (hK : IsCompact K)
    (hg : Measurable g) (hg1 : ∀ x, g x ≤ 1) (hgK : ∀ x ∉ K, g x = 0) (hpos : 0 < ∫⁻ x, g x) :
    0 < P {ω | 0 < ∫⁻ x, g x ∂(M ω)} :=
  prob_pos_lintegral_of prob_barrier_compl_le hd hβ hβd hW hM hK hg hg1 hgK hpos

/-- Unconditional `ae_existsUnique_isCritLimit_of`.
**Existence and uniqueness** (blueprint `ae_existsUnique_isCritLimit`, node `MK:thm10.2#derivative-limit`). -/
theorem ae_existsUnique_isCritLimit
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∃! M : Measure (Rd d), IsCritLimit d β (bandPathFun P W ω) M :=
  ae_existsUnique_isCritLimit_of prob_barrier_compl_le hd hβ hβd hW

/-- Unconditional `thm10_2_of`.
**Theorem 10.2 at `δ = 0`** (node `MK:thm10.2`, MK l. 1422–1490): a measurable, everywhere
locally finite random measure `M` with, almost surely, `D_t → M` and `A_t → 0` vaguely; `M(N) = 0` a.s. for each fixed
Lebesgue-null `N`; `P[M(g) > 0] > 0`; and (10.5) on `E_a(K)`, both as measures (`M|_K = ν^a|_K` for every barrier limit
`ν^a`) and in the `H`-form at bounded Borel tests. -/
theorem thm10_2
    (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W) :
    ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      (∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω)) ∧
      (∀ N : Set (Rd d), volume N = 0 → ∀ᵐ ω ∂P, M ω N = 0) ∧
      (∀ (g : Rd d → ℝ≥0∞) (K : Set (Rd d)), IsCompact K → Measurable g → (∀ x, g x ≤ 1) →
        (∀ x ∉ K, g x = 0) → 0 < ∫⁻ x, g x → 0 < P {ω | 0 < ∫⁻ x, g x ∂(M ω)}) ∧
      (∀ a : ℝ, 0 < a → ∀ ν : Ω → Measure (Rd d), (∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) →
        ∀ K : Set (Rd d), IsCompact K →
          ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K → (M ω).restrict K = (ν ω).restrict K) ∧
      (∀ a : ℝ, 0 < a → ∀ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf →
        ∀ K : Set (Rd d), IsCompact K → ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) →
          (∀ x ∉ K, w x = 0) → ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K →
            ∫ x, w x ∂(M ω) = Real.exp (β * a) * Hinf w ω) :=
  thm10_2_of prob_barrier_compl_le d β hd hβ hβd P W hW

end Plug

end CriticalCase.Chaos
