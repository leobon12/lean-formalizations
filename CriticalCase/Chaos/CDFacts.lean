import CriticalCase.Chaos.Vague
import CriticalCase.Chaos.Version
import CriticalCase.Chaos.BarrierPlug
import CriticalCase.Chaos.KilledPlug
import MinkowskiContent.Field.Filtration
import MinkowskiContent.Field.Scaling
import HigherDimLFPP.Field.LawTransfer

/-!
# CH-CD: CD's chaos nodes from the shared critical chaos (packet P-CD-CH-CD, plan `planning/PACKETS-CD.md`)

Source: CD (`source/conformal-dimension-2026-11-23.pdf`) l. 862–877 (§6.1: coarse independence, the critical derivative
chaos, Weyl multiplication, ordinary critical chaos vanishes) and l. 1199–1203 (Prop 7.2: the uniform deficit supremum);
blueprint `blueprint/CHAOS.md` §4.2, §4.3, §4.8 (corollaries). Graph `planning/graph/CD/DEPGRAPH.md`, nodes
`ext.chaos.weyl`, `ext.chaos.crit-measure`, `ext.chaos.ordinary-critical-vanishes`, `cd.s6.1.coarse-independence`,
`cd.prop.7.2#uniform-deficit-sup` (contracts `<node>@crit-1`).

**Early start (plan rule D-6, ruling CR16).** Of the start predecessors, BAR (`CriticalCase/Chaos/BarrierPlug.lean`),
CH-DEF (`Defs.lean`, `Vague.lean`) and CH-VER (`Version.lean`) have landed and are imported. CH-EX has only its
conditional `exists_critMeasure_of` (`Limit.lean`, not imported here). Every theorem below that needs CH-EX takes its plan
headline (`CriticalCase.Chaos.exists_critMeasure`, `planning/PACKETS-MK.md` CH-EX block; the CD card points there) verbatim
as the `Prop`-valued binder `hCHEX`, under a distinct name `…_of`. No node is closed here. The two node theorems whose
inputs have all landed (coarse independence: CH-VER + MinkowskiContent; uniform deficit supremum: BAR) are stated
unconditionally.

Plug-in once CH-EX lands: `hCHEX := exists_critMeasure` (today `exists_critMeasure_of prob_barrier_compl_le` already
has the type of `hCHEX`; rehearsed in `planning/drafts/P-CD-CH-CD/PlugIn.lean`).

**Statement deviation (GCR-CHCD-1, see the report).** CH-EX's plan headline is stated for `2 ≤ d` and `Ω : Type`, as
are BAR's landed headline and the frozen CD root. The ProbeC headline `ae_forall_isCritLimit_add` has `Ω : Type*` and no
`2 ≤ d`; it cannot be derived from CH-EX's headline in that generality. The conditional headline below therefore carries
`(hd : 2 ≤ d)` and `{Ω : Type}`; otherwise the binders and the conclusion are the ProbeC block verbatim.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise simL2)

namespace CriticalCase.Chaos

open ConformalDimension.Chaos (bandT bandField isBandField_bandField)

variable {d : ℕ}

/-! ## 1. The CH-EX corollaries (conditional on CH-EX's plan headline) -/

section CHEX

set_option linter.unusedVariables false in
/-- **CH-CD headline, conditional on CH-EX** (node `ext.chaos.weyl`, contract `ext.chaos.weyl@crit-1`; CD l. 872,
CHAOS §4.8 / §4.1 (g)): on one almost-sure event, simultaneously for every continuous `g`, the critical derivative chaos
of `X + g` is `e^{γ g} μ_X`, i.e. `D_t^{X+g} → e^{γg} M` vaguely. Route: CH-EX gives `A_t → 0` a.s. (`IsVagueNull`),
then CH-DEF's pathwise `IsCritLimit.weyl`. The extra hypothesis `hCHEX` is CH-EX's plan headline verbatim; `hd` and
`Ω : Type` are GCR-CHCD-1. -/
theorem ae_forall_isCritLimit_add_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω)) :
    ∀ᵐ ω ∂P, ∀ g : Rd d → ℝ, Continuous g →
      IsCritLimit d γ (fun t x => bandPathFun P W ω t x + g x)
        ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * g x))) := by
  obtain ⟨M₀, -, -, h₀⟩ := hCHEX d γ hd hγ hγd P W hW
  filter_upwards [hM, h₀] with ω hω h₀ω g hg
  exact IsCritLimit.weyl (continuous_bandPathFun ω) hω h₀ω.2 hg

set_option linter.unusedVariables false in
/-- **Ordinary critical chaos vanishes, conditional on CH-EX** (node `ext.chaos.ordinary-critical-vanishes`, contract
`ext.chaos.ordinary-critical-vanishes@crit-1`; CD l. 876–877): almost surely `e^{γ H_t(x) − dt} dx → 0` vaguely
(`IsVagueNull`), for the band field of every white noise (so for `X`, for `X − H_n` through the rescaled noise
`wnScale`, and for any other fine field built from a white noise). The IsVagueNull clause of CH-EX's headline. -/
theorem ae_isVagueNull_bandPath_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, IsVagueNull d γ (bandPathFun P W ω) := by
  obtain ⟨M₀, -, -, h₀⟩ := hCHEX d γ hd hγ hγd P W hW
  filter_upwards [h₀] with ω h using h.2

set_option linter.unusedVariables false in
/-- **Unique critical limit, conditional on CH-EX** (the plan's `ae_existsUnique_isCritLimit`, ProbeC statement with
`2 ≤ d`, `Ω : Type`; GCR-CHCD-1): almost surely the critical derivative measures `D_t` have exactly one vague limit. -/
theorem ae_existsUnique_isCritLimit_of_chex
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, ∃! M : Measure (Rd d), IsCritLimit d γ (bandPathFun P W ω) M := by
  obtain ⟨M₀, -, -, h₀⟩ := hCHEX d γ hd hγ hγd P W hW
  filter_upwards [h₀] with ω h
  exact ⟨M₀ ω, h.1, fun M' h' => h'.unique h.1⟩

set_option linter.unusedVariables false in
/-- **The critical derivative chaos with its positive barrier approximation, conditional on CH-EX** (node
`ext.chaos.crit-measure`, contract `ext.chaos.crit-measure@crit-1`; CD l. 869–871, the barrier truncation `Z^L` of
l. 1146): there is a measurable, everywhere locally finite random measure `M` which is almost surely the vague limit of
`(γt − H_t(x)) e^{γH_t(x) − dt} dx` (the mode of convergence is almost sure, real `t → ∞`), and almost surely the only
one; and for every level `a > 0` the barrier truncations `1{alive^a_t} (a + γt − H_t) e^{γH_t − dt} dx` converge
vaguely almost surely to a random measure `Z^a` with `E Z^a(B) = a·|B|` (CH-NU's landed `exists_barrierLimit`). -/
theorem ext_chaos_crit_measure_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω) ∧
        ∀ M' : Measure (Rd d), IsCritLimit d γ (bandPathFun P W ω) M' → M' = M ω) ∧
    ∀ a : ℝ, 0 < a → ∃ Z : Ω → Measure (Rd d), (∀ B : Set (Rd d), MeasurableSet B → Measurable fun ω => Z ω B) ∧
      (∀ᵐ ω ∂P, IsBarrierLimit d γ a (bandPathFun P W ω) (Z ω)) ∧
      ∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, Z ω B ∂P = ENNReal.ofReal a * volume B := by
  refine ⟨?_, fun a ha => exists_barrierLimit hd hγ hγd hW ha⟩
  obtain ⟨M₀, hM₀m, hM₀f, h₀⟩ := hCHEX d γ hd hγ hγd P W hW
  refine ⟨M₀, hM₀m, hM₀f, ?_⟩
  filter_upwards [h₀] with ω h
  exact ⟨h.1, fun M' h' => h'.unique h.1⟩

end CHEX

/-! ## 2. Coarse independence (CD l. 862–865; CH-VER + MinkowskiContent (F3), (F4)) -/

section Coarse

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The rescaled noise `W ∘ V_T`, `T u = z + e^{−t₀} u`, carries the band `scales < e^{−t₀}` of `W`: every value of its
band field is measurable for the fine noise `fineSigma t₀`. -/
theorem measurable_bandField_wnScale_fineSigma (hW : IsWhiteNoise P W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d)
    (s : ℝ) (u : Rd d) :
    Measurable[MinkowskiContent.Field.fineSigma P W t₀]
      (bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) s u) := by
  have hW' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t₀)) z
  have hf : simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z (Real.exp_pos (-t₀)) (bandT s u) =
      bandT (t₀ + max s 0) (z + Real.exp (-t₀) • u) - bandT t₀ (z + Real.exp (-t₀) • u) := by
    rw [← ConformalDimension.Chaos.bandT_max_zero s u, simL2_bandT ht₀ (le_max_right s 0)]
  refine HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq (MinkowskiContent.Field.measurable_bandField s u)
    (MinkowskiContent.Field.bandT_sub_mem_wnsNoiseSpace ht₀ (le_add_of_nonneg_right (le_max_right s 0))
      (z + Real.exp (-t₀) • u)) ?_
  have h := (isBandField_bandField hW').ae_eq s u
  rw [← hf]
  exact h

/-- **Coarse independence** (node `cd.s6.1.coarse-independence`, contract `cd.s6.1.coarse-independence@crit-1`;
CD l. 864–865: "the field `(X − H_n)(z + e^{−n}·)` has the law of `X` and is independent of the coarse noise through
time `n`"), for every real `t₀ ≥ 0` and every `z`, in both carriers used downstream. With `W' = W ∘ V_T`,
`T u = z + e^{−t₀} u`, and `𝓕_{t₀}` = `filt P W t₀` (the noise at scales `≥ e^{−t₀}`, completed):
1. *distribution form* (MinkowskiContent): the rescaled fine field `X^{<e^{−t₀}}(z + e^{−t₀}·)` (`fineShift`) has the
   law of `X` (`fieldX`) and generates a σ-algebra independent of `𝓕_{t₀}`;
2. *band form* (CD's coarse processes): `W'` is a white noise; a.s. its band field is the increment
   `H_{t₀+s}(z + e^{−t₀}u) − H_{t₀}(z + e^{−t₀}u)` for all `s ≥ 0`, `u` (CH-VER); the band-field process of `W'` has the
   law of that of `W` on `ℝ × ℝ^d → ℝ` (product σ-algebra); the σ-algebra it generates is independent of `𝓕_{t₀}`;
   and the coarse field `(H_t(x))_{t ≤ t₀}` is `𝓕_{t₀}`-measurable. -/
theorem coarse_independence [NeZero d] (hW : IsWhiteNoise P W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) :
    (P.map (MinkowskiContent.Field.fineShift P W t₀ z) = P.map (MinkowskiContent.Field.fieldX P W) ∧
      Indep (MeasurableSpace.comap (MinkowskiContent.Field.fineShift P W t₀ z) inferInstance)
        (MinkowskiContent.Field.filt P W t₀) P) ∧
    IsWhiteNoise P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ∧
    (∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
      bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) s u ω =
        bandField P W (t₀ + s) (z + Real.exp (-t₀) • u) ω - bandField P W t₀ (z + Real.exp (-t₀) • u) ω) ∧
    P.map (fun ω (p : ℝ × Rd d) =>
        bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) p.1 p.2 ω) =
      P.map (fun ω (p : ℝ × Rd d) => bandField P W p.1 p.2 ω) ∧
    Indep (⨆ p : ℝ × Rd d, MeasurableSpace.comap
        (bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) p.1 p.2) inferInstance)
      (MinkowskiContent.Field.filt P W t₀) P ∧
    (⨆ p : ℝ × Rd d, ⨆ (_ : p.1 ≤ t₀), MeasurableSpace.comap (bandField P W p.1 p.2) inferInstance) ≤
      MinkowskiContent.Field.filt P W t₀ := by
  have hW' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t₀)) z
  have hI := MinkowskiContent.Field.indep_fineSigma_filt hW t₀
  refine ⟨⟨MinkowskiContent.Field.map_fineShift hW ht₀ z,
    indep_of_indep_of_le_left hI (MinkowskiContent.Field.measurable_fineShift_fineSigma hW ht₀ z).comap_le⟩,
    hW', ae_bandField_wnScale hW ht₀ z, ?_, ?_, ?_⟩
  · exact hW'.map_eq_of_ae_eq hW (fun p : ℝ × Rd d => bandT p.1 p.2)
      (X := fun p ω => bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) p.1 p.2 ω)
      (X' := fun p ω => bandField P W p.1 p.2 ω)
      (fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2)
      (fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2)
      (fun p => (isBandField_bandField hW').ae_eq p.1 p.2) (fun p => (isBandField_bandField hW).ae_eq p.1 p.2)
  · refine indep_of_indep_of_le_left hI (iSup_le fun p => ?_)
    exact (measurable_bandField_wnScale_fineSigma hW ht₀ z p.1 p.2).comap_le
  · refine iSup_le fun p => iSup_le fun hp => ?_
    exact (MinkowskiContent.Field.measurable_bandField_filt hW hp p.2).comap_le

end Coarse

/-! ## 3. The uniform deficit supremum by the barrier route (CD l. 1202; BAR) -/

section Deficit

/-- **Uniform deficit supremum at criticality** (node `cd.prop.7.2#uniform-deficit-sup`, contract
`cd.prop.7.2#uniform-deficit-sup@crit-1`; CD l. 1202: "`sup_{x ∈ K, t ≥ 0}(H_t(x) − Qt) < ∞` a.s."), by the barrier route
(CHAOS §4.3, CH-BAR) instead of Lemma 6.1: almost surely, for every compact `K`, there is an integer `a` with
`H_t(x) − γt < a` for all `x ∈ K`, `t ≥ 0`; in particular the set `{H_t(x) − γt : x ∈ K, t ≥ 0}` is bounded above.
One almost-sure event for all compacts (BAR's `ae_forall_compact_barrier`). -/
theorem ae_forall_compact_deficit_bddAbove [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K →
      (∃ a : ℕ, ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → bandField P W t x ω - γ * t < a) ∧
      BddAbove ((fun p : ℝ × Rd d => bandField P W p.1 p.2 ω - γ * p.1) '' (Ici 0 ×ˢ K)) := by
  filter_upwards [ae_forall_compact_barrier hγ hγd hW] with ω hω K hK
  obtain ⟨a, ha⟩ := hω K hK
  have h : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → bandField P W t x ω - γ * t < a := fun x hx t ht => by
    have := ha x hx t ht
    unfold MinkowskiContent.Filtration.height at this
    linarith
  refine ⟨⟨a, h⟩, ⟨a, ?_⟩⟩
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  exact (h p.2 hp2 p.1 hp1).le

end Deficit

end CriticalCase.Chaos
