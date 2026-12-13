import CriticalCase.CD.Radial.InterfacesMark
import CriticalCase.CD.Radial.RootCompletion
import CriticalCase.CD.Radial.EnvProper
import ConformalDimension.Radial.PB12Limit

/-!
# FAM-A: length, properness and Weyl comparison of the critical family (packet P-CD-E-FAM-A)

Plan `planning/PLAN-CD-ENDGAME.md`, step FAM-A (ruling CR28); normative statement `-- STEP FAM-A` of
`planning/drafts/PLAN-CD-ENDGAME/Probe.lean`. Source: CD §5.1, l. 826–835; report P-CD-R11 §1.

**Early start** (rule D-6). The predecessor RCB (`critRootCont : RootCompletion.CritRootContStatement d ξ D`) is not
landed; its probe statement is the hypothesis `hRCB` of `envMetricCritJ_family_of`. Once RCB lands, the unconditional
`envMetricCritJ_family` is `envMetricCritJ_family_of hd hξ hD (critRootCont hd hξ hD)`.

Proof (template: ConformalDimension `Radial/PB12Bridge.lean`, `isEnvMetricFamily_envMetric`).
* From RCB, RC's landed reduction `ae_isMonoCauchy_critCut_of_rootCont` gives, for every `f`, the a.s. Cauchy property
  of the cut-offs `M_n^f = D(h(βω) + critCutW n ω + f)`.
* Termwise Weyl comparison (`weylScale_le_exp_mul` through property (III) at `h(βω)`, `ae_weyl_brownianPart`):
  `ξ f ≤ ξ g + c` gives `M_n^f ≤ e^c M_n^g`; it passes to `limMetric` by CDL's `PB12.limMetric_le_mul` because both
  sequences are `IsMonoCauchy` (`envMetricCrit_le_exp_mul`).
* Properness for every bounded `f` (any bound `c`, not only `c ≤ 1`) is RCP's generic transfer
  `EnvProper.ae_properSpace_limMetric_of_map` with the level-`0` cut-off bound `EnvProper.exists_le_critCut`.
* Length: RC's `ae_isLength_envMetricCrit_of`. The cell-mark metric `envMetricCritJ = J₀ · envMetricCrit(·, 0)` on
  `critGood` (`J₀ > 0`, `jInt_pos_crit`): `ContMetric.isLength_smul`, `PB12.properSpace_smul`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open HigherDimLFPP (Rd)

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

namespace EnvFamily

omit [NeZero d] in
/-- **Deterministic Weyl comparison of critical environment metrics** at an environment where property (III) holds at
`h(βω)` and both cut-off sequences are `IsMonoCauchy`: `ξ f ≤ ξ g + c` gives
`envMetricCrit(ω, f) ≤ e^c envMetricCrit(ω, g)`. -/
theorem envMetricCrit_le_exp_mul {γ : ℝ} {ω : envSpace d}
    (hW : ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ g (D (Field.envField 0 (brownianPart ξ ω))) z w =
        ENNReal.ofReal ((D (addFun (Field.envField 0 (brownianPart ξ ω)) g)).1 (z, w)))
    {f g : C(Rd d, ℝ)}
    (hMf : IsMonoCauchy fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + f)))
    (hMg : IsMonoCauchy fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + g)))
    {c : ℝ} (hfg : ∀ x, ξ * f x ≤ ξ * g x + c) (p : Rd d × Rd d) :
    (envMetricCrit D γ ξ ω f).1 p ≤ Real.exp c * (envMetricCrit D γ ξ ω g).1 p := by
  refine PB12.limMetric_le_mul hMf hMg (Real.exp_pos c).le (fun n q => ?_) p
  have h1 := weylScale_le_exp_mul (ξ := ξ) (D := D (Field.envField 0 (brownianPart ξ ω))) (z := q.1) (w := q.2)
    (f := critCutW γ ξ n ω + f) (g := critCutW γ ξ n ω + g) (c := c) (fun x => by
      simp only [ContinuousMap.add_apply, mul_add]; linarith [hfg x])
  rw [hW, hW, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (ContMetric.nonneg _ _ _))).1 h1

end EnvFamily

open EnvFamily in
/-- **FAM-A, conditional form** (rule D-6; plan PLAN-CD-ENDGAME step FAM-A, probe `-- STEP FAM-A` verbatim as the
conclusion). The extra hypothesis `hRCB` is the probe statement of RCB (`critRootCont`). For `d ≥ 2`, `ξ > 0` and a
strong metric at `(ξ, √(2d))`: the cell-mark metric `envMetricCritJ = J₀ · envMetricCrit(·, 0)` is a.s. a proper
length metric; for every bounded continuous `f` (`|f| ≤ c`), a.s. `J₀ · envMetricCrit(·, f)` and `envMetricCritJ` are
comparable within the factor `e^{ξc}`, and `envMetricCrit(·, f)` is a proper length metric. -/
theorem envMetricCritJ_family_of (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hRCB : RootCompletion.CritRootContStatement d ξ D) :
    (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (envMetricCritJ D ξ ω).IsLength) ∧
    (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (envMetricCritJ D ξ ω).Space) ∧
    (∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ x y : Rd d,
        jInt ξ ω 0 * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).1 (x, y) ≤
            Real.exp (ξ * c) * (envMetricCritJ D ξ ω).1 (x, y) ∧
          (envMetricCritJ D ξ ω).1 (x, y) ≤
            Real.exp (ξ * c) * (jInt ξ ω 0 * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).1 (x, y))) ∧
    (∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).IsLength) ∧
    (∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
        ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).Space) := by
  have hQ : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have hβ := map_brownianPart_critLaw (d := d) (μG := Field.residualLaw d) hξ
  have hP := isProbabilityMeasure_critLaw hξ (Field.residualLaw d)
  have hgood := (ae_critGood_critLaw (d := d) (μG := Field.residualLaw d) hξ).2
  have hW := RootCompletion.ae_weyl_brownianPart hD hβ
  -- the Cauchy property of the cut-offs, for every perturbation (RCB through RC's reduction)
  have hMC : ∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      IsMonoCauchy fun n =>
        D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + f)) :=
    RootCompletion.ae_isMonoCauchy_critCut_of_rootCont hd hξ hD
      (fun _ _ _ hξ' _ => map_brownianPart_critLaw hξ') hRCB
  -- properness for every bounded perturbation (RCP's generic transfer)
  have hprop : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
        ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).Space := by
    intro f c hf
    refine EnvProper.ae_properSpace_limMetric_of_map hd hξ hQ hD (IsProbabilityMeasure.ne_zero _) hβ
      (W := fun n ω => critCutW (Real.sqrt (2 * d)) ξ n ω) ?_ hf
    filter_upwards [hgood] with ω hω
    exact EnvProper.exists_le_critCut hξ hQ 0 hω
  have hlen : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).IsLength :=
    fun f c hf => RootCompletion.ae_isLength_envMetricCrit_of hD hβ f (hMC f) (hprop f c hf)
  have h0 : ∀ z : Rd d, |(0 : C(Rd d, ℝ)) z| ≤ 0 := fun z => by simp
  -- `envMetricCritJ` is the `J₀`-multiple of the unperturbed metric on `critGood`
  have hJeq : ∀ ω (hJ : 0 < jInt ξ ω 0), envMetricCritJ D ξ ω =
      (envMetricCrit D (Real.sqrt (2 * d)) ξ ω 0).smul (jInt ξ ω 0) hJ := fun ω hJ => by
    simp only [envMetricCritJ, hJ, ↓reduceDIte]
  refine ⟨?_, ?_, ?_, hlen, hprop⟩
  · filter_upwards [hgood, hlen 0 0 h0] with ω hω hL
    rw [hJeq ω (jInt_pos_crit hω 0)]
    exact ContMetric.isLength_smul _ hL
  · filter_upwards [hgood, hprop 0 0 h0] with ω hω hPr
    rw [hJeq ω (jInt_pos_crit hω 0)]
    exact PB12.properSpace_smul _ _
  · intro f c hf
    filter_upwards [hgood, hW, hMC 0, hMC f] with ω hω hWω hM0 hMf x y
    have hJ := jInt_pos_crit hω 0
    rw [hJeq ω hJ, ContMetric.smul_apply]
    have h1 := envMetricCrit_le_exp_mul hWω hMf hM0 (c := ξ * c) (fun z => by
      have := (abs_le.1 (hf z)).2
      simp only [ContinuousMap.zero_apply, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left this hξ.le) (x, y)
    have h2 := envMetricCrit_le_exp_mul hWω hM0 hMf (c := ξ * c) (fun z => by
      have := (abs_le.1 (hf z)).1
      simp only [ContinuousMap.zero_apply, mul_zero]
      nlinarith) (x, y)
    constructor
    · calc jInt ξ ω 0 * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).1 (x, y)
          ≤ jInt ξ ω 0 * (Real.exp (ξ * c) * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω 0).1 (x, y)) :=
            mul_le_mul_of_nonneg_left h1 hJ.le
        _ = Real.exp (ξ * c) * (jInt ξ ω 0 * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω 0).1 (x, y)) := by ring
    · calc jInt ξ ω 0 * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω 0).1 (x, y)
          ≤ jInt ξ ω 0 * (Real.exp (ξ * c) * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).1 (x, y)) :=
            mul_le_mul_of_nonneg_left h2 hJ.le
        _ = Real.exp (ξ * c) * (jInt ξ ω 0 * (envMetricCrit D (Real.sqrt (2 * d)) ξ ω f).1 (x, y)) := by ring

end CriticalCase.CD.Radial
