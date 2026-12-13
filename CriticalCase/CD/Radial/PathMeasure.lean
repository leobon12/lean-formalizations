import ConformalDimension.Radial.Cocycles
import CriticalCase.CD.Radial.CritLaw
import CriticalCase.Prob.InversePalm
import MinkowskiContent.Filtration.Brownian

/-!
# R3b: `N₀ = (ξ/2) J₀ · P_*` is `envFlow`-invariant (CD-R R3.1 application)

Packet R3b of `planning/PACKETS-CD.md` (route/helper packet, closes no graph node). Blueprint `blueprint/CD-R.md` §R3,
Lemma R3.1 and its application.

The u-shift flow `Ψ_u = uShift ξ 0 u` preserves `P_*` (R2d). Its time change by the clock density `c = ξ J₀`
(`dt/du` at `u = 0`) is the physical flow `envFlow`. The generic inverse Palm lemma of R3a
(`CriticalCase.Prob.lintegral_timeChange_withDensity`) then gives that `J₀ · P_*` is `envFlow`-invariant, with no
integrability of `J₀` (`E_* J₀ = ∞` is allowed; all identities are `[0, ∞]`-valued lintegrals).

Contents.
* Twins at `a = 0`, on R1's critical good set `critGood d ξ`, of the subcritical clock lemmas of
  `ConformalDimension.Radial` (`Functionals`, `Cocycles`), which carry `0 < a`. R1 already gives `jInt_pos_crit`,
  `jInt_eq_add_crit`, `strictMono_uClock_crit`, `tClock_zero_crit`, `envFlow_mem_critGood` (reused here). New here:
  `J' = e^{ξw}`, `J_t → 0` / `∞`, `u = ξ⁻¹ log(J_t/J_0)` is an increasing `C¹` bijection with inverse
  `t = tClock ξ 0 ω` (`uIso`), `t' = ξ J₀ ∘ Ψ`, and the cocycles of `envFlow`, `uClock`, `tClock`, `uShift`.
* `flowG`, `cG`: the u-shift flow and the clock density `ξ J₀`, regularized off `critGood` (identity, resp. `1`),
  so that the flow is jointly measurable and the density positive everywhere, as R3a requires.
* `PathMeasure.lintegral_envFlow_jInt_of_map_uShift`: the invariance for an arbitrary probability measure `P` on
  `envSpace d` that is `Ψ_u`-invariant and carried by `critGood`.
* `lintegral_envFlow_critN_of`: the R3b headline, conditional on the R2d headline (plan rule D-6, ruling CR16).
* Time reversal (CD-R R3.2): port of QuantumZipper `revBM`/`isBrownianReal_revBM` (`PathMeasure.revBM`,
  `isPreBrownianReal_revBM`), `map_revPath_realWienerLaw`, `lintegral_revStop_realWienerLaw`.
* `lintegral_critN_regen_of` (joint form) and `lintegral_critN_regen_mul_of` (product form): CD-R Lemma R3.2,
  regeneration of `N = J · critPastLaw`, conditional on R2d.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace PathMeasure

variable {d : ℕ}

/-! ### `J` on `critGood` (twins at `a = 0` of Lemma B1.4 (a)) -/

section J

variable {ξ : ℝ} {ω : envSpace d}

theorem hasDerivAt_jInt (hω : ω ∈ critGood d ξ) (t : ℝ) :
    HasDerivAt (jInt ξ ω) (Real.exp (ξ * ω.1 t)) t := by
  have e : jInt ξ ω = fun s => jInt ξ ω 0 + ∫ v in (0 : ℝ)..s, Real.exp (ξ * ω.1 v) :=
    funext fun s => jInt_eq_add_crit hω 0 s
  rw [e]
  exact ((continuous_expPath ξ ω).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem continuous_jInt (hω : ω ∈ critGood d ξ) : Continuous (jInt ξ ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_jInt hω t).continuousAt

/-- `J_t → 0` as `t → -∞` (for every `ω`). -/
theorem tendsto_jInt_atBot (ξ : ℝ) (ω : envSpace d) : Tendsto (jInt ξ ω) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero (f := fun v => Real.exp (ξ * ω.1 v)) (μ := volume) tendsto_id

/-- `J_t → ∞` as `t → ∞` on `critGood` (`e^{ξ w}` is not integrable on `[0, ∞)`). -/
theorem tendsto_jInt_atTop (hω : ω ∈ critGood d ξ) : Tendsto (jInt ξ ω) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone ((strictMono_jInt_crit hω).monotone) fun b => ?_
  by_contra! hb
  refine hω.2 ((integrableOn_Ici_iff_integrableOn_Ioi).2 ?_)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b - jInt ξ ω 0) 0
    (fun i => (continuous_expPath ξ ω).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_id (Eventually.of_forall fun t => ?_)
  have e : ∫ x in (0 : ℝ)..id t, ‖Real.exp (ξ * ω.1 x)‖ = ∫ x in (0 : ℝ)..t, Real.exp (ξ * ω.1 x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [e]
  have := jInt_eq_add_crit hω 0 t
  linarith [hb t]

end J

/-! ### The clocks on `critGood` (twins at `a = 0` of Lemma B1.4 (b)) -/

section Clock

variable {ξ : ℝ} {ω : envSpace d}

theorem hasDerivAt_uClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (t : ℝ) :
    HasDerivAt (uClock ξ 0 ω) (qProc ξ ω t / ξ) t := by
  have e : uClock ξ 0 ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω.1.1)
  rw [e]
  have hJ0 := jInt_pos_crit hω 0
  have h1 : HasDerivAt (fun s => jInt ξ ω s / jInt ξ ω 0) (Real.exp (ξ * ω.1 t) / jInt ξ ω 0) t :=
    (hasDerivAt_jInt hω t).div_const _
  have h2 := (h1.log (div_pos (jInt_pos_crit hω t) hJ0).ne').const_mul ξ⁻¹
  refine h2.congr_deriv ?_
  simp only [qProc]
  have := (jInt_pos_crit hω t).ne'
  field_simp

theorem qProc_pos (hω : ω ∈ critGood d ξ) (t : ℝ) : 0 < qProc ξ ω t :=
  div_pos (Real.exp_pos _) (jInt_pos_crit hω t)

theorem continuous_uClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : Continuous (uClock ξ 0 ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_uClock hξ hω t).continuousAt

theorem tendsto_uClock_atTop (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    Tendsto (uClock ξ 0 ω) atTop atTop := by
  have e : uClock ξ 0 ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω.1.1)
  rw [e]
  refine Tendsto.const_mul_atTop (inv_pos.2 hξ) (Real.tendsto_log_atTop.comp ?_)
  exact (tendsto_jInt_atTop hω).atTop_div_const (jInt_pos_crit hω 0)

theorem tendsto_uClock_atBot (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    Tendsto (uClock ξ 0 ω) atBot atBot := by
  have e : uClock ξ 0 ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω.1.1)
  rw [e]
  refine Tendsto.const_mul_atBot (inv_pos.2 hξ) (Real.tendsto_log_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
  · simpa using (tendsto_jInt_atBot ξ ω).div_const (jInt ξ ω 0)
  · exact div_pos (jInt_pos_crit hω t) (jInt_pos_crit hω 0)

/-- On `critGood`, `u` is an increasing bijection of `ℝ`. -/
def uIso (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (uClock ξ 0 ω) (strictMono_uClock_crit hξ hω)
    ((continuous_uClock hξ hω).surjective (tendsto_uClock_atTop hξ hω) (tendsto_uClock_atBot hξ hω))

@[simp] theorem coe_uIso (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : ⇑(uIso hξ hω) = uClock ξ 0 ω := rfl

theorem tClock_eq_symm (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    tClock ξ 0 ω u = (uIso hξ hω).symm u := by
  have e : {t | u ≤ uClock ξ 0 ω t} = Ici ((uIso hξ hω).symm u) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici, OrderIso.symm_apply_le, coe_uIso]
  rw [tClock, e, csInf_Ici]

theorem uClock_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    uClock ξ 0 ω (tClock ξ 0 ω u) = u := by
  rw [tClock_eq_symm hξ hω, ← coe_uIso hξ hω, OrderIso.apply_symm_apply]

theorem tClock_uClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (t : ℝ) :
    tClock ξ 0 ω (uClock ξ 0 ω t) = t := by
  rw [tClock_eq_symm hξ hω, ← coe_uIso hξ hω, OrderIso.symm_apply_apply]

theorem tClock_le_iff (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {u t : ℝ} :
    tClock ξ 0 ω u ≤ t ↔ u ≤ uClock ξ 0 ω t := by
  rw [tClock_eq_symm hξ hω, OrderIso.symm_apply_le, coe_uIso]

theorem continuous_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : Continuous (tClock ξ 0 ω) := by
  have e : tClock ξ 0 ω = (uIso hξ hω).symm := funext (tClock_eq_symm hξ hω)
  rw [e]
  exact (uIso hξ hω).symm.continuous

theorem bijective_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : Function.Bijective (tClock ξ 0 ω) := by
  have e : tClock ξ 0 ω = (uIso hξ hω).symm := funext (tClock_eq_symm hξ hω)
  rw [e]
  exact (uIso hξ hω).symm.bijective

/-- `J_0(θ_s ω) = e^{-ξ w(s)} J_s(ω)` (for every `ω`). -/
theorem jInt_zero_envFlow (ξ s : ℝ) (ω : envSpace d) :
    jInt ξ (envFlow s ω) 0 = Real.exp (-(ξ * ω.1 s)) * jInt ξ ω s := by
  rw [jInt_envFlow, add_zero]

/-- `t'(u) = ξ J_0(Ψ_u ω)` on `critGood` (the clock density of the u-shift: `dt/du = 1/(ξ Y_u)`). -/
theorem hasDerivAt_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    HasDerivAt (tClock ξ 0 ω) (ξ * jInt ξ (envFlow (tClock ξ 0 ω u) ω) 0) u := by
  have hq := qProc_pos hω (tClock ξ 0 ω u)
  have h := (hasDerivAt_uClock hξ hω (tClock ξ 0 ω u)).of_local_left_inverse
    (continuous_tClock hξ hω).continuousAt (div_pos hq hξ).ne'
    (Eventually.of_forall fun y => uClock_tClock hξ hω y)
  refine h.congr_deriv ?_
  rw [jInt_zero_envFlow, qProc, Real.exp_neg]
  have := (jInt_pos_crit hω (tClock ξ 0 ω u)).ne'
  have := (Real.exp_pos (ξ * ω.1 (tClock ξ 0 ω u))).ne'
  field_simp

end Clock

/-! ### Cocycles on `critGood` (twins at `a = 0` of Lemma B1.4 (d)) -/

section Cocycle

variable {ξ : ℝ} {ω : envSpace d}

theorem uClock_envFlow (hω : ω ∈ critGood d ξ) (s t : ℝ) :
    uClock ξ 0 (envFlow s ω) t = uClock ξ 0 ω (s + t) - uClock ξ 0 ω s := by
  rw [uClock_of_mem (envFlow_mem_critGood hω s).1.1, uClock_of_mem hω.1.1, uClock_of_mem hω.1.1, jInt_envFlow,
    jInt_envFlow, add_zero, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have h0 := (jInt_pos_crit hω 0).ne'
  have hs := (jInt_pos_crit hω s).ne'
  have hst := (jInt_pos_crit hω (s + t)).ne'
  rw [Real.log_div hst hs, Real.log_div hst h0, Real.log_div hs h0]
  ring

theorem tClock_envFlow (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (s v : ℝ) :
    tClock ξ 0 (envFlow s ω) v = tClock ξ 0 ω (uClock ξ 0 ω s + v) - s := by
  refine (strictMono_uClock_crit hξ (envFlow_mem_critGood hω s)).injective ?_
  rw [uClock_tClock hξ (envFlow_mem_critGood hω s), uClock_envFlow hω, add_sub_cancel, uClock_tClock hξ hω]
  ring

theorem uShift_mem_critGood (hω : ω ∈ critGood d ξ) (u : ℝ) : uShift ξ 0 u ω ∈ critGood d ξ :=
  envFlow_mem_critGood hω _

theorem uShift_zero (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : uShift ξ 0 0 ω = ω := by
  rw [uShift, tClock_zero_crit hξ hω, envFlow_zero hω.1.1.1]

theorem uShift_envFlow (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (s w : ℝ) :
    uShift ξ 0 w (envFlow s ω) = uShift ξ 0 (uClock ξ 0 ω s + w) ω := by
  rw [uShift, uShift, tClock_envFlow hξ hω, ← envFlow_add, sub_add_cancel]

theorem uShift_add (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (w w' : ℝ) :
    uShift ξ 0 (w + w') ω = uShift ξ 0 w (uShift ξ 0 w' ω) := by
  rw [show uShift ξ 0 w' ω = envFlow (tClock ξ 0 ω w') ω from rfl, uShift_envFlow hξ hω,
    uClock_tClock hξ hω, add_comm w' w]

end Cocycle

/-! ### The regularized u-shift flow and its clock density -/

section Flow

variable {ξ : ℝ}

open Classical in
/-- The physical time `t(u)(ω)` on `critGood`, `0` elsewhere (jointly measurable in `(u, ω)`). -/
def tG (ξ : ℝ) (p : ℝ × envSpace d) : ℝ := if p.2 ∈ critGood d ξ then tClock ξ 0 p.2 p.1 else 0

theorem measurable_tG (hξ : 0 < ξ) : Measurable (tG (d := d) ξ) := by
  classical
  refine measurable_of_Iic fun x => ?_
  have e : tG (d := d) ξ ⁻¹' Iic x =
      ({p | p.2 ∈ critGood d ξ} ∩ {p | p.1 ≤ uClock ξ 0 p.2 x}) ∪
        ({p | p.2 ∈ critGood d ξ}ᶜ ∩ {_p | (0 : ℝ) ≤ x}) := by
    ext p
    by_cases hp : p.2 ∈ critGood d ξ
    · simp [tG, hp, tClock_le_iff hξ hp]
    · simp [tG, hp]
  rw [e]
  have hG : MeasurableSet {p : ℝ × envSpace d | p.2 ∈ critGood d ξ} :=
    measurable_snd (measurableSet_critGood ξ)
  exact (hG.inter (measurableSet_le measurable_fst ((measurable_uClock ξ 0 x).comp measurable_snd))).union
    (hG.compl.inter (MeasurableSet.const _))

open Classical in
/-- The regularized u-shift flow: `Ψ_u ω = θ_{t(u)} ω` on `critGood`, the identity elsewhere. -/
def flowG (ξ u : ℝ) (ω : envSpace d) : envSpace d :=
  if ω ∈ critGood d ξ then envFlow (tG ξ (u, ω)) ω else ω

theorem flowG_of_mem {u : ℝ} {ω : envSpace d} (hω : ω ∈ critGood d ξ) : flowG ξ u ω = uShift ξ 0 u ω := by
  simp [flowG, tG, hω, uShift]

theorem measurable_flowG (hξ : 0 < ξ) : Measurable fun p : ℝ × envSpace d => flowG ξ p.1 p.2 := by
  classical
  have h1 : Measurable fun p : ℝ × envSpace d => envFlow (tG ξ p) p.2 :=
    measurable_envFlow.comp ((measurable_tG hξ).prodMk measurable_snd)
  have e : (fun p : ℝ × envSpace d => flowG ξ p.1 p.2) =
      fun p => if p.2 ∈ critGood d ξ then envFlow (tG ξ p) p.2 else p.2 := rfl
  rw [e]
  exact Measurable.ite (measurable_snd (measurableSet_critGood ξ)) h1 measurable_snd

open Classical in
/-- The clock density `c = ξ J₀` (`= dt/du` at `u = 0`) on `critGood`, `1` elsewhere (positive everywhere). -/
def cG (ξ : ℝ) (ω : envSpace d) : ℝ := if ω ∈ critGood d ξ then ξ * jInt ξ ω 0 else 1

theorem cG_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) : cG ξ ω = ξ * jInt ξ ω 0 := by
  simp [cG, hω]

theorem measurable_cG (ξ : ℝ) : Measurable (cG (d := d) ξ) := by
  classical
  show Measurable fun ω : envSpace d => if ω ∈ critGood d ξ then ξ * jInt ξ ω 0 else 1
  refine Measurable.ite ?_ (measurable_const.mul (measurable_jInt ξ 0)) measurable_const
  exact measurableSet_critGood ξ

theorem cG_pos (hξ : 0 < ξ) (ω : envSpace d) : 0 < cG ξ ω := by
  unfold cG
  split_ifs with h
  · exact mul_pos hξ (jInt_pos_crit h 0)
  · exact one_pos

theorem cG_flowG {ω : envSpace d} (hω : ω ∈ critGood d ξ) (r : ℝ) :
    cG ξ (flowG ξ r ω) = ξ * jInt ξ (envFlow (tClock ξ 0 ω r) ω) 0 := by
  rw [flowG_of_mem hω, cG_of_mem (uShift_mem_critGood hω r)]
  rfl

theorem continuous_cG_flowG (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) :
    Continuous fun r => cG ξ (flowG ξ r ω) := by
  have e : (fun r => cG ξ (flowG ξ r ω)) =
      fun r => ξ * (Real.exp (-(ξ * ω.1 (tClock ξ 0 ω r))) * jInt ξ ω (tClock ξ 0 ω r)) := by
    funext r
    rw [cG_flowG hω, jInt_zero_envFlow]
  rw [e]
  have ht := continuous_tClock hξ hω
  exact continuous_const.mul ((Real.continuous_exp.comp ((continuous_const.mul (ω.1.continuous.comp ht)).neg)).mul
    ((continuous_jInt hω).comp ht))

/-- The clock of the time change is the physical time: `∫_0^v ξ J₀(Ψ_r ω) dr = t(v)` on `critGood`. -/
theorem integral_cG_flowG (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (v : ℝ) :
    ∫ r in (0 : ℝ)..v, cG ξ (flowG ξ r ω) = tClock ξ 0 ω v := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := tClock ξ 0 ω) (fun r _ => ?_)
    ((continuous_cG_flowG hξ hω).intervalIntegrable _ _), tClock_zero_crit hξ hω, sub_zero]
  rw [cG_flowG hω]
  exact hasDerivAt_tClock hξ hω r

end Flow

/-! ### The invariance (CD-R R3.1 applied with `Φ = Ψ`, `c = ξ J₀`, `θ = envFlow`) -/

/-- **R3.1 application, generic in the law**: if a probability measure `P` on `envSpace d` is carried by `critGood` and
is invariant under every u-shift `Ψ_u = uShift ξ 0 u`, then `J₀ · P` is invariant under every `envFlow s`
(lintegral form; no integrability of `J₀`). -/
theorem lintegral_envFlow_jInt_of_map_uShift {ξ : ℝ} (hξ : 0 < ξ) {P : Measure (envSpace d)}
    [IsProbabilityMeasure P] (hPG : ∀ᵐ ω ∂P, ω ∈ critGood d ξ) (hΨ : ∀ u, P.map (uShift ξ 0 u) = P) (s : ℝ)
    {f : envSpace d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂P := by
  have hPG' : P (critGood d ξ)ᶜ = 0 := hPG
  have hΦP : ∀ u, P.map (flowG ξ u) = P := fun u => by
    refine (Measure.map_congr ?_).trans (hΨ u)
    filter_upwards [hPG] with ω hω using flowG_of_mem (u := u) hω
  have hGinv : ∀ u, ∀ ω ∈ critGood d ξ, flowG ξ u ω ∈ critGood d ξ := fun u ω hω => by
    rw [flowG_of_mem hω]
    exact uShift_mem_critGood hω u
  have hΦ0 : ∀ ω ∈ critGood d ξ, flowG ξ 0 ω = ω := fun ω hω => by
    rw [flowG_of_mem hω, uShift_zero hξ hω]
  have hΦadd : ∀ u v, ∀ ω ∈ critGood d ξ, flowG ξ (u + v) ω = flowG ξ u (flowG ξ v ω) := fun u v ω hω => by
    rw [flowG_of_mem hω, flowG_of_mem hω, flowG_of_mem (uShift_mem_critGood hω v), uShift_add hξ hω]
  have hloc : ∀ ω ∈ critGood d ξ, LocallyIntegrable (fun v => cG ξ (flowG ξ v ω)) := fun ω hω =>
    (continuous_cG_flowG hξ hω).locallyIntegrable
  have hAbij : ∀ ω ∈ critGood d ξ, Function.Bijective (fun v => ∫ r in (0 : ℝ)..v, cG ξ (flowG ξ r ω)) :=
    fun ω hω => by
      have e : (fun v => ∫ r in (0 : ℝ)..v, cG ξ (flowG ξ r ω)) = tClock ξ 0 ω :=
        funext (integral_cG_flowG hξ hω)
      rw [e]
      exact bijective_tClock hξ hω
  have hθ : ∀ s', ∀ ω ∈ critGood d ξ, ∀ v, ∫ r in (0 : ℝ)..v, cG ξ (flowG ξ r ω) = s' →
      envFlow s' ω = flowG ξ v ω := fun s' ω hω v hv => by
    rw [integral_cG_flowG hξ hω] at hv
    rw [flowG_of_mem hω, uShift, hv]
  have hmain := CriticalCase.Prob.lintegral_timeChange_withDensity (P := P) (flowG ξ) (measurable_flowG hξ) hΦP
    (measurableSet_critGood ξ) hPG' hGinv hΦ0 hΦadd (measurable_cG ξ) (cG_pos hξ) hloc hAbij
    (θ := envFlow) measurable_envFlow_const hθ s hf
  have hconv : ∀ g : envSpace d → ℝ≥0∞, ∫⁻ ω, ENNReal.ofReal (cG ξ ω) * g ω ∂P =
      ENNReal.ofReal ξ * ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * g ω ∂P := by
    intro g
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hPG] with ω hω
    rw [cG_of_mem hω, ENNReal.ofReal_mul hξ.le, mul_assoc]
  rw [hconv, hconv] at hmain
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hξ).ne' ENNReal.ofReal_ne_top).1 hmain

end PathMeasure

/-! ### The R3b headline (conditional on R2d; plan rule D-6) -/

section Headline

variable {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **R3b headline, conditional on R2d** (CD-R R3.1 application: `N₀ = (ξ/2) J₀ · P_*` is `envFlow`-invariant; the
constant `ξ/2` is dropped). The statement of `CriticalCase.CD.Radial.lintegral_envFlow_critN` (`planning/PACKETS-CD.md`,
packet R3b; `planning/drafts/PLAN-CD/ProbeR.lean`) under the R2d headline `hR2d` (`map_uShift_critLaw`,
Ψ_u-invariance of `P_*`, CD-R R2.11), copied verbatim as a `Prop`-valued binder. The R3a headline
(`CriticalCase.Prob.lintegral_timeChange_withDensity`) and the R1 headline (`ae_critGood_critLaw`) are used
unconditionally.
Closes no graph node. -/
theorem lintegral_envFlow_critN_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (s : ℝ)
    {f : envSpace d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
      ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG) := by
  obtain ⟨hP, hgood⟩ := ae_critGood_critLaw (d := d) (μG := μG) hξ
  exact PathMeasure.lintegral_envFlow_jInt_of_map_uShift hξ hgood (fun u => hR2d hξ hG u) s hf

end Headline

/-! ### Time reversal of Brownian motion on `[0, T]` (port of QuantumZipper `Thm14FromThm13.revBM`) -/

namespace PathMeasure

section Reversal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Port of QuantumZipper `Thm14FromThm13.revBM` (QuantumZipper is not a dependency): the Brownian motion reversed at
`τ`, `B(τ − t) − B(τ)` for `t ≤ τ`, continued by `B(0) − B(t)` for `t ≥ τ`. -/
def revBM (B : ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω => B (τ - min t τ) ω - B (max t τ) ω

/-- Port of QuantumZipper `Thm14FromThm13.revBM_cov_arith`. -/
theorem revBM_cov_arith (τ s t : ℝ≥0) (hst : s ≤ t) :
    ((min (τ - min s τ) (τ - min t τ) : ℝ≥0) : ℝ) - (min (τ - min s τ) (max t τ) : ℝ≥0)
      - ((min (max s τ) (τ - min t τ) : ℝ≥0) - (min (max s τ) (max t τ) : ℝ≥0)) = s := by
  rcases le_total t τ with ht | ht
  · have hs : s ≤ τ := hst.trans ht
    rw [min_eq_left hs, min_eq_left ht, max_eq_right hs, max_eq_right ht,
      min_eq_right (tsub_le_tsub_left hst τ), min_eq_left (tsub_le_self : τ - s ≤ τ),
      min_eq_right (tsub_le_self : τ - t ≤ τ), min_self, NNReal.coe_sub hs, NNReal.coe_sub ht]
    ring
  · rcases le_total s τ with hs | hs
    · rw [min_eq_left hs, min_eq_right ht, max_eq_right hs, max_eq_left ht, tsub_self,
        min_eq_right zero_le, min_eq_left ((tsub_le_self : τ - s ≤ τ).trans ht),
        min_eq_right zero_le, min_eq_left ht, NNReal.coe_sub hs]
      push_cast
      ring
    · rw [min_eq_right hs, min_eq_right ht, max_eq_left hs, max_eq_left ht, tsub_self,
        min_self, min_eq_left zero_le, min_eq_right zero_le, min_eq_left hst]
      push_cast
      ring

/-- Port of QuantumZipper `Thm14FromThm13.isBrownianReal_revBM` (its pre-Brownian part, which is all its proof uses):
the reversed Brownian motion is a Brownian motion. -/
theorem isPreBrownianReal_revBM {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (τ : ℝ≥0) :
    IsPreBrownianReal (revBM B τ) P := by
  have hG : IsGaussianProcess (revBM B τ) P := by
    classical
    exact hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ⟨{τ - min t τ, max t τ},
      { toFun x := x ⟨τ - min t τ, by simp⟩ - x ⟨max t τ, by simp⟩
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      by simp [revBM]⟩
  refine hG.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · simp only [revBM]
    rw [integral_sub, hB.integral_eval, hB.integral_eval, sub_zero]
    all_goals exact hB.integrable_eval _
  · have := hB.isGaussianProcess.isProbabilityMeasure
    unfold revBM
    rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
    · exact revBM_cov_arith τ s t hst
    any_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    exact hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two

end Reversal

/-- The path reversed at `T` (`revBM` of the coordinate process): `revPath T w t = w(T − min t T) − w(max t T)`. -/
def revPath (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t => w (T - min t T) - w (max t T), by fun_prop⟩

theorem measurable_revPath (T : ℝ≥0) : Measurable (revPath T) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (ContinuousMap.measurable_eval (T - min t T)).sub (ContinuousMap.measurable_eval (max t T))

/-- **Time reversal**: the Wiener law is invariant under `revPath T`. -/
theorem map_revPath_realWienerLaw (T : ℝ≥0) :
    BouRabeeGwynne.realWienerLaw.map (revPath T) = BouRabeeGwynne.realWienerLaw :=
  MinkowskiContent.Filtration.map_eq_realWienerLaw (measurable_revPath T)
    (isPreBrownianReal_revBM BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal T)

/-- The prefix `w|_{[0,T]}` reversed from `T` and recentred: `revStop T w r = w(T − min r T) − w(T)` (`rev_T` of CD-R
R3.2; constant after `T`). -/
def revStop (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun r => w (T - min r T) - w T, by fun_prop⟩

theorem revStop_apply (T r : ℝ≥0) (w : C(ℝ≥0, ℝ)) : revStop T w r = w (T - min r T) - w T := rfl

theorem revStop_eq_stopAt_revPath (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : revStop T w = stopAt T (revPath T w) := by
  ext r
  show w (T - min r T) - w T = w (T - min (min r T) T) - w (max (min r T) T)
  rw [min_eq_left (min_le_right r T), max_eq_right (min_le_right r T)]

theorem measurable_stopAt (T : ℝ≥0) : Measurable (stopAt T) :=
  ContinuousMap.measurable_iff_eval.2 fun r => ContinuousMap.measurable_eval (min r T)

theorem measurable_revStop (T : ℝ≥0) : Measurable (revStop T) := by
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  exact (ContinuousMap.measurable_eval (T - min r T)).sub (ContinuousMap.measurable_eval T)

/-- **Time reversal on `[0, T]`** (CD-R R3.2): `E_W[F(rev_T B)] = E_W[F(B|_{[0,T]})]` for measurable `F ≥ 0`. -/
theorem lintegral_revStop_realWienerLaw (T : ℝ≥0) {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (revStop T w) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ w, F (stopAt T w) ∂BouRabeeGwynne.realWienerLaw := by
  have h := lintegral_map (μ := BouRabeeGwynne.realWienerLaw) (hF.comp (measurable_stopAt T)) (measurable_revPath T)
  rw [map_revPath_realWienerLaw] at h
  simp_rw [revStop_eq_stopAt_revPath]
  exact h.symm

/-! ### The glued environment under the flow (CD-R R3.2, pathwise part) -/

section Glue

variable {d : ℕ}

/-- `J₀` of a glued environment is `J(X) = ∫_0^∞ e^{ξ X}` when `X₀ = 0`. -/
theorem jInt_glueEnv_zero (ξ : ℝ) {B X : C(ℝ≥0, ℝ)} (hX : X 0 = 0) (x : DistRd d × UnitAddCircle) :
    jInt ξ (glueEnv ((B, X), x)) 0 = ∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal) := by
  have h := integral_comp_neg_Iic (0 : ℝ) (fun s => Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B, X) (-s)))
  simp only [neg_neg, neg_zero] at h
  change ∫ v in Iic 0, Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B, X) v) = _
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : -s ≤ 0 := by linarith [mem_Ioi.1 hs]
  simp only [twoSidedPath_of_nonpos _ hs', neg_neg, hX, sub_zero]

/-- The past of `θ_{−T}(glue(B, X, x))` is the recentred future `X_{T+·} − X_T`. -/
theorem pastHalf_envFlow_glueEnv (T : ℝ≥0) (B X : C(ℝ≥0, ℝ)) (x : DistRd d × UnitAddCircle) :
    pastHalf (envFlow (-(T : ℝ)) (glueEnv ((B, X), x))).1 = LBMHigherDim.DMS.realShift T X := by
  ext s
  show LBMHigherDim.Copy.twoSidedPath (B, X) (-(T : ℝ) + -(s : ℝ)) -
      LBMHigherDim.Copy.twoSidedPath (B, X) (-(T : ℝ)) = X (T + s) - X T
  have h1 : -(T : ℝ) + -(s : ℝ) ≤ 0 := by linarith [NNReal.coe_nonneg T, NNReal.coe_nonneg s]
  have h2 : -(T : ℝ) ≤ 0 := by linarith [NNReal.coe_nonneg T]
  rw [twoSidedPath_of_nonpos _ h1, twoSidedPath_of_nonpos _ h2]
  have e1 : (-(-(T : ℝ) + -(s : ℝ))).toNNReal = T + s := by
    rw [show -(-(T : ℝ) + -(s : ℝ)) = ((T + s : ℝ≥0) : ℝ) by push_cast; ring, Real.toNNReal_coe]
  have e2 : (-(-(T : ℝ))).toNNReal = T := by rw [neg_neg, Real.toNNReal_coe]
  simp only [e1, e2]
  ring

/-- The forward prefix of `θ_{−T}(glue(B, X, x))`, reversed from `T`, is `X|_{[0,T]}` when `X₀ = 0`. -/
theorem revStop_fwdPath_envFlow_glueEnv (T : ℝ≥0) (B : C(ℝ≥0, ℝ)) {X : C(ℝ≥0, ℝ)} (hX : X 0 = 0)
    (x : DistRd d × UnitAddCircle) :
    revStop T (fwdPath (envFlow (-(T : ℝ)) (glueEnv ((B, X), x))).1) = stopAt T X := by
  ext r
  have hm : min r T ≤ T := min_le_right r T
  show (LBMHigherDim.Copy.twoSidedPath (B, X) (-(T : ℝ) + ((T - min r T : ℝ≥0) : ℝ)) -
      LBMHigherDim.Copy.twoSidedPath (B, X) (-(T : ℝ))) -
      (LBMHigherDim.Copy.twoSidedPath (B, X) (-(T : ℝ) + (T : ℝ)) -
      LBMHigherDim.Copy.twoSidedPath (B, X) (-(T : ℝ))) = X (min r T)
  rw [NNReal.coe_sub hm, show -(T : ℝ) + ((T : ℝ) - (min r T : ℝ≥0)) = -((min r T : ℝ≥0) : ℝ) by ring,
    neg_add_cancel]
  have h1 : -((min r T : ℝ≥0) : ℝ) ≤ 0 := by linarith [NNReal.coe_nonneg (min r T)]
  rw [twoSidedPath_of_nonpos _ h1, twoSidedPath_of_nonpos _ le_rfl, neg_neg, Real.toNNReal_coe, neg_zero,
    Real.toNNReal_zero]
  simp only [hX]
  ring

/-- The forward prefix of `glue(B, X, x)`, reversed from `T`, is `rev_T B`. -/
theorem revStop_fwdPath_glueEnv (T : ℝ≥0) (B X : C(ℝ≥0, ℝ)) (x : DistRd d × UnitAddCircle) :
    revStop T (fwdPath (glueEnv ((B, X), x)).1) = revStop T B := by
  ext r
  show LBMHigherDim.Copy.twoSidedPath (B, X) ((T - min r T : ℝ≥0) : ℝ) -
      LBMHigherDim.Copy.twoSidedPath (B, X) (T : ℝ) = B (T - min r T) - B T
  rw [twoSidedPath_of_nonneg _ (NNReal.coe_nonneg (T - min r T)),
    twoSidedPath_of_nonneg _ (NNReal.coe_nonneg T), Real.toNNReal_coe,
    Real.toNNReal_coe]
  ring

/-- The past of `glue(B, X, x)` is `X` when `X₀ = 0`. -/
theorem pastHalf_glueEnv (B : C(ℝ≥0, ℝ)) {X : C(ℝ≥0, ℝ)} (hX : X 0 = 0) (x : DistRd d × UnitAddCircle) :
    pastHalf (glueEnv ((B, X), x)).1 = X := by
  ext s
  show LBMHigherDim.Copy.twoSidedPath (B, X) (-(s : ℝ)) = X s
  have h1 : -(s : ℝ) ≤ 0 := by linarith [NNReal.coe_nonneg s]
  rw [twoSidedPath_of_nonpos _ h1, neg_neg, Real.toNNReal_coe]
  simp only [hX, sub_zero]

end Glue

/-! ### Product-measure bookkeeping -/

section Prod

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ₁ : Measure α} {μ₂ : Measure β} {ν : Measure γ}

theorem lintegral_comp_fst_prob [SFinite μ₁] [IsProbabilityMeasure ν] {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.1 ∂(μ₁.prod ν) = ∫⁻ x, g x ∂μ₁ := by
  have h := lintegral_prod_mul (μ := μ₁) (ν := ν) (f := g) (g := fun _ => 1) hg.aemeasurable aemeasurable_const
  simpa only [mul_one, lintegral_const, measure_univ] using h

theorem lintegral_comp_snd_fst [IsProbabilityMeasure μ₁] [SFinite μ₂] [IsProbabilityMeasure ν]
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.1.2 ∂((μ₁.prod μ₂).prod ν) = ∫⁻ y, g y ∂μ₂ := by
  have h1 := lintegral_prod_mul (μ := μ₁.prod μ₂) (ν := ν) (f := fun z => g z.2) (g := fun _ => 1)
    (hg.comp measurable_snd).aemeasurable aemeasurable_const
  have h2 := lintegral_prod_mul (μ := μ₁) (ν := μ₂) (f := fun _ => 1) (g := g) aemeasurable_const hg.aemeasurable
  simp only [mul_one, one_mul, lintegral_const, measure_univ] at h1 h2
  rw [h1, h2]

end Prod

/-- The weight `J(X) = ∫_0^∞ e^{ξ X_s} ds` of `N` (the factor `ξ/2` is dropped), as in the R3c headline. -/
theorem measurable_critJ (ξ : ℝ) :
    Measurable fun X : C(ℝ≥0, ℝ) => ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) := by
  have hc : Continuous fun p : C(ℝ≥0, ℝ) × ℝ => Real.exp (ξ * p.1 p.2.toNNReal) := by fun_prop
  exact ENNReal.measurable_ofReal.comp
    (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- `X₀ = 0` under `critPastLaw`. -/
theorem ae_critPastLaw_zero {ξ : ℝ} (hξ : 0 < ξ) : ∀ᵐ X ∂(critPastLaw ξ), X 0 = 0 := by
  have := isProbabilityMeasure_qLaw hξ
  rw [critPastLaw, ae_map_iff (measurable_critPast ξ).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae LBMHigherDim.DMS.ae_realWiener_zero] with p hp
  rw [critPast_zero, hp]

/-- The point mass at `0` is a dilation-invariant residual law (used to instantiate the R2d hypothesis). -/
theorem isDilationInvariant_dirac_zero (d : ℕ) : IsDilationInvariant (Measure.dirac (0 : DistRd d)) := fun s => by
  rw [Measure.map_dirac' (measurable_distDilate s), distDilate, affineComp_zero]

end PathMeasure

/-! ### Regeneration of `N` (CD-R Lemma R3.2; conditional on R2d) -/

/-- **CD-R Lemma R3.2 (regeneration of `N`), joint form, conditional on R2d.** Under `N = J · critPastLaw`
(`J(X) = ∫_0^∞ e^{ξX}`; the paper's factor `ξ/2` is dropped), the prefix `X|_{[0,T]}` (`stopAt T X`) and the recentred
future `X_{T+·} − X_T` (`realShift T X`) are independent, with "laws" `W|_{[0,T]}` and `N`: for measurable `K ≥ 0`,
`N(K(X|_T, X_{T+·} − X_T)) = ∫ N(dX) ∫ W(dB) K(B|_T, X)`.
Proof: the R3b headline at `s = −T` (instantiated at `d = 1`, `μG = δ₀`), the pathwise identities of `θ_{−T}` on glued
environments (the forward prefix of `θ_{−T} ω` reversed from `T` is `X|_T`, its past is `X_{T+·} − X_T`), Tonelli, and
time reversal of `W` on `[0, T]`. Its only extra hypothesis `hR2d` is the R2d plan headline. -/
theorem lintegral_critN_regen_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ≥0) {K : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
        K (stopAt T X, LBMHigherDim.DMS.realShift T X) ∂(critPastLaw ξ) =
      ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
        ∫⁻ B, K (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) := by
  classical
  have := isProbabilityMeasure_critPastLaw hξ
  set Jf : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun X => ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))
    with hJf_def
  have hJf : Measurable Jf := PathMeasure.measurable_critJ ξ
  set fO : envSpace 1 → ℝ≥0∞ := fun ω => K (PathMeasure.revStop T (fwdPath ω.1), pastHalf ω.1) with hfO_def
  have hfO : Measurable fO :=
    hK.comp (((PathMeasure.measurable_revStop T).comp (measurable_fwdPath.comp measurable_fst)).prodMk
      (measurable_pastHalf.comp measurable_fst))
  have hmain := lintegral_envFlow_critN_of hR2d hξ (PathMeasure.isDilationInvariant_dirac_zero 1) (-(T : ℝ)) hfO
  have hin : critLaw 1 ξ (Measure.dirac (0 : DistRd 1)) =
      ((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
        ((Measure.dirac (0 : DistRd 1)).prod circleLaw)).map glueEnv := rfl
  have hmJ : Measurable fun ω : envSpace 1 => ENNReal.ofReal (jInt ξ ω 0) :=
    ENNReal.measurable_ofReal.comp (measurable_jInt ξ 0)
  rw [hin, lintegral_map (f := fun ω : envSpace 1 => ENNReal.ofReal (jInt ξ ω 0) * fO (envFlow (-(T : ℝ)) ω))
    (hmJ.mul (hfO.comp (measurable_envFlow_const _))) measurable_glueEnv,
    lintegral_map (f := fun ω : envSpace 1 => ENNReal.ofReal (jInt ξ ω 0) * fO ω) (hmJ.mul hfO)
      measurable_glueEnv] at hmain
  have hae : ∀ᵐ p ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
      ((Measure.dirac (0 : DistRd 1)).prod circleLaw)), p.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (PathMeasure.ae_critPastLaw_zero hξ))
  have hsh : Measurable (LBMHigherDim.DMS.realShift T) :=
    LBMHigherDim.DMS.measurable_realShift_uncurry.comp (measurable_const.prodMk measurable_id)
  have hL : ∫⁻ p, ENNReal.ofReal (jInt ξ (glueEnv p) 0) * fO (envFlow (-(T : ℝ)) (glueEnv p))
      ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) =
      ∫⁻ X, Jf X * K (stopAt T X, LBMHigherDim.DMS.realShift T X) ∂(critPastLaw ξ) := by
    rw [← PathMeasure.lintegral_comp_snd_fst (μ₁ := BouRabeeGwynne.realWienerLaw)
      (ν := (Measure.dirac (0 : DistRd 1)).prod circleLaw)
      (g := fun X => Jf X * K (stopAt T X, LBMHigherDim.DMS.realShift T X))
      (hJf.mul (hK.comp ((PathMeasure.measurable_stopAt T).prodMk hsh)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with p hp
    obtain ⟨⟨B, X⟩, x⟩ := p
    simp only at hp ⊢
    simp only [hfO_def]
    rw [PathMeasure.jInt_glueEnv_zero ξ hp x, PathMeasure.revStop_fwdPath_envFlow_glueEnv T B hp x,
      PathMeasure.pastHalf_envFlow_glueEnv T B X x]
  have hg : Measurable fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => Jf z.2 * K (PathMeasure.revStop T z.1, z.2) :=
    (hJf.comp measurable_snd).mul
      (hK.comp (((PathMeasure.measurable_revStop T).comp measurable_fst).prodMk measurable_snd))
  have hR : ∫⁻ p, ENNReal.ofReal (jInt ξ (glueEnv p) 0) * fO (glueEnv p)
      ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) =
      ∫⁻ X, Jf X * ∫⁻ B, K (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) := by
    calc _ = ∫⁻ p, (fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => Jf z.2 * K (PathMeasure.revStop T z.1, z.2)) p.1
            ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
              ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with p hp
          obtain ⟨⟨B, X⟩, x⟩ := p
          simp only at hp ⊢
          simp only [hfO_def]
          rw [PathMeasure.jInt_glueEnv_zero ξ hp x, PathMeasure.revStop_fwdPath_glueEnv T B X x,
            PathMeasure.pastHalf_glueEnv B hp x]
      _ = ∫⁻ z, Jf z.2 * K (PathMeasure.revStop T z.1, z.2)
            ∂(BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)) := PathMeasure.lintegral_comp_fst_prob hg
      _ = ∫⁻ X, ∫⁻ B, Jf X * K (PathMeasure.revStop T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) :=
          lintegral_prod_symm _ hg.aemeasurable
      _ = _ := by
          refine lintegral_congr fun X => ?_
          rw [lintegral_const_mul (f := fun B => K (PathMeasure.revStop T B, X)) _
              (hK.comp ((PathMeasure.measurable_revStop T).prodMk measurable_const)),
            PathMeasure.lintegral_revStop_realWienerLaw T (F := fun b => K (b, X))
              (hK.comp (measurable_id.prodMk measurable_const))]
  rw [hL, hR] at hmain
  exact hmain

/-- **CD-R Lemma R3.2, product form** (conditional on R2d):
`N(F(X|_T) · H(X_{T+·} − X_T)) = E_W[F(B|_T)] · N(H)` for measurable `F, H ≥ 0`. -/
theorem lintegral_critN_regen_mul_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ≥0) {F H : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H) :
    ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
        (F (stopAt T X) * H (LBMHigherDim.DMS.realShift T X)) ∂(critPastLaw ξ) =
      (∫⁻ B, F (stopAt T B) ∂BouRabeeGwynne.realWienerLaw) *
        ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) * H X ∂(critPastLaw ξ) := by
  have h := lintegral_critN_regen_of hR2d hξ T (K := fun p => F p.1 * H p.2)
    ((hF.comp measurable_fst).mul (hH.comp measurable_snd))
  simp only at h
  rw [h]
  have hc : ∀ X, ∫⁻ B, F (stopAt T B) * H X ∂BouRabeeGwynne.realWienerLaw =
      (∫⁻ B, F (stopAt T B) ∂BouRabeeGwynne.realWienerLaw) * H X := fun X =>
    lintegral_mul_const _ (hF.comp (PathMeasure.measurable_stopAt T))
  simp_rw [hc]
  rw [← lintegral_const_mul (f := fun X => ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) * H X) _
    ((PathMeasure.measurable_critJ ξ).mul hH)]
  refine lintegral_congr fun X => ?_
  ring

end CriticalCase.CD.Radial
