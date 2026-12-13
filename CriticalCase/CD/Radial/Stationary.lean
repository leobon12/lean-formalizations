import CriticalCase.CD.Radial.CritLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import ConformalDimension.Field.FieldShift

/-!
# R2d: `Ψ_u`-invariance of `P_*` (CD-R R2.11) and the `P_*` package (packet P-CD-R2d)

Source: CD Prop 3.2 (l. 390–445), l. 1136–1138; blueprint `blueprint/CD-R.md` R2.11–R2.12.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace Stationary

variable {d : ℕ}

/-! ### Twins at `a = 0` of the clock facts (CDL `Functionals`, `Cocycles`), on `critGood` -/

section Clock

variable {ξ : ℝ} {ω : envSpace d}

theorem hasDerivAt_jInt (hω : ω ∈ critGood d ξ) (t : ℝ) :
    HasDerivAt (jInt ξ ω) (Real.exp (ξ * ω.1 t)) t := by
  have e : jInt ξ ω = fun s => jInt ξ ω 0 + ∫ v in (0 : ℝ)..s, Real.exp (ξ * ω.1 v) :=
    funext fun s => jInt_eq_add_crit hω 0 s
  rw [e]
  exact ((continuous_expPath ξ ω).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem continuous_jInt (hω : ω ∈ critGood d ξ) : Continuous (jInt ξ ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_jInt hω t).continuousAt

theorem tendsto_jInt_atBot (ξ : ℝ) (ω : envSpace d) : Tendsto (jInt ξ ω) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero (f := fun v => Real.exp (ξ * ω.1 v)) (μ := volume) tendsto_id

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

theorem qProc_pos (hω : ω ∈ critGood d ξ) (t : ℝ) : 0 < qProc ξ ω t :=
  div_pos (Real.exp_pos _) (jInt_pos_crit hω t)

theorem continuous_qProc (hω : ω ∈ critGood d ξ) : Continuous (qProc ξ ω) :=
  (continuous_expPath ξ ω).div (continuous_jInt hω) fun t => (jInt_pos_crit hω t).ne'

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

theorem strictMono_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : StrictMono (tClock ξ 0 ω) := by
  have e : tClock ξ 0 ω = (uIso hξ hω).symm := funext (tClock_eq_symm hξ hω)
  rw [e]
  exact (uIso hξ hω).symm.strictMono

/-- `Y_u = q(t(u))/ξ² > 0` on `critGood` (no hitting of zero). -/
theorem yProc_pos (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) : 0 < yProc ξ 0 ω u :=
  div_pos (qProc_pos hω _) (by positivity)

theorem continuous_yProc (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : Continuous (yProc ξ 0 ω) :=
  ((continuous_qProc hω).comp (continuous_tClock hξ hω)).div_const _

/-- The clock density: `t'(u) = (ξ Y_u)⁻¹` on `critGood` (CD (3.6): `t(u) = ξ⁻¹ ∫_0^u dv/Y_v`). -/
theorem hasDerivAt_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    HasDerivAt (tClock ξ 0 ω) (ξ * yProc ξ 0 ω u)⁻¹ u := by
  have hq := qProc_pos hω (tClock ξ 0 ω u)
  have h := (hasDerivAt_uClock hξ hω (tClock ξ 0 ω u)).of_local_left_inverse
    (continuous_tClock hξ hω).continuousAt (div_pos hq hξ).ne'
    (Eventually.of_forall fun y => uClock_tClock hξ hω y)
  refine h.congr_deriv ?_
  rw [yProc]
  field_simp

/-- **(3.6), the clock**: `t(u) = ∫_0^u (ξ Y_v)⁻¹ dv` on `critGood`. -/
theorem integral_inv_yProc (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    ∫ v in (0 : ℝ)..u, (ξ * yProc ξ 0 ω v)⁻¹ = tClock ξ 0 ω u := by
  have hc : Continuous fun v => (ξ * yProc ξ 0 ω v)⁻¹ :=
    (continuous_const.mul (continuous_yProc hξ hω)).inv₀ fun v => (mul_pos hξ (yProc_pos hξ hω v)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := tClock ξ 0 ω)
    (fun v _ => hasDerivAt_tClock hξ hω v) (hc.intervalIntegrable _ _), tClock_zero_crit hξ hω, sub_zero]

/-- `J_{t(u)} = e^{ξu} J_0` on `critGood` (CD (3.7)). -/
theorem jInt_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    jInt ξ ω (tClock ξ 0 ω u) = Real.exp (ξ * u) * jInt ξ ω 0 := by
  have h := uClock_tClock hξ hω u
  rw [uClock_of_mem hω.1.1] at h
  have hJ0 := jInt_pos_crit hω 0
  have hJ := jInt_pos_crit hω (tClock ξ 0 ω u)
  have h2 : Real.log (jInt ξ ω (tClock ξ 0 ω u) / jInt ξ ω 0) = ξ * u := by
    field_simp at h ⊢; linarith
  have h3 := Real.exp_log (div_pos hJ hJ0)
  rw [h2] at h3
  field_simp at h3 ⊢
  linarith

/-- **(3.6), the path**: `w(t(u)) = u + ξ⁻¹ log(Y_u/Y_0)` on `critGood`. -/
theorem path_tClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    ω.1 (tClock ξ 0 ω u) = u + ξ⁻¹ * Real.log (yProc ξ 0 ω u / yProc ξ 0 ω 0) := by
  have hJ0 := jInt_pos_crit hω 0
  have e : yProc ξ 0 ω u / yProc ξ 0 ω 0 = Real.exp (ξ * ω.1 (tClock ξ 0 ω u) - ξ * u) := by
    rw [yProc, yProc, tClock_zero_crit hξ hω, qProc, qProc, jInt_tClock hξ hω u, hω.1.1.1, mul_zero,
      Real.exp_zero, Real.exp_sub]
    field_simp
  rw [e, Real.log_exp]
  field_simp
  ring

end Clock

/-! ### Cocycles on `critGood` (twins of CDL `uClock_envFlow`, `tClock_envFlow`, `uShift_add`, `yProc_uShift`) -/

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

/-- `Ψ_{w+w'} = Ψ_w ∘ Ψ_{w'}` on `critGood` (twin of CDL `uShift_add`). -/
theorem uShift_add (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (w w' : ℝ) :
    uShift ξ 0 (w + w') ω = uShift ξ 0 w (uShift ξ 0 w' ω) := by
  rw [show uShift ξ 0 w' ω = envFlow (tClock ξ 0 ω w') ω from rfl, uShift_envFlow hξ hω,
    uClock_tClock hξ hω, add_comm w' w]

/-- `t(v)(Ψ_{u₀} ω) = t(u₀ + v)(ω) − t(u₀)(ω)` on `critGood` (twin of CDL `tClock_uShift`). -/
theorem tClock_uShift (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u₀ v : ℝ) :
    tClock ξ 0 (uShift ξ 0 u₀ ω) v = tClock ξ 0 ω (u₀ + v) - tClock ξ 0 ω u₀ := by
  rw [uShift, tClock_envFlow hξ hω, uClock_tClock hξ hω]

/-- `Y_v(Ψ_{u₀} ω) = Y_{u₀+v}(ω)` on `critGood` (twin of CDL `yProc_uShift`). -/
theorem yProc_uShift (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u₀ v : ℝ) :
    yProc ξ 0 (uShift ξ 0 u₀ ω) v = yProc ξ 0 ω (u₀ + v) := by
  rw [yProc, yProc, tClock_uShift hξ hω, uShift, qProc_envFlow, add_sub_cancel]

/-- The path of `Ψ_{u₀} ω`: `w(t(u₀) + ·) − w(t(u₀))`. -/
theorem uShift_fst_apply (u₀ t : ℝ) (ω : envSpace d) :
    (uShift ξ 0 u₀ ω).1 t = ω.1 (tClock ξ 0 ω u₀ + t) - ω.1 (tClock ξ 0 ω u₀) := rfl

end Cocycle

/-! ### Measurable versions of the clock and of `Y` (`a = 0`; CDL's `measurable_tClock_uncurry` needs `0 < a`) -/

section Meas

variable {ξ : ℝ}

open Classical in
/-- `t(u)(ω)` on `critGood`, `0` elsewhere (jointly measurable). -/
def tC (ξ : ℝ) (p : ℝ × envSpace d) : ℝ := if p.2 ∈ critGood d ξ then tClock ξ 0 p.2 p.1 else 0

theorem tC_of_mem {u : ℝ} {ω : envSpace d} (hω : ω ∈ critGood d ξ) : tC ξ (u, ω) = tClock ξ 0 ω u := by
  simp [tC, hω]

theorem measurable_tC (hξ : 0 < ξ) : Measurable (tC (d := d) ξ) := by
  classical
  refine measurable_of_Iic fun x => ?_
  have e : tC (d := d) ξ ⁻¹' Iic x =
      ({p | p.2 ∈ critGood d ξ} ∩ {p | p.1 ≤ uClock ξ 0 p.2 x}) ∪
        ({p | p.2 ∈ critGood d ξ}ᶜ ∩ {_p | (0 : ℝ) ≤ x}) := by
    ext p
    by_cases hp : p.2 ∈ critGood d ξ
    · simp [tC, hp, tClock_le_iff hξ hp]
    · simp [tC, hp]
  rw [e]
  have hG : MeasurableSet {p : ℝ × envSpace d | p.2 ∈ critGood d ξ} :=
    measurable_snd (measurableSet_critGood ξ)
  exact (hG.inter (measurableSet_le measurable_fst ((measurable_uClock ξ 0 x).comp measurable_snd))).union
    (hG.compl.inter (MeasurableSet.const _))

/-- `Y_u(ω)` through the measurable clock (equal to `yProc ξ 0 ω u` on `critGood`). -/
def yC (ξ : ℝ) (p : ℝ × envSpace d) : ℝ := qProc ξ p.2 (tC ξ p) / ξ ^ 2

theorem yC_of_mem {u : ℝ} {ω : envSpace d} (hω : ω ∈ critGood d ξ) : yC ξ (u, ω) = yProc ξ 0 ω u := by
  rw [yC, tC_of_mem hω, yProc]

theorem measurable_yC (hξ : 0 < ξ) : Measurable (yC (d := d) ξ) :=
  ((measurable_qProc_uncurry ξ).comp ((measurable_tC hξ).prodMk measurable_snd)).div_const _

/-- The regularized u-shift: `Ψ_u ω = θ_{t(u)} ω` on `critGood` (jointly measurable in `(u, ω)`). -/
def uShiftC (ξ u : ℝ) (ω : envSpace d) : envSpace d := envFlow (tC ξ (u, ω)) ω

theorem uShiftC_of_mem {u : ℝ} {ω : envSpace d} (hω : ω ∈ critGood d ξ) : uShiftC ξ u ω = uShift ξ 0 u ω := by
  rw [uShiftC, tC_of_mem hω, uShift]

theorem measurable_uShiftC_uncurry (hξ : 0 < ξ) : Measurable fun p : ℝ × envSpace d => uShiftC ξ p.1 p.2 :=
  measurable_envFlow.comp ((measurable_tC hξ).prodMk measurable_snd)

theorem measurable_uShiftC (hξ : 0 < ξ) (u : ℝ) : Measurable (uShiftC (d := d) ξ u) :=
  (measurable_uShiftC_uncurry hξ).comp (measurable_const.prodMk measurable_id)

open Classical in
/-- The continuous `u`-time process `u ↦ Y_u(ω)` as an element of `C(ℝ, ℝ)` (constant `1` off `critGood`). -/
def yPath (ξ : ℝ) (ω : envSpace d) : C(ℝ, ℝ) :=
  if h : 0 < ξ ∧ ω ∈ critGood d ξ then ⟨yProc ξ 0 ω, continuous_yProc h.1 h.2⟩ else 1

theorem yPath_apply_of_mem (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (u : ℝ) :
    yPath ξ ω u = yProc ξ 0 ω u := by
  simp [yPath, hξ, hω]

theorem measurable_yPath (hξ : 0 < ξ) : Measurable (yPath (d := d) ξ) := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have e : (fun ω : envSpace d => yPath ξ ω u) = fun ω => if ω ∈ critGood d ξ then yC ξ (u, ω) else 1 := by
    funext ω
    by_cases hω : ω ∈ critGood d ξ
    · simp only [hω, ↓reduceIte, yPath_apply_of_mem hξ hω, yC_of_mem hω]
    · simp [yPath, hω]
  rw [e]
  exact Measurable.ite (measurableSet_critGood ξ) ((measurable_yC hξ).comp (measurable_const.prodMk measurable_id))
    measurable_const

end Meas

/-! ### Two generic measure-theoretic tools -/

section Generic

/-- Laws on `C(ℝ, ℝ)` are determined by their finite-dimensional laws: equal images under the coercion to the
product space `ℝ → ℝ` (product σ-algebra) give equal laws (`ContinuousMap.borel_eq_iSup_comap_eval`). -/
theorem ext_of_map_coe {μ ν : Measure C(ℝ, ℝ)}
    (h : μ.map (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) = ν.map (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ))) : μ = ν := by
  have hm : Measurable fun f : C(ℝ, ℝ) => (f : ℝ → ℝ) :=
    measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  ext s hs
  set e := MeasurableEquiv.continuousMapToFun ℝ ℝ
  have hs' : MeasurableSet (e '' s) := e.measurableSet_image.2 hs
  obtain ⟨T, hT, hTs⟩ := MeasurableSpace.measurableSet_comap.1 hs'
  have hs_eq : s = (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) ⁻¹' T := by
    ext f
    have h1 : e f ∈ e '' s ↔ f ∈ s := e.injective.mem_set_image
    rw [← h1, ← hTs]
    rfl
  rw [hs_eq, ← Measure.map_apply hm hT, h, Measure.map_apply hm hT]

/-- **Skew-product invariance.** If `f` preserves `μ` and every `φ r` preserves `ν`, then
`(x, y) ↦ (f x, φ_{s(x)} y)` preserves `μ ⊗ ν` (the fibrewise shift of an independent coordinate). -/
theorem map_prod_skew {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → X} (hf : Measurable f) (hfμ : μ.map f = μ)
    {s : X → ℝ} (hs : Measurable s) {φ : ℝ → Y → Y} (hφ : Measurable fun p : ℝ × Y => φ p.1 p.2)
    (hφν : ∀ r, ν.map (φ r) = ν) :
    (μ.prod ν).map (fun p => (f p.1, φ (s p.1) p.2)) = μ.prod ν := by
  have hF : Measurable fun p : X × Y => (f p.1, φ (s p.1) p.2) :=
    (hf.comp measurable_fst).prodMk (hφ.comp ((hs.comp measurable_fst).prodMk measurable_snd))
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hF (hA.prod hB), Measure.prod_apply (hF (hA.prod hB))]
  have e : ∀ x, ν (Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, φ (s p.1) p.2)) ⁻¹' A ×ˢ B)) =
      A.indicator (fun _ => ν B) (f x) := by
    intro x
    by_cases hx : f x ∈ A
    · rw [indicator_of_mem hx]
      have : Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, φ (s p.1) p.2)) ⁻¹' A ×ˢ B) = φ (s x) ⁻¹' B := by
        ext y; simp [hx]
      have hφx : Measurable (φ (s x)) := hφ.comp (measurable_const.prodMk measurable_id)
      rw [this, ← Measure.map_apply hφx hB, hφν]
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, φ (s p.1) p.2)) ⁻¹' A ×ˢ B) = ∅ := by
        ext y; simp [hx]
      rw [this, measure_empty]
  simp_rw [e]
  rw [lintegral_indicator_const_comp hf hA, ← Measure.map_apply hf hA, hfμ, mul_comm]

end Generic

/-! ### The reconstruction map: the path `w` is a measurable function of the `u`-time process `Y` -/

section Recon

variable {ξ : ℝ}

/-- `I_f(u) = ∫_0^u (ξ f)⁻¹` (for `f = Y` this is the clock `t(u)` of CD (3.6)). -/
def clockI (ξ : ℝ) (f : C(ℝ, ℝ)) (u : ℝ) : ℝ := ∫ r in (0 : ℝ)..u, (ξ * f r)⁻¹

/-- Positive paths whose clock `I_f` is unbounded in both directions (a measurable set). -/
def goodY (ξ : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∀ r, 0 < f r} ∩ {f | ∀ M : ℕ, ∃ N : ℕ, (M : ℝ) ≤ clockI ξ f N} ∩
    {f | ∀ M : ℕ, ∃ N : ℕ, clockI ξ f (-(N : ℝ)) ≤ -(M : ℝ)}

/-- The inverse clock `I_f⁻¹(t)`. -/
def invI (ξ : ℝ) (f : C(ℝ, ℝ)) (t : ℝ) : ℝ := sInf {u | t ≤ clockI ξ f u}

open Classical in
/-- **The reconstruction map** (CD-R R2.11, two-sided): `w(t) = U + ξ⁻¹ log(f(U)/f(0))`, `U = I_f⁻¹(t)`
(CD (3.6) read backwards); junk value `0` off `goodY`. -/
def recon (ξ : ℝ) (f : C(ℝ, ℝ)) (t : ℝ) : ℝ :=
  if f ∈ goodY ξ then invI ξ f t + ξ⁻¹ * Real.log (f (invI ξ f t) / f 0) else 0

theorem hasDerivAt_clockI (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : ∀ r, 0 < f r) (u : ℝ) :
    HasDerivAt (clockI ξ f) (ξ * f u)⁻¹ u :=
  (((continuous_const.mul f.continuous).inv₀ fun r => (mul_pos hξ (hf r)).ne').integral_hasStrictDerivAt
    0 u).hasDerivAt

theorem strictMono_clockI (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : ∀ r, 0 < f r) : StrictMono (clockI ξ f) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_clockI hξ hf u).deriv]; exact inv_pos.2 (mul_pos hξ (hf u))

theorem continuous_clockI (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : ∀ r, 0 < f r) : Continuous (clockI ξ f) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_clockI hξ hf u).continuousAt

theorem tendsto_clockI_atTop (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : f ∈ goodY ξ) :
    Tendsto (clockI ξ f) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (strictMono_clockI hξ hf.1.1).monotone fun b => ?_
  obtain ⟨N, hN⟩ := hf.1.2 ⌈b⌉₊
  exact ⟨N, (Nat.le_ceil b).trans hN⟩

theorem tendsto_clockI_atBot (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : f ∈ goodY ξ) :
    Tendsto (clockI ξ f) atBot atBot := by
  refine tendsto_atBot_atBot_of_monotone (strictMono_clockI hξ hf.1.1).monotone fun b => ?_
  obtain ⟨N, hN⟩ := hf.2 ⌈-b⌉₊
  refine ⟨-(N : ℝ), hN.trans ?_⟩
  have := Nat.le_ceil (-b)
  linarith

/-- On `goodY`, the clock is an increasing bijection of `ℝ`. -/
def clockIso (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : f ∈ goodY ξ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (clockI ξ f) (strictMono_clockI hξ hf.1.1)
    ((continuous_clockI hξ hf.1.1).surjective (tendsto_clockI_atTop hξ hf) (tendsto_clockI_atBot hξ hf))

theorem invI_eq_symm (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : f ∈ goodY ξ) (t : ℝ) :
    invI ξ f t = (clockIso hξ hf).symm t := by
  have e : {u | t ≤ clockI ξ f u} = Ici ((clockIso hξ hf).symm t) := by
    ext u
    simp only [mem_ofPred_eq, mem_Ici, OrderIso.symm_apply_le]
    rfl
  rw [invI, e, csInf_Ici]

theorem invI_le_iff (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : f ∈ goodY ξ) {t x : ℝ} :
    invI ξ f t ≤ x ↔ t ≤ clockI ξ f x := by
  rw [invI_eq_symm hξ hf, OrderIso.symm_apply_le]
  rfl

theorem invI_clockI (hξ : 0 < ξ) {f : C(ℝ, ℝ)} (hf : f ∈ goodY ξ) (u : ℝ) : invI ξ f (clockI ξ f u) = u := by
  rw [invI_eq_symm hξ hf]
  exact (clockIso hξ hf).symm_apply_apply u

theorem measurable_clockI (ξ u : ℝ) : Measurable fun f : C(ℝ, ℝ) => clockI ξ f u := by
  have hj : Measurable fun p : C(ℝ, ℝ) × ℝ => (ξ * p.1 p.2)⁻¹ :=
    (measurable_const.mul (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable).inv
  have h1 : ∀ a b : ℝ, Measurable fun f : C(ℝ, ℝ) => ∫ r in Ioc a b, (ξ * f r)⁻¹ := fun a b =>
    (hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable
  exact (h1 0 u).sub (h1 u 0)

theorem measurableSet_goodY (ξ : ℝ) : MeasurableSet (goodY ξ) := by
  have hpos : {f : C(ℝ, ℝ) | ∀ r, 0 < f r} = ⋂ n : ℕ, {f : C(ℝ, ℝ) | MapsTo (⇑f) (Icc (-(n : ℝ)) n) (Ioi 0)} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, MapsTo, mem_Icc, mem_Ioi]
    constructor
    · intro h n r _; exact h r
    · intro h r
      obtain ⟨n, hn⟩ := exists_nat_ge |r|
      exact h n ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
  have h2 : {f : C(ℝ, ℝ) | ∀ M : ℕ, ∃ N : ℕ, (M : ℝ) ≤ clockI ξ f N} =
      ⋂ M : ℕ, ⋃ N : ℕ, {f | (M : ℝ) ≤ clockI ξ f N} := by
    ext f; simp
  have h3 : {f : C(ℝ, ℝ) | ∀ M : ℕ, ∃ N : ℕ, clockI ξ f (-(N : ℝ)) ≤ -(M : ℝ)} =
      ⋂ M : ℕ, ⋃ N : ℕ, {f | clockI ξ f (-(N : ℝ)) ≤ -(M : ℝ)} := by
    ext f; simp
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · rw [hpos]
    exact MeasurableSet.iInter fun n =>
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi).measurableSet
  · rw [h2]
    exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
      measurableSet_le measurable_const (measurable_clockI ξ _)
  · rw [h3]
    exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
      measurableSet_le (measurable_clockI ξ _) measurable_const

open Classical in
/-- The inverse clock on `goodY`, `0` elsewhere (measurable). -/
def invIG (ξ : ℝ) (f : C(ℝ, ℝ)) (t : ℝ) : ℝ := if f ∈ goodY ξ then invI ξ f t else 0

theorem measurable_invIG (hξ : 0 < ξ) (t : ℝ) : Measurable fun f : C(ℝ, ℝ) => invIG ξ f t := by
  classical
  refine measurable_of_Iic fun x => ?_
  have e : (fun f : C(ℝ, ℝ) => invIG ξ f t) ⁻¹' Iic x =
      (goodY ξ ∩ {f | t ≤ clockI ξ f x}) ∪ ((goodY ξ)ᶜ ∩ {_f | (0 : ℝ) ≤ x}) := by
    ext f
    by_cases hf : f ∈ goodY ξ
    · simp [invIG, hf, invI_le_iff hξ hf]
    · simp [invIG, hf]
  rw [e]
  exact ((measurableSet_goodY ξ).inter (measurableSet_le measurable_const (measurable_clockI ξ x))).union
    ((measurableSet_goodY ξ).compl.inter (MeasurableSet.const _))

theorem measurable_recon (hξ : 0 < ξ) : Measurable (recon ξ) := by
  classical
  refine measurable_pi_iff.2 fun t => ?_
  have hev : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable
  have h1 : Measurable fun f : C(ℝ, ℝ) => f (invIG ξ f t) := hev.comp (measurable_id.prodMk (measurable_invIG hξ t))
  have h0 : Measurable fun f : C(ℝ, ℝ) => f 0 := ContinuousMap.measurable_eval 0
  have e : (fun f : C(ℝ, ℝ) => recon ξ f t) = fun f =>
      if f ∈ goodY ξ then invIG ξ f t + ξ⁻¹ * Real.log (f (invIG ξ f t) / f 0) else 0 := by
    funext f
    by_cases hf : f ∈ goodY ξ <;> simp [recon, invIG, hf]
  rw [e]
  exact Measurable.ite (measurableSet_goodY ξ)
    ((measurable_invIG hξ t).add (measurable_const.mul (h1.div h0).log)) measurable_const

variable {ω : envSpace d}

theorem clockI_yPath (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) : clockI ξ (yPath ξ ω) u = tClock ξ 0 ω u := by
  rw [clockI]
  simp_rw [yPath_apply_of_mem hξ hω]
  exact integral_inv_yProc hξ hω u

theorem yPath_mem_goodY (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : yPath ξ ω ∈ goodY ξ := by
  refine ⟨⟨fun r => ?_, fun M => ?_⟩, fun M => ?_⟩
  · rw [yPath_apply_of_mem hξ hω]; exact yProc_pos hξ hω r
  · refine ⟨⌈uClock ξ 0 ω M⌉₊, ?_⟩
    rw [clockI_yPath hξ hω]
    calc (M : ℝ) = tClock ξ 0 ω (uClock ξ 0 ω M) := (tClock_uClock hξ hω _).symm
      _ ≤ _ := (strictMono_tClock hξ hω).monotone (Nat.le_ceil _)
  · refine ⟨⌈-uClock ξ 0 ω (-(M : ℝ))⌉₊, ?_⟩
    rw [clockI_yPath hξ hω]
    calc tClock ξ 0 ω (-(⌈-uClock ξ 0 ω (-(M : ℝ))⌉₊ : ℝ)) ≤ tClock ξ 0 ω (uClock ξ 0 ω (-(M : ℝ))) := by
          refine (strictMono_tClock hξ hω).monotone ?_
          have := Nat.le_ceil (-uClock ξ 0 ω (-(M : ℝ)))
          linarith
      _ = -(M : ℝ) := tClock_uClock hξ hω _

/-- **Reconstruction identity**: on `critGood`, the path is the reconstruction of the `u`-time process. -/
theorem recon_yPath (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (t : ℝ) : recon ξ (yPath ξ ω) t = ω.1 t := by
  have hg := yPath_mem_goodY hξ hω
  have hinv : invI ξ (yPath ξ ω) t = uClock ξ 0 ω t := by
    conv_lhs => rw [← tClock_uClock hξ hω t, ← clockI_yPath hξ hω]
    exact invI_clockI hξ hg _
  simp only [recon, hg, ↓reduceIte]
  rw [hinv, yPath_apply_of_mem hξ hω, yPath_apply_of_mem hξ hω, ← path_tClock hξ hω, tClock_uClock hξ hω]

end Recon

/-! ### The `u`-shift of the process `Y` and the path marginal -/

section Shift

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- `f ↦ f(c + ·)` on `C(ℝ, ℝ)`. -/
def shiftC (c : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun u => f (c + u), by fun_prop⟩

@[simp] theorem shiftC_apply (c u : ℝ) (f : C(ℝ, ℝ)) : shiftC c f u = f (c + u) := rfl

theorem measurable_shiftC (c : ℝ) : Measurable (shiftC c) :=
  ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval (c + u)

theorem measurable_coeC : Measurable fun f : C(ℝ, ℝ) => (f : ℝ → ℝ) :=
  measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t

theorem yPath_uShift (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (c : ℝ) :
    yPath ξ (uShift ξ 0 c ω) = shiftC c (yPath ξ ω) := by
  ext u
  rw [yPath_apply_of_mem hξ (uShift_mem_critGood hω c), shiftC_apply, yPath_apply_of_mem hξ hω,
    yProc_uShift hξ hω]

theorem ae_critGood (hξ : 0 < ξ) [IsProbabilityMeasure μG] : ∀ᵐ ω ∂(critLaw d ξ μG), ω ∈ critGood d ξ :=
  (ae_critGood_critLaw hξ).2

theorem map_coe_yPath (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => ((yPath ξ ω : C(ℝ, ℝ)) : ℝ → ℝ)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_critGood hξ] with ω hω
  funext u
  exact yPath_apply_of_mem hξ hω u

theorem map_coe_shiftC_yPath (hξ : 0 < ξ) [IsProbabilityMeasure μG] (c : ℝ) :
    (critLaw d ξ μG).map (fun ω => ((shiftC c (yPath ξ ω) : C(ℝ, ℝ)) : ℝ → ℝ)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_critGood hξ] with ω hω
  funext u
  exact yPath_apply_of_mem hξ hω (c + u)

/-- R2c's headline (two-sided stationarity of `Y`, for `c ≥ 0`, on `ℝ → ℝ`) transferred to the continuous process
`yPath` on `C(ℝ, ℝ)`, and extended to every `c ∈ ℝ`. -/
theorem map_shiftC_yPath_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (c : ℝ) :
    ((critLaw d ξ μG).map (yPath ξ)).map (shiftC c) = (critLaw d ξ μG).map (yPath ξ) := by
  have hY := measurable_yPath (d := d) hξ
  have hpos : ∀ c' : ℝ, 0 ≤ c' →
      ((critLaw d ξ μG).map (yPath ξ)).map (shiftC c') = (critLaw d ξ μG).map (yPath ξ) := by
    intro c' hc'
    refine ext_of_map_coe ?_
    rw [Measure.map_map measurable_coeC (measurable_shiftC c'),
      Measure.map_map (measurable_coeC.comp (measurable_shiftC c')) hY, Measure.map_map measurable_coeC hY]
    have h1 := map_coe_shiftC_yPath (μG := μG) hξ c'
    have h0 := map_coe_yPath (μG := μG) hξ
    exact h1.trans ((H2c hξ hG hc').trans h0.symm)
  rcases le_or_gt 0 c with hc | hc
  · exact hpos c hc
  · conv_lhs => rw [← hpos (-c) (by linarith)]
    rw [Measure.map_map (measurable_shiftC c) (measurable_shiftC (-c))]
    have e : shiftC c ∘ shiftC (-c) = id := by
      funext f; ext u; simp
    rw [e, Measure.map_id]

/-- **The path marginal** (CD-R R2.11, step 3, via the reconstruction map): the path of `Ψ_c ω` has the law of the
path of `ω` under `P_*`, for every `c ∈ ℝ`; conditional on R2c's headline. -/
theorem map_uShiftC_fst_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (c : ℝ) :
    (critLaw d ξ μG).map (fun ω => (uShiftC ξ c ω).1) = (critLaw d ξ μG).map Prod.fst := by
  have hY := measurable_yPath (d := d) hξ
  have hR := measurable_recon hξ
  refine ext_of_map_coe ?_
  have hm1 : Measurable fun ω : envSpace d => (uShiftC ξ c ω).1 := measurable_fst.comp (measurable_uShiftC hξ c)
  rw [Measure.map_map measurable_coeC hm1, Measure.map_map measurable_coeC measurable_fst]
  have e1 : (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) ∘ (fun ω : envSpace d => (uShiftC ξ c ω).1) =ᵐ[critLaw d ξ μG]
      recon ξ ∘ (shiftC c ∘ yPath ξ) := by
    filter_upwards [ae_critGood hξ] with ω hω
    funext t
    simp only [Function.comp]
    rw [uShiftC_of_mem hω, ← yPath_uShift hξ hω c, recon_yPath hξ (uShift_mem_critGood hω c)]
  have e2 : (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) ∘ (Prod.fst : envSpace d → C(ℝ, ℝ)) =ᵐ[critLaw d ξ μG]
      recon ξ ∘ yPath ξ := by
    filter_upwards [ae_critGood hξ] with ω hω
    funext t
    simp only [Function.comp]
    rw [recon_yPath hξ hω]
  rw [Measure.map_congr e1, Measure.map_congr e2, ← Measure.map_map hR ((measurable_shiftC c).comp hY),
    ← Measure.map_map (measurable_shiftC c) hY, map_shiftC_yPath_of H2c hξ hG c, Measure.map_map hR hY]

end Shift

/-! ### The product form `P_* = (path law) ⊗ μG ⊗ Haar` and the clock as a function of the path -/

section Product

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- The law of the two-sided radial path under `P_*`: `twoSidedPath_*(W ⊗ critPastLaw)`. -/
def pathLaw (ξ : ℝ) : Measure C(ℝ, ℝ) :=
  (BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).map LBMHigherDim.Copy.twoSidedPath

theorem isProbabilityMeasure_pathLaw (hξ : 0 < ξ) : IsProbabilityMeasure (pathLaw ξ) := by
  have := isProbabilityMeasure_critPastLaw hξ
  unfold pathLaw; infer_instance

/-- `P_* = pathLaw ⊗ (μG ⊗ Haar)`: the residual field and the phase are independent of the radial path. -/
theorem critLaw_eq_prod (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    critLaw d ξ μG = (pathLaw ξ).prod (μG.prod circleLaw) := by
  have := isProbabilityMeasure_critPastLaw hξ
  have e : (glueEnv : _ → envSpace d) = Prod.map LBMHigherDim.Copy.twoSidedPath id := rfl
  rw [critLaw, e, ← Measure.map_prod_map _ _ continuous_twoSidedPath.measurable measurable_id, Measure.map_id,
    pathLaw]

/-- The clock `t(u)` depends on the path only. -/
theorem tC_snd (u : ℝ) (w : C(ℝ, ℝ)) (x x' : DistRd d × UnitAddCircle) :
    tC ξ (u, ((w, x) : envSpace d)) = tC ξ (u, ((w, x') : envSpace d)) := rfl

end Product

/-! ### `Ψ_u`-invariance of `P_*` (CD-R R2.11), conditional on R2c's headline -/

section Invariance

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- `Ψ_u`-invariance of `P_*` for the measurable version `uShiftC` (conditional on R2c's headline). -/
theorem map_uShiftC_critLaw_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    (critLaw d ξ μG).map (uShiftC ξ u) = critLaw d ξ μG := by
  have := isProbabilityMeasure_pathLaw hξ
  set x₀ : DistRd d × UnitAddCircle := (0, 0)
  set sW : C(ℝ, ℝ) → ℝ := fun w => tC ξ (u, ((w, x₀) : envSpace d)) with hsW_def
  have hsW : Measurable sW :=
    (measurable_tC hξ).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  set f : C(ℝ, ℝ) → C(ℝ, ℝ) := fun w => GMCTilings.pathShift (sW w) w with hf_def
  have hf : Measurable f := GMCTilings.Cone.measurable_pathShift_uncurry.comp (hsW.prodMk measurable_id)
  set φ : ℝ → DistRd d × UnitAddCircle → DistRd d × UnitAddCircle :=
    fun r x => (distDilate r x.1, x.2 - (r : UnitAddCircle)) with hφ_def
  have hφ : Measurable fun p : ℝ × (DistRd d × UnitAddCircle) => φ p.1 p.2 := by
    have hc : Continuous fun p : ℝ × UnitAddCircle => p.2 - (p.1 : UnitAddCircle) := by fun_prop
    exact (measurable_distDilate_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hc.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hφν : ∀ r, (μG.prod circleLaw).map (φ r) = μG.prod circleLaw := by
    intro r
    have e : φ r = Prod.map (distDilate r) (fun ϑ : UnitAddCircle => ϑ - (r : UnitAddCircle)) := rfl
    rw [e, ← Measure.map_prod_map _ _ (measurable_distDilate r) (measurePreserving_circle_sub r).measurable,
      hG r, (measurePreserving_circle_sub r).map_eq]
  have hUC : uShiftC ξ u = fun ω : envSpace d => (f ω.1, φ (sW ω.1) ω.2) := by
    funext ω
    rfl
  have hfμ : (pathLaw ξ).map f = pathLaw ξ := by
    have h := map_uShiftC_fst_of H2c hξ hG u (μG := μG)
    have e : (fun ω : envSpace d => (uShiftC ξ u ω).1) = f ∘ Prod.fst := by
      rw [hUC]; rfl
    rw [e, ← Measure.map_map hf measurable_fst, critLaw_eq_prod hξ μG, Measure.map_fst_prod, measure_univ,
      one_smul] at h
    exact h
  rw [critLaw_eq_prod hξ μG, hUC]
  exact map_prod_skew hf hfμ hsW hφ hφν

end Invariance

/-! ### Reversibility of the `u`-time process (swap of the two Brownian inputs) -/

section Reversal

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- The mirror form of the two-sided `u`-time process (CD-R R1.2 (b), (c)): `Y_u(y, B₁)` for `u ≥ 0` and
`Y_{−u}(y, B₂)` for `u < 0`. -/
def yMirror (ξ y : ℝ) (B₁ B₂ : C(ℝ≥0, ℝ)) (u : ℝ) : ℝ := if 0 ≤ u then fwdY ξ y B₁ u else fwdY ξ y B₂ (-u)

theorem fwdTau_zero_eq (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) : fwdTau ξ y V 0 = 0 := by
  refine le_antisymm (fwdTau_le_of_hit le_rfl ?_) fwdTau_nonneg
  simp [fwdA_zero]

theorem fwdY_zero_eq (ξ y : ℝ) {V : C(ℝ≥0, ℝ)} (hV : V 0 = 0) : fwdY ξ y V 0 = y := by
  rw [fwdY, fwdTau_zero_eq, Real.toNNReal_zero, hV]
  simp

theorem yMirror_neg (ξ y : ℝ) {B₁ B₂ : C(ℝ≥0, ℝ)} (h₁ : B₁ 0 = 0) (h₂ : B₂ 0 = 0) (u : ℝ) :
    yMirror ξ y B₂ B₁ (-u) = yMirror ξ y B₁ B₂ u := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have h1 : ¬ (0 ≤ u) := not_le.2 hu
    have h2 : 0 ≤ -u := by linarith
    simp [yMirror, h1, h2]
  · subst hu
    simp [yMirror, fwdY_zero_eq ξ y h₁, fwdY_zero_eq ξ y h₂]
  · have h1 : 0 ≤ u := hu.le
    have h2 : ¬ (0 ≤ -u) := by linarith
    simp [yMirror, h1, h2]

theorem measurable_yMirror (ξ : ℝ) :
    Measurable fun z : ℝ × C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => yMirror ξ z.1 z.2.1 z.2.2 := by
  refine measurable_pi_iff.2 fun u => ?_
  unfold yMirror
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte]
    exact (measurable_fwdY_uncurry ξ).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_const))
  · simp only [hu, ↓reduceIte]
    exact (measurable_fwdY_uncurry ξ).comp (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_const))

theorem critGlue_mem (hξ : 0 < ξ) {p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)}
    (hp : 0 < p.1.2.1 ∧ IsGoodPath ξ p.1.1 ∧ IsGoodPath ξ p.1.2.2) : critGlue d ξ p ∈ critGood d ξ :=
  glue_mem_critGood hξ hp.1 hp.2.1 hp.2.2 p.2

/-- On good inputs, the `u`-time process of the glued environment is the mirror form. -/
theorem yProc_critGlue (hξ : 0 < ξ) {p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)}
    (hp : 0 < p.1.2.1 ∧ IsGoodPath ξ p.1.1 ∧ IsGoodPath ξ p.1.2.2) (u : ℝ) :
    yProc ξ 0 (critGlue d ξ p) u = yMirror ξ (p.1.2.1 / ξ ^ 2) p.1.1 p.1.2.2 u := by
  unfold yMirror
  split_ifs with hu
  · exact yProc_glue_eq_fwdY hξ hp.1 hp.2.1 hp.2.2 p.2 hu
  · have h := yProc_neg_eq_fwdY hξ hp.1 hp.2.1 hp.2.2 p.2 (u := -u) (by linarith)
    rwa [neg_neg] at h

/-- `(a, (b, c)) ↦ (c, (b, a))` preserves `μ ⊗ (ν ⊗ μ)`. -/
theorem map_swapOuter_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] :
    (μ.prod (ν.prod μ)).map (fun p => (p.2.2, (p.2.1, p.1))) = μ.prod (ν.prod μ) := by
  have hm : Measurable fun p : α × β × α => (p.2.2, (p.2.1, p.1)) :=
    (measurable_snd.comp measurable_snd).prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  conv_lhs => rw [← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := μ)]
  rw [Measure.map_map hm MeasurableEquiv.prodAssoc.measurable]
  have e : (fun p : α × β × α => (p.2.2, (p.2.1, p.1))) ∘ MeasurableEquiv.prodAssoc =
      Prod.map id Prod.swap ∘ Prod.swap := by
    funext p; rfl
  rw [e, ← Measure.map_map (measurable_id.prodMap measurable_swap) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]

/-- The swap of the two Brownian inputs `B⁺ ↔ B⁻`. -/
def swapIn (p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) :
    (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) :=
  ((p.1.2.2, (p.1.2.1, p.1.1)), p.2)

theorem map_swapIn_critInput (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    (critInput d ξ μG).map swapIn = critInput d ξ μG := by
  have := isProbabilityMeasure_qLaw hξ
  have hm : Measurable fun p : C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ) => (p.2.2, (p.2.1, p.1)) :=
    (measurable_snd.comp measurable_snd).prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have e : (swapIn : _ → (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) =
      Prod.map (fun p : C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ) => (p.2.2, (p.2.1, p.1))) id := rfl
  rw [critInput, e, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id, map_swapOuter_prod]

theorem measurable_yPath_neg (hξ : 0 < ξ) :
    Measurable fun ω : envSpace d => fun u : ℝ => yPath ξ ω (-u) :=
  measurable_pi_iff.2 fun u => (ContinuousMap.measurable_eval (-u)).comp (measurable_yPath hξ)

/-- **Reversibility** (CD-R R2.3/R2.9 at the level of paths): under `P_*` the time-reversed `u`-time process
`(Y_{−u})_{u ∈ ℝ}` has the law of `(Y_u)_{u ∈ ℝ}` (on `ℝ → ℝ` with the product σ-algebra). By construction:
`Y_{±u}` is the same fresh-start functional of `(Y₀, B^±)` (R1's mirror identity) and `B⁺, B⁻` are i.i.d. Wiener,
independent of `Y₀`. -/
theorem map_yProc_neg_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (-u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) := by
  have := isProbabilityMeasure_qLaw hξ
  set G₀ : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) → ℝ → ℝ :=
    fun p => yMirror ξ (p.1.2.1 / ξ ^ 2) p.1.1 p.1.2.2 with hG₀_def
  have hG₀ : Measurable G₀ := (measurable_yMirror ξ).comp
    (((measurable_fst.comp (measurable_snd.comp measurable_fst)).div_const _).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hY := measurable_yPath (d := d) hξ
  have hsw : Measurable (swapIn (d := d)) :=
    (((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_fst)))).prodMk measurable_snd
  -- the forward law
  have hR : (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) = (critInput d ξ μG).map G₀ := by
    rw [← map_coe_yPath hξ, critLaw_eq_map hξ μG,
      Measure.map_map (g := fun ω : envSpace d => ((yPath ξ ω : C(ℝ, ℝ)) : ℝ → ℝ)) (measurable_coeC.comp hY)
        (measurable_critGlue ξ)]
    refine Measure.map_congr ?_
    filter_upwards [ae_critInput hξ μG] with p hp
    funext u
    simp only [Function.comp]
    rw [yPath_apply_of_mem hξ (critGlue_mem hξ hp)]
    exact yProc_critGlue hξ hp u
  -- the reversed law
  have hL : (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (-u)) = (critInput d ξ μG).map (G₀ ∘ swapIn) := by
    have e1 : (fun ω (u : ℝ) => yProc ξ 0 ω (-u)) =ᵐ[critLaw d ξ μG] fun ω : envSpace d => fun u : ℝ =>
        yPath ξ ω (-u) := by
      filter_upwards [ae_critGood hξ] with ω hω
      funext u
      exact (yPath_apply_of_mem hξ hω (-u)).symm
    rw [Measure.map_congr e1, critLaw_eq_map hξ μG, Measure.map_map (measurable_yPath_neg hξ) (measurable_critGlue ξ)]
    refine Measure.map_congr ?_
    filter_upwards [ae_critInput hξ μG] with p hp
    funext u
    simp only [Function.comp, G₀, swapIn]
    rw [yPath_apply_of_mem hξ (critGlue_mem hξ hp), yProc_critGlue hξ hp (-u),
      ← yMirror_neg ξ _ hp.2.1.zero hp.2.2.zero (-u), neg_neg]
  rw [hL, hR, ← Measure.map_map hG₀ hsw, map_swapIn_critInput hξ μG]

end Reversal

/-! ### Fresh start at `a = 0` (twins of CDL `tClock_eq_fwdTau`, `yProc_eq_fwdY`) -/

section Fresh

variable {ξ : ℝ} {ω : envSpace d}

/-- `ξ² Y₀ A_t(w⁺) ≥ e^{ξℓ} − 1 ⟺ ℓ ≤ u(t)` for `t ≥ 0` on `critGood`. -/
theorem hit_iff_le_uClock (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ t : ℝ} (ht : 0 ≤ t) :
    Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * yProc ξ 0 ω 0 * fwdA ξ (fwdPath ω.1) t ↔ ℓ ≤ uClock ξ 0 ω t := by
  have hJ0 := jInt_pos_crit hω 0
  have hJt := jInt_pos_crit hω t
  have hY0 : ξ ^ 2 * yProc ξ 0 ω 0 = (jInt ξ ω 0)⁻¹ := by
    rw [yProc_zero_crit hξ hω, qProc_zero_eq hω.1.1]; field_simp
  have hA : fwdA ξ (fwdPath ω.1) t = jInt ξ ω t - jInt ξ ω 0 := by
    rw [← aInt_eq_fwdA ξ ω ht, jInt_eq_add_crit hω 0 t, aInt]; ring
  rw [hY0, hA, uClock_of_mem hω.1.1]
  have e1 : Real.exp (ξ * ℓ) - 1 ≤ (jInt ξ ω 0)⁻¹ * (jInt ξ ω t - jInt ξ ω 0) ↔
      Real.exp (ξ * ℓ) ≤ jInt ξ ω t / jInt ξ ω 0 := by
    rw [show (jInt ξ ω 0)⁻¹ * (jInt ξ ω t - jInt ξ ω 0) = jInt ξ ω t / jInt ξ ω 0 - 1 by field_simp]
    constructor <;> intro h <;> linarith
  rw [e1, ← Real.le_log_iff_exp_le (div_pos hJt hJ0), le_inv_mul_iff₀ hξ]

/-- **Fresh start, times**: `t(ℓ) = τ_ℓ(Y₀, w⁺)` and the level `ℓ` is hit, for `ℓ ≥ 0`, on `critGood`. -/
theorem tClock_eq_fwdTau (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    HitsLevel ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ ∧
      tClock ξ 0 ω ℓ = fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := by
  have ht0 : 0 ≤ tClock ξ 0 ω ℓ :=
    (tClock_zero_crit hξ hω).symm.le.trans ((strictMono_tClock hξ hω).monotone hℓ)
  have hhit : HitsLevel ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ :=
    ⟨tClock ξ 0 ω ℓ, ht0, (hit_iff_le_uClock hξ hω ht0).2 (uClock_tClock hξ hω ℓ).ge⟩
  refine ⟨hhit, le_antisymm ?_ (fwdTau_le_of_hit ht0 ((hit_iff_le_uClock hξ hω ht0).2 (uClock_tClock hξ hω ℓ).ge))⟩
  rw [tClock_le_iff hξ hω]
  exact (hit_iff_le_uClock hξ hω fwdTau_nonneg).1 (fwdTau_mem hhit)

/-- **Fresh start, the process**: `Y_ℓ = Y_ℓ(Y₀, w⁺)` for `ℓ ≥ 0`, on `critGood`. -/
theorem yProc_eq_fwdY (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    yProc ξ 0 ω ℓ = fwdY ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := by
  have ht0 : 0 ≤ tClock ξ 0 ω ℓ :=
    (tClock_zero_crit hξ hω).symm.le.trans ((strictMono_tClock hξ hω).monotone hℓ)
  rw [fwdY, ← (tClock_eq_fwdTau hξ hω hℓ).2, fwdPath_apply, Real.coe_toNNReal _ ht0]
  have hJ0 := jInt_pos_crit hω 0
  rw [yProc, yProc, tClock_zero_crit hξ hω, qProc, qProc, jInt_tClock hξ hω ℓ, hω.1.1.1, mul_zero, Real.exp_zero,
    mul_sub, Real.exp_sub]
  field_simp

/-- `Y₀` is a function of the past data on `critGood` (twin of CDL `yProc_zero_eq_pastMap`). -/
theorem yProc_zero_eq_pastMap (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    yProc ξ 0 ω 0 = qProc ξ (pastMap ω) 0 / ξ ^ 2 := by
  rw [yProc_zero_crit hξ hω, qProc_pastMap]

end Fresh

/-! ### The forward path is a Brownian motion independent of the past (Lemma B1.2 (c) twin under `P_*`) -/

section FwdPast

variable {ξ : ℝ} {μG : Measure (DistRd d)}

theorem fwdPath_critGlue {p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)} (h0 : p.1.1 0 = 0) :
    fwdPath (critGlue d ξ p).1 = p.1.1 := by
  ext t
  show LBMHigherDim.Copy.twoSidedPath (p.1.1, critPast ξ p.1.2.1 p.1.2.2) (t : ℝ) = _
  rw [twoSidedPath_of_nonneg _ t.coe_nonneg, Real.toNNReal_coe, h0, sub_zero]

theorem pastMap_critGlue (p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) :
    pastMap (critGlue d ξ p) = pastMap (critGlue d ξ ((0, p.1.2), p.2)) := by
  refine Prod.ext ?_ rfl
  ext t
  show LBMHigherDim.Copy.twoSidedPath (p.1.1, critPast ξ p.1.2.1 p.1.2.2) (min t 0) =
    LBMHigherDim.Copy.twoSidedPath (0, critPast ξ p.1.2.1 p.1.2.2) (min t 0)
  rw [twoSidedPath_of_nonpos _ (min_le_right _ _), twoSidedPath_of_nonpos _ (min_le_right _ _)]

/-- **The forward path is a standard Brownian motion independent of the past** `𝔉₀ = σ(pastMap)` under `P_*`
(the past contains `Y₀`, `J₀`, `G` and the phase). -/
theorem map_fwd_past_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, pastMap ω)) =
      BouRabeeGwynne.realWienerLaw.prod ((critLaw d ξ μG).map pastMap) := by
  have := isProbabilityMeasure_qLaw hξ
  set Pst : (ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) → envSpace d :=
    fun z => pastMap (critGlue d ξ ((0, z.1), z.2)) with hPst_def
  have hPst : Measurable Pst := measurable_pastMap.comp ((measurable_critGlue ξ).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hA := MeasurableEquiv.prodAssoc (α := C(ℝ≥0, ℝ)) (β := ℝ × C(ℝ≥0, ℝ))
    (γ := DistRd d × UnitAddCircle) |>.measurable
  have hassoc : (critInput d ξ μG).map MeasurableEquiv.prodAssoc =
      BouRabeeGwynne.realWienerLaw.prod (((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).prod (μG.prod circleLaw)) :=
    Measure.prodAssoc_prod
  have h1 : (critLaw d ξ μG).map pastMap =
      (((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).prod (μG.prod circleLaw)).map Pst := by
    rw [critLaw_eq_map hξ μG, Measure.map_map measurable_pastMap (measurable_critGlue ξ)]
    have e : pastMap ∘ critGlue d ξ = Pst ∘ Prod.snd ∘ MeasurableEquiv.prodAssoc := by
      funext p; exact pastMap_critGlue p
    rw [e, ← Measure.map_map hPst (measurable_snd.comp hA), ← Measure.map_map measurable_snd hA, hassoc,
      Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1, critLaw_eq_map hξ μG, Measure.map_map hΞ (measurable_critGlue ξ)]
  have e2 : (fun ω : envSpace d => (fwdPath ω.1, pastMap ω)) ∘ critGlue d ξ =ᵐ[critInput d ξ μG]
      Prod.map id Pst ∘ MeasurableEquiv.prodAssoc := by
    filter_upwards [ae_critInput hξ μG] with p hp
    simp only [Function.comp, Prod.map]
    rw [fwdPath_critGlue hp.2.1.zero, pastMap_critGlue p]
    rfl
  rw [Measure.map_congr e2, ← Measure.map_map (measurable_id.prodMap hPst) hA, hassoc,
    ← Measure.map_prod_map _ _ measurable_id hPst, Measure.map_id]

end FwdPast

/-! ### Consequences of the invariance (CD-R R2.12), conditional on R2c's headline -/

section Consequences

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- Two-sided stationarity of `Y` for every `c ∈ ℝ` (R2c gives `c ≥ 0`). -/
theorem map_yProc_shift_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (c : ℝ) :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) := by
  have hY := measurable_yPath (d := d) hξ
  rw [← map_coe_shiftC_yPath hξ c, ← map_coe_yPath hξ]
  have e1 : (fun ω : envSpace d => ((shiftC c (yPath ξ ω) : C(ℝ, ℝ)) : ℝ → ℝ)) =
      (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) ∘ shiftC c ∘ yPath ξ := rfl
  have e0 : (fun ω : envSpace d => ((yPath ξ ω : C(ℝ, ℝ)) : ℝ → ℝ)) =
      (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) ∘ yPath ξ := rfl
  rw [e1, e0, ← Measure.map_map measurable_coeC ((measurable_shiftC c).comp hY),
    ← Measure.map_map (measurable_shiftC c) hY, map_shiftC_yPath_of H2c hξ hG c,
    Measure.map_map measurable_coeC hY]

/-- The invariant law `π₀ = Exp(2)`: `Y_u ∼ π₀` under `P_*` for every `u ∈ ℝ`. -/
theorem map_yProc_critLaw_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    (critLaw d ξ μG).map (fun ω => yProc ξ 0 ω u) = expMeasure 2 := by
  have hY := measurable_yPath (d := d) hξ
  have e : ∀ v : ℝ, (fun ω => yProc ξ 0 ω v) =ᵐ[critLaw d ξ μG] (fun f : C(ℝ, ℝ) => f v) ∘ yPath ξ := by
    intro v
    filter_upwards [ae_critGood hξ] with ω hω
    exact (yPath_apply_of_mem hξ hω v).symm
  rw [Measure.map_congr (e u), ← map_yProc_zero_critLaw (d := d) (μG := μG) hξ, Measure.map_congr (e 0),
    ← Measure.map_map (ContinuousMap.measurable_eval u) hY, ← Measure.map_map (ContinuousMap.measurable_eval 0) hY]
  conv_rhs => rw [← map_shiftC_yPath_of H2c hξ hG u]
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) (measurable_shiftC u)]
  congr 1
  funext f
  simp

/-- `Ψ_u` preserves `P_*` (measurable version `uShiftC`; R2.12 (a), twin of CDL `measurePreserving_uShift`). -/
theorem measurePreserving_uShiftC_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    MeasurePreserving (uShiftC ξ u) (critLaw d ξ μG) (critLaw d ξ μG) :=
  ⟨measurable_uShiftC hξ u, map_uShiftC_critLaw_of H2c hξ hG u⟩

/-- Every measurable functional of the environment is stationary under the deterministic `u`-shifts. -/
theorem map_comp_uShift_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) {β : Type*}
    [MeasurableSpace β] {Φ : envSpace d → β} (hΦ : Measurable Φ) :
    (critLaw d ξ μG).map (fun ω => Φ (uShift ξ 0 u ω)) = (critLaw d ξ μG).map Φ := by
  have e : (fun ω => Φ (uShift ξ 0 u ω)) =ᵐ[critLaw d ξ μG] Φ ∘ uShiftC ξ u := by
    filter_upwards [ae_critGood hξ] with ω hω
    simp only [Function.comp, uShiftC_of_mem hω]
  rw [Measure.map_congr e, ← Measure.map_map hΦ (measurable_uShiftC hξ u), map_uShiftC_critLaw_of H2c hξ hG u]

/-- **Fresh start at deterministic `u`-times** (R2.12 (b), twin of CDL `lintegral_uShift_fwd`): after the shift
`Ψ_{u₀}`, the forward path is a standard Brownian motion independent of the past, which carries `Y₀(Ψ_{u₀}ω) = Y_{u₀}`. -/
theorem lintegral_uShift_fwd_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u₀ : ℝ)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) {F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) *
        F (yProc ξ 0 (uShift ξ 0 u₀ ω) 0, fwdPath (uShift ξ 0 u₀ ω).1) ∂(critLaw d ξ μG) =
      ∫⁻ ω, X (pastMap ω) * ∫⁻ V, F (yProc ξ 0 ω 0, V) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) := by
  have := isProbabilityMeasure_critLaw hξ μG
  set Ŷ : envSpace d → ℝ := fun η => qProc ξ η 0 / ξ ^ 2 with hŶ_def
  have hŶ : Measurable Ŷ := (measurable_qProc ξ 0).div_const _
  set H : C(ℝ≥0, ℝ) × envSpace d → ℝ≥0∞ := fun p => X p.2 * F (Ŷ p.2, p.1) with hH_def
  have hH : Measurable H := (hX.comp measurable_snd).mul (hF.comp ((hŶ.comp measurable_snd).prodMk measurable_fst))
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hint : ∀ ω ∈ critGood d ξ, X (pastMap ω) * F (yProc ξ 0 ω 0, fwdPath ω.1) =
      H (fwdPath ω.1, pastMap ω) := fun ω hω => by
    simp only [H, Ŷ, yProc_zero_eq_pastMap hξ hω]
  have hm : Measurable fun ω : envSpace d => H (fwdPath ω.1, pastMap ω) := hH.comp hΞ
  have h1 : ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) *
        F (yProc ξ 0 (uShift ξ 0 u₀ ω) 0, fwdPath (uShift ξ 0 u₀ ω).1) ∂(critLaw d ξ μG) =
      ∫⁻ ω, H (fwdPath ω.1, pastMap ω) ∂(critLaw d ξ μG) := by
    have e : (fun ω => X (pastMap (uShift ξ 0 u₀ ω)) *
        F (yProc ξ 0 (uShift ξ 0 u₀ ω) 0, fwdPath (uShift ξ 0 u₀ ω).1)) =ᵐ[critLaw d ξ μG]
        (fun ω => H (fwdPath ω.1, pastMap ω)) ∘ uShiftC ξ u₀ := by
      filter_upwards [ae_critGood hξ] with ω hω
      simp only [Function.comp, uShiftC_of_mem hω]
      exact hint _ (uShift_mem_critGood hω u₀)
    rw [lintegral_congr_ae e]
    conv_rhs => rw [← map_uShiftC_critLaw_of H2c hξ hG u₀]
    rw [lintegral_map hm (measurable_uShiftC hξ u₀)]
    rfl
  rw [h1, ← lintegral_map hH hΞ, map_fwd_past_critLaw hξ, lintegral_prod_symm _ hH.aemeasurable,
    lintegral_map (hH.lintegral_prod_left') measurable_pastMap]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_critGood hξ] with ω hω
  simp only [H, Ŷ]
  rw [yProc_zero_eq_pastMap hξ hω]
  rw [qProc_pastMap]
  exact lintegral_const_mul (f := fun x => F (qProc ξ ω 0 / ξ ^ 2, x)) _
    (hF.comp (measurable_const.prodMk measurable_id))

end Consequences

/-! ### The field identity (3.8) at `a = 0` (twin of CDL `Field.envF_envFlow`, which assumes `a > 0`) -/

section FieldShift

variable {ξ : ℝ} {ω : envSpace d}

/-- (3.8) for the physical-time flow: `F(θ_s ω) = F(ω)(e^s ·) + Qs − u(s)` on `critGood` (CDL Corollary B4.5 twin at
`a = 0`; the only change is `jInt_pos_crit` for `jInt_pos`). -/
theorem envF_envFlow_crit [NeZero d] (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (Q s : ℝ) :
    Field.envF 0 Q ξ (envFlow s ω) =
      addConst (distDilate s (Field.envF 0 Q ξ ω)) (Q * s - uClock ξ 0 ω s) := by
  have hJs := jInt_pos_crit hω s
  have hJ0 := jInt_pos_crit hω 0
  rw [Field.envF, Field.envF, Field.envH_envFlow Q s hω.1.1, Field.distDilate_addConst,
    HigherDimLQGMetric.addConst_addConst, HigherDimLQGMetric.addConst_addConst, jInt_envFlow, add_zero,
    uClock_of_mem hω.1.1]
  congr 1
  rw [Real.log_mul (Real.exp_pos _).ne' hJs.ne', Real.log_exp, Real.log_div hJs.ne' hJ0.ne']
  field_simp
  ring

/-- **(3.8)** `F(Ψ_{u₀}ω) = F(ω)(e^{t(u₀)} ·) + Q t(u₀) − u₀` on `critGood` (CD l. 411–413, by (3.3)). -/
theorem envF_uShift [NeZero d] (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (Q u₀ : ℝ) :
    Field.envF 0 Q ξ (uShift ξ 0 u₀ ω) =
      addConst (distDilate (tClock ξ 0 ω u₀) (Field.envF 0 Q ξ ω)) (Q * tClock ξ 0 ω u₀ - u₀) := by
  rw [uShift, envF_envFlow_crit hξ hω, uClock_tClock hξ hω]

/-- The radial path of `Ψ_{u₀}ω` is the reconstruction (3.6) from the shifted diffusion `Y_{u₀ + ·}`. -/
theorem uShift_fst_eq_recon (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u₀ t : ℝ) :
    (uShift ξ 0 u₀ ω).1 t = recon ξ (shiftC u₀ (yPath ξ ω)) t := by
  rw [← yPath_uShift hξ hω, recon_yPath hξ (uShift_mem_critGood hω u₀)]

end FieldShift

/-! ### `q = ξ² Y₀` and the joint law of `(B⁺, q, X)` (Lemma 7.1, l. 1136–1139) -/

section Joint

variable {ξ : ℝ} {ω : envSpace d} {μG : Measure (DistRd d)}

theorem inv_jInt_zero_eq (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    (jInt ξ ω 0)⁻¹ = ξ ^ 2 * yProc ξ 0 ω 0 := by
  have hJ0 := jInt_pos_crit hω 0
  rw [yProc_zero_crit hξ hω, qProc_zero_eq hω.1.1]
  field_simp

theorem pastHalf_pastStop (w : C(ℝ, ℝ)) : pastHalf (pastStop w) = pastHalf w := by
  ext s
  show pastStop w (-(s : ℝ)) = w (-(s : ℝ))
  exact pastStop_apply_of_nonpos w (neg_nonpos.2 s.coe_nonneg)

/-- Under `P_*` the forward path `B⁺ = (w(t))_{t ≥ 0}` is a standard Brownian motion independent of
`(q, X) = (1/J₀, (w(−s))_{s ≥ 0})`, and `(q, X)` has the law (7.4). -/
theorem map_fwd_q_past_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, ((jInt ξ ω 0)⁻¹, pastHalf ω.1))) =
      BouRabeeGwynne.realWienerLaw.prod
        (((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).map (fun p => (p.1, critPast ξ p.1 p.2))) := by
  have := isProbabilityMeasure_critLaw hξ μG
  set Φ : envSpace d → ℝ × C(ℝ≥0, ℝ) := fun ω => ((jInt ξ ω 0)⁻¹, pastHalf ω.1) with hΦ_def
  have hΦ : Measurable Φ := (measurable_jInt ξ 0).inv.prodMk (measurable_pastHalf.comp measurable_fst)
  have hΦp : ∀ ω, Φ (pastMap ω) = Φ ω := by
    intro ω
    simp only [hΦ_def, jInt_pastMap]
    rw [show (pastMap ω).1 = pastStop ω.1 from rfl, pastHalf_pastStop]
  have hfp : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have e : (fun ω : envSpace d => (fwdPath ω.1, Φ ω)) = Prod.map id Φ ∘ fun ω => (fwdPath ω.1, pastMap ω) := by
    funext ω
    simp only [Function.comp, Prod.map, id, hΦp]
  rw [e, ← Measure.map_map (measurable_id.prodMap hΦ) hfp, map_fwd_past_critLaw hξ,
    ← Measure.map_prod_map _ _ measurable_id hΦ, Measure.map_id, Measure.map_map hΦ measurable_pastMap]
  have e2 : Φ ∘ pastMap = Φ := funext hΦp
  rw [e2, map_q_past_critLaw hξ]

/-- The same with `q = ξ² Y₀` (a.s. equal to `1/J₀`). -/
theorem map_fwd_yq_past_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, (ξ ^ 2 * yProc ξ 0 ω 0, pastHalf ω.1))) =
      BouRabeeGwynne.realWienerLaw.prod
        (((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).map (fun p => (p.1, critPast ξ p.1 p.2))) := by
  rw [← map_fwd_q_past_critLaw (d := d) (μG := μG) hξ]
  refine Measure.map_congr ?_
  filter_upwards [ae_critGood hξ] with ω hω
  rw [inv_jInt_zero_eq hξ hω]

end Joint

/-! ### The path is reconstructed from `Y` (definition of `P_*` by (3.5)–(3.7)) -/

section Recon2

variable {ξ : ℝ} {μG : Measure (DistRd d)}

theorem map_fst_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map Prod.fst = pathLaw ξ := by
  have := isProbabilityMeasure_pathLaw hξ
  rw [critLaw_eq_prod hξ μG, Measure.map_fst_prod, measure_univ, one_smul]

/-- `P_*` is the law of `(recon(Y), G, ϑ)` with `Y`, `(G, ϑ)` independent: the radial path is built from the
stationary diffusion by (3.6), and `G`, the phase are independent of it (on `(ℝ → ℝ) × DistRd d × 𝕋`). -/
theorem map_coe_critLaw_eq_recon (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => ((ω.1 : ℝ → ℝ), ω.2)) =
      (((critLaw d ξ μG).map (yPath ξ)).map (recon ξ)).prod (μG.prod circleLaw) := by
  have := isProbabilityMeasure_pathLaw hξ
  have hrec : (pathLaw ξ).map (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) =
      ((critLaw d ξ μG).map (yPath ξ)).map (recon ξ) := by
    rw [← map_fst_critLaw (μG := μG) hξ, Measure.map_map measurable_coeC measurable_fst,
      Measure.map_map (measurable_recon hξ) (measurable_yPath hξ)]
    refine Measure.map_congr ?_
    filter_upwards [ae_critGood hξ] with ω hω
    funext t
    exact (recon_yPath hξ hω t).symm
  have e : (fun ω : envSpace d => ((ω.1 : ℝ → ℝ), ω.2)) = Prod.map (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) id := rfl
  conv_lhs => rw [critLaw_eq_prod hξ μG, e, ← Measure.map_prod_map _ _ measurable_coeC measurable_id,
    Measure.map_id]
  rw [hrec]

end Recon2

end Stationary

/-! ### R2d headline, conditional on R2c (plan rule D-6) -/

section Headline

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **R2d headline, conditional on R2c** (CD-R Theorem R2.11; replaces CD l. 1136–1138): `P_*` is invariant
under every deterministic `u`-shift `Ψ_u = θ_{t(u)}`. The only extra hypothesis `H2c` is R2c's headline
`map_yProc_shift_critLaw` (two-sided stationarity of the `u`-time process, `planning/PACKETS-CD.md` card R2c),
copied verbatim as a `Prop`-valued binder; R1's headline is used unconditionally.

Route (no strong Markov property needed): on `critGood` the whole two-sided path is a measurable function of the
`u`-time process, `w = recon ξ (Y)` (CD (3.6) read backwards: `t(u) = ∫_0^u (ξY)⁻¹`, `w(t(u)) = u + ξ⁻¹ log(Y_u/Y_0)`),
and `Y(Ψ_c ω) = Y(ω)(c + ·)`. So R2c gives that the path of `Ψ_c ω` has the law of the path of `ω`; the residual field
and the phase move by `g ↦ g(e^{t(c)} ·)`, `ϑ ↦ ϑ − t(c)`, fibrewise measure-preserving given the path
(`IsDilationInvariant μG`, Haar), and are independent of the path under `P_*` (`critLaw_eq_prod`).
Closes no graph node. -/
theorem map_uShift_critLaw_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG := by
  have e1 : uShift ξ 0 u =ᵐ[critLaw d ξ μG] Stationary.uShiftC ξ u := by
    filter_upwards [Stationary.ae_critGood hξ] with ω hω using (Stationary.uShiftC_of_mem hω).symm
  rw [Measure.map_congr e1]
  exact Stationary.map_uShiftC_critLaw_of H2c hξ hG u

end Headline

/-! ## Node theorems (packet R2d; contract GCR-C1: law statements in place of the SDE clauses)

Early start (rule D-6): the theorems that use the stationarity of `Y` take R2c's headline `map_yProc_shift_critLaw`
verbatim as the hypothesis `H2c`; `cd.def.Pstar` and `cd.lem.7.1#reversal-identification` need no hypothesis. -/

section Nodes

universe uβ

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

open Stationary

/-- **Node `cd.prop.3.2#stationary-diffusion`** (contract `cd.prop.3.2#stationary-diffusion@crit-1`, read through
GCR-C1; CD Prop 3.2, l. 390–406, proof l. 418–422). Under `P_*` the two-sided `u`-time process `Y` of (3.5) at
`a = 0`:
* is stationary: `(Y_{c+u})_u` has the law of `(Y_u)_u` for every `c ∈ ℝ`;
* has the invariant law `π₀ = 2e^{−2y} dy` at every time;
* is reversible: `(Y_{−u})_u` has the law of `(Y_u)_u` (law form of the symmetry of `L₀` in `L²(π₀)`);
* almost surely is continuous and never hits zero, and the clock `t(u) = ξ⁻¹ ∫_0^u dv/Y_v` is a strictly increasing
  bijection of `ℝ` with `t(0) = 0` and `t'(u) = (ξY_u)⁻¹`.
The SDE `dY = (ξ/2 − ξY) du + √(ξY) dβ` itself is not stated (GCR-C1). -/
theorem stationaryDiffusion_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    (∀ c : ℝ, (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u)) ∧
    (∀ u : ℝ, (critLaw d ξ μG).map (fun ω => yProc ξ 0 ω u) = expMeasure 2) ∧
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (-u)) =
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), Continuous (yProc ξ 0 ω) ∧ (∀ u, 0 < yProc ξ 0 ω u) ∧
        StrictMono (tClock ξ 0 ω) ∧ Function.Bijective (tClock ξ 0 ω) ∧ tClock ξ 0 ω 0 = 0 ∧
        (∀ u, HasDerivAt (tClock ξ 0 ω) (ξ * yProc ξ 0 ω u)⁻¹ u) ∧
        ∀ u, ∫ v in (0 : ℝ)..u, (ξ * yProc ξ 0 ω v)⁻¹ = tClock ξ 0 ω u) := by
  refine ⟨map_yProc_shift_of H2c hξ hG, map_yProc_critLaw_of H2c hξ hG, map_yProc_neg_critLaw hξ, ?_⟩
  filter_upwards [ae_critGood hξ] with ω hω
  have e : tClock ξ 0 ω = (uIso hξ hω).symm := funext (tClock_eq_symm hξ hω)
  refine ⟨continuous_yProc hξ hω, yProc_pos hξ hω, strictMono_tClock hξ hω, ?_, tClock_zero_crit hξ hω,
    hasDerivAt_tClock hξ hω, integral_inv_yProc hξ hω⟩
  rw [e]
  exact (uIso hξ hω).symm.bijective

/-- **Node `cd.prop.3.2#physical-time-change`** (contract `cd.prop.3.2#physical-time-change@crit-1`, read through
GCR-C1; CD Prop 3.2, l. 400–417, proof l. 423–429). Under `P_*`, almost surely for all `u`:
`ξ² Y_u = e^{ξ W_{t(u)}}/J(t(u))` and `J(t(u)) = e^{ξu}/(ξ² Y₀)` (3.7), `W_{t(u)} = u + ξ⁻¹ log(Y_u/Y₀)` (3.6);
`dJ/dt = e^{ξ W_t}`, `J` is strictly increasing with `J → 0` at `−∞`. The physical arrival times `t(ℓ)`, `ℓ ≥ 0`,
are the fresh-start hitting times `τ_ℓ(Y₀, W|_{[0,∞)})`, which are stopping times of the forward path filtration
for each fixed starting value, with `Y_ℓ` the fresh-start functional; `Y₀` is a function of the past data, and the
forward path `W|_{[0,∞)}` is a standard Brownian motion independent of the past (so `dW = dB`, drift `a = 0`).
From each deterministic `u`-origin `u₀` the same holds after the shift `Ψ_{u₀}` (conditional on R2c).
The SDE of `q` in physical time is not stated (GCR-C1). -/
theorem physicalTimeChange_of
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ u : ℝ,
        ξ ^ 2 * yProc ξ 0 ω u = Real.exp (ξ * ω.1 (tClock ξ 0 ω u)) / jInt ξ ω (tClock ξ 0 ω u) ∧
        jInt ξ ω (tClock ξ 0 ω u) = Real.exp (ξ * u) / (ξ ^ 2 * yProc ξ 0 ω 0) ∧
        ω.1 (tClock ξ 0 ω u) = u + ξ⁻¹ * Real.log (yProc ξ 0 ω u / yProc ξ 0 ω 0)) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), (∀ t, HasDerivAt (jInt ξ ω) (Real.exp (ξ * ω.1 t)) t) ∧
        StrictMono (jInt ξ ω) ∧ Tendsto (jInt ξ ω) atBot (𝓝 0)) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), yProc ξ 0 ω 0 = qProc ξ (pastMap ω) 0 / ξ ^ 2 ∧ ∀ ℓ : ℝ, 0 ≤ ℓ →
        HitsLevel ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ ∧
        tClock ξ 0 ω ℓ = fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ ∧
        yProc ξ 0 ω ℓ = fwdY ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ) ∧
    (∀ y : ℝ, 0 < y → ∀ ℓ : ℝ, IsStoppingTime LBMHigherDim.DMS.realFilt (fwdTauE ξ y ℓ)) ∧
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, pastMap ω)) =
        BouRabeeGwynne.realWienerLaw.prod ((critLaw d ξ μG).map pastMap) ∧
    (∀ (u₀ : ℝ) {X : envSpace d → ℝ≥0∞}, Measurable X → ∀ {F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞}, Measurable F →
        ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) *
            F (yProc ξ 0 (uShift ξ 0 u₀ ω) 0, fwdPath (uShift ξ 0 u₀ ω).1) ∂(critLaw d ξ μG) =
          ∫⁻ ω, X (pastMap ω) * ∫⁻ V, F (yProc ξ 0 ω 0, V) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG)) := by
  refine ⟨?_, ?_, ?_, fun y hy ℓ => isStoppingTime_fwdTauE hξ hy ℓ, map_fwd_past_critLaw hξ,
    fun u₀ _ hX _ hF => lintegral_uShift_fwd_of H2c hξ hG u₀ hX hF⟩
  · filter_upwards [ae_critGood hξ] with ω hω u
    refine ⟨?_, ?_, path_tClock hξ hω u⟩
    · rw [yProc, qProc]
      field_simp
    · rw [jInt_tClock hξ hω, ← inv_jInt_zero_eq hξ hω, div_inv_eq_mul]
  · filter_upwards [ae_critGood hξ] with ω hω
    exact ⟨hasDerivAt_jInt hω, strictMono_jInt_crit hω, tendsto_jInt_atBot ξ ω⟩
  · filter_upwards [ae_critGood hξ] with ω hω
    exact ⟨yProc_zero_eq_pastMap hξ hω, fun ℓ hℓ => ⟨(tClock_eq_fwdTau hξ hω hℓ).1,
      (tClock_eq_fwdTau hξ hω hℓ).2, yProc_eq_fwdY hξ hω hℓ⟩⟩

/-- **Node `cd.prop.3.2#shift-stationarity`** (contract `cd.prop.3.2#shift-stationarity@crit-1`; CD Prop 3.2,
l. 411–413, proof l. 430–436). For each deterministic `u₀`, with `Ψ_{u₀} ω = θ_{t(u₀)} ω`
(`(Y, G, Θ) ↦ (Y_{u₀+·}, G(e^{t(u₀)} ·), Θ − t(u₀))`):
(a) almost surely: `Ψ_{u₀}ω` is good; physical time shifts by `t(u₀)`; `t(u₀+·) − t(u₀)` and
`W_{t(u₀)+·} − W_{t(u₀)}` are the `t` and `W` of the shifted environment, and the latter is the reconstruction
(3.6) from `Y_{u₀+·}`; `Y` shifts to `Y_{u₀+·}`; `W_{t(u₀)} − u₀ = ξ⁻¹ log(Y_{u₀}/Y₀)`; `G` and the phase shift as
stated; the field identity (3.8) `F(Ψ_{u₀}ω) = F(ω)(e^{t(u₀)} ·) + Q t(u₀) − u₀` (as distributions on `DistRd d`);
and the cocycle `Ψ_{u + u₀} = Ψ_u ∘ Ψ_{u₀}`;
(b) `P_*` is `Ψ_{u₀}`-invariant, hence `Φ ∘ Ψ_{u₀}` has the law of `Φ` for every measurable functional `Φ`.
(b) and the stationarity of `Y` are conditional on R2c's headline (`H2c`). -/
theorem shiftStationarity_of [NeZero d]
    (H2c : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {c : ℝ}, 0 ≤ c →
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
          (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u₀ : ℝ) :
    (∀ᵐ ω ∂(critLaw d ξ μG),
        uShift ξ 0 u₀ ω ∈ critGood d ξ ∧
        uShift ξ 0 u₀ ω = envFlow (tClock ξ 0 ω u₀) ω ∧
        (∀ v, tClock ξ 0 (uShift ξ 0 u₀ ω) v = tClock ξ 0 ω (u₀ + v) - tClock ξ 0 ω u₀) ∧
        (∀ t, (uShift ξ 0 u₀ ω).1 t = ω.1 (tClock ξ 0 ω u₀ + t) - ω.1 (tClock ξ 0 ω u₀)) ∧
        (∀ t, (uShift ξ 0 u₀ ω).1 t = recon ξ (shiftC u₀ (yPath ξ ω)) t) ∧
        (∀ v, yProc ξ 0 (uShift ξ 0 u₀ ω) v = yProc ξ 0 ω (u₀ + v)) ∧
        ω.1 (tClock ξ 0 ω u₀) - u₀ = ξ⁻¹ * Real.log (yProc ξ 0 ω u₀ / yProc ξ 0 ω 0) ∧
        (uShift ξ 0 u₀ ω).2 =
          (distDilate (tClock ξ 0 ω u₀) ω.2.1, ω.2.2 - ((tClock ξ 0 ω u₀ : ℝ) : UnitAddCircle)) ∧
        (∀ Q : ℝ, Field.envF 0 Q ξ (uShift ξ 0 u₀ ω) =
          addConst (distDilate (tClock ξ 0 ω u₀) (Field.envF 0 Q ξ ω)) (Q * tClock ξ 0 ω u₀ - u₀)) ∧
        (∀ u : ℝ, uShift ξ 0 (u + u₀) ω = uShift ξ 0 u (uShift ξ 0 u₀ ω))) ∧
    (critLaw d ξ μG).map (uShift ξ 0 u₀) = critLaw d ξ μG ∧
    (∀ {β : Type uβ} [MeasurableSpace β] {Φ : envSpace d → β}, Measurable Φ →
        (critLaw d ξ μG).map (fun ω => Φ (uShift ξ 0 u₀ ω)) = (critLaw d ξ μG).map Φ) := by
  refine ⟨?_, map_uShift_critLaw_of H2c hξ hG u₀, fun hΦ => map_comp_uShift_of H2c hξ hG u₀ hΦ⟩
  filter_upwards [ae_critGood hξ] with ω hω
  refine ⟨uShift_mem_critGood hω u₀, rfl, tClock_uShift hξ hω u₀, fun t => uShift_fst_apply u₀ t ω,
    uShift_fst_eq_recon hξ hω u₀, yProc_uShift hξ hω u₀, ?_, rfl, fun Q => envF_uShift hξ hω Q u₀,
    fun u => uShift_add hξ hω u u₀⟩
  rw [path_tClock hξ hω]
  ring

/-- **Node `cd.def.Pstar`** (contract `cd.def.Pstar@crit-1`; CD l. 441–443, the `a = 0` sentence). `P_* = critLaw`
is a probability law defined directly from (3.5) (no divergent Brownian integral): it is the product of the law of
the radial path with `μG ⊗ Haar` (the residual `G` of (3.2) and the uniform shell phase are independent of the path);
it charges only good environments; `Y₀ ∼ π₀ = 2e^{−2y} dy`; and the radial path `W` is built from the diffusion `Y`
by (3.6) (`W = recon(Y)` a.s.), so `P_*` is the law of `(recon(Y), G, Θ)` with independent `Y` and `(G, Θ)`.
`J` and `F = H − ξ⁻¹ log J(0)` are the functionals `jInt`, `Field.envF 0 Q ξ` of the environment. -/
theorem pstar_package (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    IsProbabilityMeasure (critLaw d ξ μG) ∧
    critLaw d ξ μG = (pathLaw ξ).prod (μG.prod circleLaw) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), ω ∈ critGood d ξ) ∧
    (critLaw d ξ μG).map (fun ω => yProc ξ 0 ω 0) = expMeasure 2 ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ t : ℝ, ω.1 t = recon ξ (yPath ξ ω) t) ∧
    (critLaw d ξ μG).map (fun ω => ((ω.1 : ℝ → ℝ), ω.2)) =
      (((critLaw d ξ μG).map (yPath ξ)).map (recon ξ)).prod (μG.prod circleLaw) := by
  refine ⟨isProbabilityMeasure_critLaw hξ μG, critLaw_eq_prod hξ μG, ae_critGood hξ, map_yProc_zero_critLaw hξ,
    ?_, map_coe_critLaw_eq_recon hξ⟩
  filter_upwards [ae_critGood hξ] with ω hω t
  exact (recon_yPath hξ hω t).symm

/-- **Node `cd.lem.7.1#reversal-identification`** (contract `cd.lem.7.1#reversal-identification@crit-1`; CD
Lemma 7.1, l. 1077, proof l. 1136–1139). Under `P_*`: the stationary diffusion is reversible, `(Y_{−u})_u ∼ (Y_u)_u`;
the radial path at negative physical times, read inward (`X_s = W_{−s}`), together with `q = ξ² Y₀ = 1/J₀`, has
exactly the law (7.4) (`q ∼ (2/ξ²)e^{−2q/ξ²} dq`, `X = critPast ξ q B⁻`); and its positive physical times
`W|_{[0,∞)}` are a standard Brownian motion independent of `(q, X)`. Since `N₀ = (ξ/2) J₀ · P_*` by construction
(CD-R R3), `P_*^- = (2/ξ) J₀⁻¹ N₀ = P_*`, so `P_*^-` is the inward radial law of Prop 3.2 at `a = 0`.
The source gap (BP-R F1: the source does not show that the reversed path is (7.4)) is bypassed: `P_*` is defined
by (7.4) (R1) and the reversibility is proved from the i.i.d. inputs `B⁺, B⁻`. -/
theorem reversalIdentification (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (-u)) =
        (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), (jInt ξ ω 0)⁻¹ = ξ ^ 2 * yProc ξ 0 ω 0) ∧
    (critLaw d ξ μG).map (fun ω => (ξ ^ 2 * yProc ξ 0 ω 0, pastHalf ω.1)) =
        ((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).map (fun p => (p.1, critPast ξ p.1 p.2)) ∧
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, (ξ ^ 2 * yProc ξ 0 ω 0, pastHalf ω.1))) =
        BouRabeeGwynne.realWienerLaw.prod
          (((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).map (fun p => (p.1, critPast ξ p.1 p.2))) := by
  have hq : (fun ω : envSpace d => (ξ ^ 2 * yProc ξ 0 ω 0, pastHalf ω.1)) =ᵐ[critLaw d ξ μG]
      fun ω => ((jInt ξ ω 0)⁻¹, pastHalf ω.1) := by
    filter_upwards [ae_critGood hξ] with ω hω
    rw [inv_jInt_zero_eq hξ hω]
  refine ⟨map_yProc_neg_critLaw hξ, ?_, ?_, map_fwd_yq_past_critLaw hξ⟩
  · filter_upwards [ae_critGood hξ] with ω hω
    exact inv_jInt_zero_eq hξ hω
  · rw [Measure.map_congr hq, map_q_past_critLaw hξ]

end Nodes

end CriticalCase.CD.Radial
