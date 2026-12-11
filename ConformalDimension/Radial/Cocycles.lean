import ConformalDimension.Radial.Functionals

/-!
# Cocycles, the identities (3.7) and the forward formula (blueprint B, Lemma B1.4 (c)–(e)); measurability

* (c) `jInt_tClock` (`J_{t(u)} = e^{ξu} J_0`), `sq_mul_yProc_zero` (`ξ² Y₀ = q(0)`), `qProc_zero_eq` (`q(0) = 1/J_0`,
  in `Functionals`), `sq_mul_yProc` (`ξ² Y_u = e^{ξ w(t(u))}/J_{t(u)}`), `path_tClock` (`w(t(u)) = u + ξ⁻¹ log(Y_u/Y₀)`);
* (d) `jInt_envFlow`, `qProc_envFlow` (everywhere), `uClock_envFlow`, `tClock_envFlow`, `yProc_envFlow`,
  `yProc_envFlow_tClock` (on `Ω_good`);
* (e) `jInt_eq_forward`, `uClock_eq_forward`, `tClock_eq_forward`, `yProc_eq_forward`;
* measurability: `measurable_jInt_uncurry`, `measurable_qProc_uncurry`, `measurable_uClock_uncurry`,
  `measurable_tClock_uncurry`, `measurable_yProc_uncurry`, `measurable_uShift_uncurry` (`(u, ω) ↦ θ_{t(u)} ω`);
* the past: `jInt_pastMap`, `qProc_pastMap`, `yProc_zero_eq_pastMap` (`Y₀` is a function of `pastMap ω`, everywhere).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric GMCTilings

variable {d : ℕ}

/-- Translation invariance of Lebesgue measure on half-lines. -/
theorem integral_Iic_comp_add_left (f : ℝ → ℝ) (s t : ℝ) :
    ∫ v in Iic t, f (s + v) = ∫ v in Iic (s + t), f v := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) s).setIntegral_preimage_emb
    (measurableEmbedding_addLeft s) f (Iic (s + t))
  have hpre : (fun x => s + x) ⁻¹' Iic (s + t) = Iic t := by
    ext x; simp
  rw [hpre] at h
  exact h

/-! ### (d) Cocycles -/

/-- **Lemma B1.4 (d)**: `J_t(θ_s ω) = e^{-ξ w(s)} J_{s+t}(ω)` (for every `ω`). -/
theorem jInt_envFlow (ξ s t : ℝ) (ω : envSpace d) :
    jInt ξ (envFlow s ω) t = Real.exp (-(ξ * ω.1 s)) * jInt ξ ω (s + t) := by
  have e : (fun v => Real.exp (ξ * (envFlow s ω).1 v)) =
      fun v => Real.exp (-(ξ * ω.1 s)) * Real.exp (ξ * ω.1 (s + v)) := by
    funext v
    rw [envFlow_fst_apply, ← Real.exp_add]
    ring_nf
  rw [jInt, e, integral_const_mul, integral_Iic_comp_add_left (fun v => Real.exp (ξ * ω.1 v)) s t, jInt]

/-- **Lemma B1.4 (d)**: `q(t)(θ_s ω) = q(s+t)(ω)` (for every `ω`). -/
theorem qProc_envFlow (ξ s t : ℝ) (ω : envSpace d) : qProc ξ (envFlow s ω) t = qProc ξ ω (s + t) := by
  rw [qProc, qProc, jInt_envFlow, envFlow_fst_apply]
  have e : Real.exp (ξ * (ω.1 (s + t) - ω.1 s)) = Real.exp (-(ξ * ω.1 s)) * Real.exp (ξ * ω.1 (s + t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, mul_div_mul_left _ _ (Real.exp_pos _).ne']

section Good

variable {ξ a : ℝ} {ω : envSpace d}

/-- **Lemma B1.4 (d)**: `u(t)(θ_s ω) = u(s+t)(ω) − u(s)(ω)` on `Ω_good`. -/
theorem uClock_envFlow (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (s t : ℝ) :
    uClock ξ a (envFlow s ω) t = uClock ξ a ω (s + t) - uClock ξ a ω s := by
  rw [uClock_of_mem (envFlow_mem_goodSet hω s), uClock_of_mem hω, uClock_of_mem hω, jInt_envFlow,
    jInt_envFlow, add_zero, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have h0 := (jInt_pos hξ ha hω 0).ne'
  have hs := (jInt_pos hξ ha hω s).ne'
  have hst := (jInt_pos hξ ha hω (s + t)).ne'
  rw [Real.log_div hst hs, Real.log_div hst h0, Real.log_div hs h0]
  ring

/-- **Lemma B1.4 (d)**: `t(v)(θ_s ω) = t(u(s) + v)(ω) − s` on `Ω_good`. -/
theorem tClock_envFlow (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (s v : ℝ) :
    tClock ξ a (envFlow s ω) v = tClock ξ a ω (uClock ξ a ω s + v) - s := by
  refine (strictMono_uClock hξ ha (envFlow s ω)).injective ?_
  rw [uClock_tClock hξ ha, uClock_envFlow hξ ha hω, add_sub_cancel, uClock_tClock hξ ha]
  ring

/-- `Y_v(θ_s ω) = Y_{u(s)+v}(ω)` on `Ω_good`. -/
theorem yProc_envFlow (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (s v : ℝ) :
    yProc ξ a (envFlow s ω) v = yProc ξ a ω (uClock ξ a ω s + v) := by
  rw [yProc, yProc, qProc_envFlow, tClock_envFlow hξ ha hω, add_sub_cancel]

/-- **Lemma B1.4 (d)**: `Y_v(θ_{t(u₀)} ω) = Y_{u₀+v}(ω)` on `Ω_good`. -/
theorem yProc_envFlow_tClock (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u₀ v : ℝ) :
    yProc ξ a (envFlow (tClock ξ a ω u₀) ω) v = yProc ξ a ω (u₀ + v) := by
  rw [yProc_envFlow hξ ha hω, uClock_tClock hξ ha]

/-! ### (c) The identities (3.7) -/

/-- **Lemma B1.4 (c)**: `J_{t(u)} = e^{ξu} J_0`. -/
theorem jInt_tClock (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u : ℝ) :
    jInt ξ ω (tClock ξ a ω u) = Real.exp (ξ * u) * jInt ξ ω 0 := by
  have h := uClock_tClock hξ ha ω u
  rw [uClock_of_mem hω] at h
  have h0 := jInt_pos hξ ha hω 0
  have hpos : 0 < jInt ξ ω (tClock ξ a ω u) / jInt ξ ω 0 := div_pos (jInt_pos hξ ha hω _) h0
  have hlog : Real.log (jInt ξ ω (tClock ξ a ω u) / jInt ξ ω 0) = ξ * u := by
    have h' : ξ * (ξ⁻¹ * Real.log (jInt ξ ω (tClock ξ a ω u) / jInt ξ ω 0)) = ξ * u := by rw [h]
    rw [← h', ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
  have := Real.exp_log hpos
  rw [hlog] at this
  rw [this]
  field_simp

/-- **Lemma B1.4 (c)**: `ξ² Y₀ = q(0)` (and `q(0) = 1/J_0`, `qProc_zero_eq`). -/
theorem sq_mul_yProc_zero (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : ξ ^ 2 * yProc ξ a ω 0 = qProc ξ ω 0 := by
  rw [yProc, tClock_zero hξ ha]
  field_simp

/-- **Lemma B1.4 (c)**: `ξ² Y_u = e^{ξ w(t(u))}/J_{t(u)}`. -/
theorem sq_mul_yProc (hξ : 0 < ξ) (ω : envSpace d) (u : ℝ) :
    ξ ^ 2 * yProc ξ a ω u = Real.exp (ξ * ω.1 (tClock ξ a ω u)) / jInt ξ ω (tClock ξ a ω u) := by
  rw [yProc, qProc]
  field_simp

/-- `Y_u = Y₀ e^{ξ (w(t(u)) − u)}` (blueprint Lemma B1.4 (e), last formula; valid for every `u`). -/
theorem yProc_eq_forward (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u : ℝ) :
    yProc ξ a ω u = yProc ξ a ω 0 * Real.exp (ξ * (ω.1 (tClock ξ a ω u) - u)) := by
  rw [yProc, yProc, qProc, qProc, tClock_zero hξ ha, jInt_tClock hξ ha hω, hω.1, mul_zero, Real.exp_zero,
    mul_sub, Real.exp_sub]
  have h0 := (jInt_pos hξ ha hω 0).ne'
  field_simp

/-- **Lemma B1.4 (c)**: `w(t(u)) = u + ξ⁻¹ log(Y_u/Y₀)`. -/
theorem path_tClock (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u : ℝ) :
    ω.1 (tClock ξ a ω u) = u + ξ⁻¹ * Real.log (yProc ξ a ω u / yProc ξ a ω 0) := by
  have hY0 := (yProc_pos hξ ha hω 0).ne'
  rw [yProc_eq_forward hξ ha hω u, mul_div_cancel_left₀ _ hY0, Real.log_exp]
  field_simp
  ring

/-! ### (e) The forward formula -/

/-- **Lemma B1.4 (e)**: `J_t = J_0 (1 + q(0) A_t)`. -/
theorem jInt_eq_forward (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    jInt ξ ω t = jInt ξ ω 0 * (1 + qProc ξ ω 0 * aInt ξ ω t) := by
  rw [jInt_eq_jInt_zero_add hξ ha hω t, mul_add, mul_one, ← mul_assoc, mul_comm (jInt ξ ω 0),
    qProc_zero_mul_jInt hξ ha hω, one_mul]

theorem one_add_forward_pos (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    0 < 1 + ξ ^ 2 * yProc ξ a ω 0 * aInt ξ ω t := by
  have h := jInt_eq_forward hξ ha hω t
  rw [← sq_mul_yProc_zero hξ ha ω] at h
  have h0 := jInt_pos hξ ha hω 0
  have ht := jInt_pos hξ ha hω t
  rw [h] at ht
  exact pos_of_mul_pos_right ht h0.le

/-- **Lemma B1.4 (e)**: `u(t) = ξ⁻¹ log(1 + ξ² Y₀ A_t)`. -/
theorem uClock_eq_forward (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    uClock ξ a ω t = ξ⁻¹ * Real.log (1 + ξ ^ 2 * yProc ξ a ω 0 * aInt ξ ω t) := by
  rw [uClock_of_mem hω, jInt_eq_forward hξ ha hω t, sq_mul_yProc_zero hξ ha,
    mul_div_cancel_left₀ _ (jInt_pos hξ ha hω 0).ne']

/-- **Lemma B1.4 (e)**: for `ℓ ≥ 0`, `t(ℓ) = inf {t ≥ 0 : ξ² Y₀ A_t ≥ e^{ξℓ} − 1}`. -/
theorem tClock_eq_forward (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    tClock ξ a ω ℓ = sInf {t | 0 ≤ t ∧ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * yProc ξ a ω 0 * aInt ξ ω t} := by
  have h0 : 0 ≤ tClock ξ a ω ℓ := by
    rw [le_tClock_iff hξ ha, uClock_zero]; exact hℓ
  have e : {t | 0 ≤ t ∧ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * yProc ξ a ω 0 * aInt ξ ω t} = Ici (tClock ξ a ω ℓ) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici]
    rw [tClock_le_iff hξ ha, uClock_eq_forward hξ ha hω, ← div_eq_inv_mul,
      le_div_iff₀ hξ, Real.le_log_iff_exp_le (one_add_forward_pos hξ ha hω t), mul_comm ℓ ξ]
    constructor
    · rintro ⟨-, h⟩; linarith
    · intro h
      refine ⟨?_, by linarith⟩
      refine h0.trans ?_
      rw [tClock_le_iff hξ ha, uClock_eq_forward hξ ha hω, ← div_eq_inv_mul, le_div_iff₀ hξ,
        Real.le_log_iff_exp_le (one_add_forward_pos hξ ha hω t), mul_comm ℓ ξ]
      exact h
  rw [e, csInf_Ici]

end Good

/-! ### Measurability -/

theorem measurable_expPath_uncurry (ξ : ℝ) :
    Measurable fun p : ℝ × envSpace d => Real.exp (ξ * p.2.1 p.1) := by
  have hc : Continuous fun q : C(ℝ, ℝ) × ℝ => Real.exp (ξ * q.1 q.2) := by
    fun_prop
  exact hc.measurable.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)

/-- `(t, ω) ↦ J_t(ω)` is jointly measurable. -/
theorem measurable_jInt_uncurry (ξ : ℝ) : Measurable fun p : ℝ × envSpace d => jInt ξ p.2 p.1 := by
  set F : (ℝ × envSpace d) × ℝ → ℝ :=
    {q | q.2 ≤ q.1.1}.indicator fun q => Real.exp (ξ * q.1.2.1 q.2)
  have hF : Measurable F := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    exact (measurable_expPath_uncurry ξ).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have e : (fun p : ℝ × envSpace d => jInt ξ p.2 p.1) = fun p => ∫ v, F (p, v) := by
    funext p
    rw [jInt, ← integral_indicator measurableSet_Iic]
    rfl
  rw [e]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_jInt (ξ t : ℝ) : Measurable fun ω : envSpace d => jInt ξ ω t :=
  (measurable_jInt_uncurry ξ).comp (measurable_const.prodMk measurable_id)

/-- `(t, ω) ↦ q(t)(ω)` is jointly measurable. -/
theorem measurable_qProc_uncurry (ξ : ℝ) : Measurable fun p : ℝ × envSpace d => qProc ξ p.2 p.1 :=
  (measurable_expPath_uncurry ξ).div (measurable_jInt_uncurry ξ)

theorem measurable_qProc (ξ t : ℝ) : Measurable fun ω : envSpace d => qProc ξ ω t :=
  (measurable_qProc_uncurry ξ).comp (measurable_const.prodMk measurable_id)

/-- `(t, ω) ↦ u(t)(ω)` is jointly measurable. -/
theorem measurable_uClock_uncurry (ξ a : ℝ) : Measurable fun p : ℝ × envSpace d => uClock ξ a p.2 p.1 := by
  classical
  have e : (fun p : ℝ × envSpace d => uClock ξ a p.2 p.1) = fun p =>
      if p.2 ∈ goodSet d a then ξ⁻¹ * Real.log (jInt ξ p.2 p.1 / jInt ξ p.2 0) else p.1 := by
    funext p; rfl
  rw [e]
  refine Measurable.ite (measurable_snd (measurableSet_goodSet a)) ?_ measurable_fst
  exact measurable_const.mul (((measurable_jInt_uncurry ξ).div ((measurable_jInt ξ 0).comp measurable_snd)).log)

theorem measurable_uClock (ξ a t : ℝ) : Measurable fun ω : envSpace d => uClock ξ a ω t :=
  (measurable_uClock_uncurry ξ a).comp (measurable_const.prodMk measurable_id)

/-- `(u, ω) ↦ t(u)(ω)` is jointly measurable. -/
theorem measurable_tClock_uncurry {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) :
    Measurable fun p : ℝ × envSpace d => tClock ξ a p.2 p.1 := by
  refine measurable_of_Iic fun x => ?_
  have e : (fun p : ℝ × envSpace d => tClock ξ a p.2 p.1) ⁻¹' Iic x = {p | p.1 ≤ uClock ξ a p.2 x} := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    exact tClock_le_iff hξ ha p.2
  rw [e]
  exact measurableSet_le measurable_fst ((measurable_uClock ξ a x).comp measurable_snd)

/-- `(u, ω) ↦ Y_u(ω)` is jointly measurable. -/
theorem measurable_yProc_uncurry {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) :
    Measurable fun p : ℝ × envSpace d => yProc ξ a p.2 p.1 :=
  ((measurable_qProc_uncurry ξ).comp ((measurable_tClock_uncurry hξ ha).prodMk measurable_snd)).div_const _

/-- The `u`-shift `Ψ_u ω = θ_{t(u)} ω`. -/
noncomputable def uShift (ξ a u : ℝ) (ω : envSpace d) : envSpace d := envFlow (tClock ξ a ω u) ω

/-- `(u, ω) ↦ Ψ_u ω = θ_{t(u)} ω` is jointly measurable. -/
theorem measurable_uShift_uncurry {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) :
    Measurable fun p : ℝ × envSpace d => uShift ξ a p.1 p.2 :=
  measurable_envFlow.comp ((measurable_tClock_uncurry hξ ha).prodMk measurable_snd)

theorem measurable_uShift {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (u : ℝ) :
    Measurable (uShift (d := d) ξ a u) :=
  (measurable_uShift_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)

section UShift

variable {ξ a : ℝ} {ω : envSpace d}

theorem uShift_mem_goodSet (hω : ω ∈ goodSet d a) (u : ℝ) : uShift ξ a u ω ∈ goodSet d a :=
  envFlow_mem_goodSet hω _

@[simp] theorem uShift_zero (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) : uShift ξ a 0 ω = ω := by
  rw [uShift, tClock_zero hξ ha, envFlow_zero hω.1]

/-- `Ψ_w(θ_s ω) = Ψ_{u(s) + w}(ω)` on `Ω_good`. -/
theorem uShift_envFlow (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (s w : ℝ) :
    uShift ξ a w (envFlow s ω) = uShift ξ a (uClock ξ a ω s + w) ω := by
  rw [uShift, uShift, tClock_envFlow hξ ha hω, ← envFlow_add, sub_add_cancel]

/-- `Ψ_{w+w'} = Ψ_w ∘ Ψ_{w'}` on `Ω_good`. -/
theorem uShift_add (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (w w' : ℝ) :
    uShift ξ a (w + w') ω = uShift ξ a w (uShift ξ a w' ω) := by
  rw [show uShift ξ a w' ω = envFlow (tClock ξ a ω w') ω from rfl, uShift_envFlow hξ ha hω,
    uClock_tClock hξ ha, add_comm w' w]

/-- `Y_v(Ψ_{u₀} ω) = Y_{u₀+v}(ω)` on `Ω_good`. -/
theorem yProc_uShift (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u₀ v : ℝ) :
    yProc ξ a (uShift ξ a u₀ ω) v = yProc ξ a ω (u₀ + v) :=
  yProc_envFlow_tClock hξ ha hω u₀ v

/-- `u(t)(Ψ_{u₀} ω) = u(t(u₀) + t)(ω) − u₀` on `Ω_good`. -/
theorem uClock_uShift (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u₀ t : ℝ) :
    uClock ξ a (uShift ξ a u₀ ω) t = uClock ξ a ω (tClock ξ a ω u₀ + t) - u₀ := by
  rw [uShift, uClock_envFlow hξ ha hω, uClock_tClock hξ ha]

end UShift

/-! ### `J_0`, `q(0)`, `Y₀` are functions of the past -/

theorem jInt_pastMap (ξ : ℝ) (ω : envSpace d) : jInt ξ (pastMap ω) 0 = jInt ξ ω 0 := by
  refine setIntegral_congr_fun measurableSet_Iic fun v (hv : v ≤ 0) => ?_
  simp only [pastMap, pastStop_apply_of_nonpos _ hv]

theorem qProc_pastMap (ξ : ℝ) (ω : envSpace d) : qProc ξ (pastMap ω) 0 = qProc ξ ω 0 := by
  rw [qProc, qProc, jInt_pastMap]
  simp [pastMap]

/-- `Y₀ = q(0)/ξ²` is a measurable function of the past data `pastMap ω` (everywhere). -/
theorem yProc_zero_eq_pastMap {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) :
    yProc ξ a ω 0 = qProc ξ (pastMap ω) 0 / ξ ^ 2 := by
  rw [yProc, tClock_zero hξ ha, qProc_pastMap]

/-! ### The forward functionals of `(Y₀, w⁺)` (fresh start; blueprint B3 setting) -/

/-- `A_t(V) = ∫_0^t e^{ξ V_s} ds` for a forward path `V ∈ C([0,∞), ℝ)`. -/
noncomputable def fwdA (ξ : ℝ) (V : C(ℝ≥0, ℝ)) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (ξ * V s.toNNReal)

/-- `τ_ℓ(y, V) = inf {t ≥ 0 : ξ² y A_t(V) ≥ e^{ξℓ} − 1}`. -/
noncomputable def fwdTau (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) (ℓ : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t}

/-- `Y_ℓ(y, V) = y e^{ξ (V_{τ_ℓ} − ℓ)}`. -/
noncomputable def fwdY (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) (ℓ : ℝ) : ℝ :=
  y * Real.exp (ξ * (V (fwdTau ξ y V ℓ).toNNReal - ℓ))

/-- For `t ≥ 0`, `A_t(ω) = A_t(w⁺)`, `w⁺ = fwdPath ω.1`. -/
theorem aInt_eq_fwdA (ξ : ℝ) (ω : envSpace d) {t : ℝ} (ht : 0 ≤ t) : aInt ξ ω t = fwdA ξ (fwdPath ω.1) t := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [fwdPath_apply, Real.coe_toNNReal _ hs.1]

section Forward

variable {ξ a : ℝ} {ω : envSpace d}

theorem tClock_nonneg (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 0 ≤ tClock ξ a ω ℓ := by
  rw [le_tClock_iff hξ ha, uClock_zero]; exact hℓ

/-- **Fresh start, times**: for `ℓ ≥ 0`, `t(ℓ)(ω) = τ_ℓ(Y₀(ω), w⁺(ω))` on `Ω_good`. -/
theorem tClock_eq_fwdTau (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    tClock ξ a ω ℓ = fwdTau ξ (yProc ξ a ω 0) (fwdPath ω.1) ℓ := by
  rw [tClock_eq_forward hξ ha hω hℓ, fwdTau]
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨ht, h⟩; exact ⟨ht, by rwa [← aInt_eq_fwdA ξ ω ht]⟩
  · rintro ⟨ht, h⟩; exact ⟨ht, by rwa [aInt_eq_fwdA ξ ω ht]⟩

/-- **Fresh start, the process `Y`**: for `ℓ ≥ 0`, `Y_ℓ(ω) = Y_ℓ(Y₀(ω), w⁺(ω))` on `Ω_good`. -/
theorem yProc_eq_fwdY (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    yProc ξ a ω ℓ = fwdY ξ (yProc ξ a ω 0) (fwdPath ω.1) ℓ := by
  rw [yProc_eq_forward hξ ha hω ℓ, fwdY, ← tClock_eq_fwdTau hξ ha hω hℓ, fwdPath_apply,
    Real.coe_toNNReal _ (tClock_nonneg hξ ha ω hℓ)]

end Forward

end ConformalDimension.Radial
