import Mathlib

/-!
# The abstract Palm identity for an absolutely continuous clock (blueprint B, Lemma B2.1)

Setting (as written in the blueprint): `(Ω, 𝓕, P₀)` carries a measurable flow `θ` (`(s, ω) ↦ θ_s ω` jointly measurable,
`θ_{s+t} = θ_s θ_t` and `θ_0 = id` on a `θ`-invariant measurable set `Ω₁` of full measure, `P₀` is `θ_s`-invariant for
every `s`), and `v : Ω → ℝ` is measurable with, for `ω ∈ Ω₁`, `s ↦ v(θ_s ω)` continuous and positive and
`∫_0^{±∞} v(θ_s ω) ds = ±∞` (`IsPalmClock`), and `c = E₀ v < ∞`. Put `U_ω(t) = ∫_0^t v(θ_s ω) ds` (`palmClock`),
`T_ω = U_ω⁻¹` (`palmInv`) and `Ψ_u ω = θ_{T_ω(u)} ω` on `Ω₁`, `Ψ_u = id` off `Ω₁` (`palmShift`). Then:

* (a) `palmClock_flow`: `U_{θ_t ω}(s) = U_ω(t+s) − U_ω(t)`; `palmInv_flow`: `T_{θ_t ω}(w) = T_ω(w + U_ω(t)) − t`;
  `palmShift_flow`: `Ψ_w(θ_t ω) = Ψ_{w + U_ω(t)} ω`; `palmShift_add`: `Ψ_{w+w'} = Ψ_w Ψ_{w'}` (on `Ω₁`);
  `measurable_palmShift_uncurry`: `(u, ω) ↦ Ψ_u ω` is measurable;
* (b) `isProbabilityMeasure_palmMeasure`: `P_* = c⁻¹ v · P₀` (`palmMeasure P₀ v`) is a probability measure, and
  `map_palmShift_palmMeasure`: `P_* ∘ Ψ_u⁻¹ = P_*` for every `u`.

The proof is the blueprint's: for bounded measurable `f` and `G(ω) = ∫_0^u f(Ψ_w ω) dw`, pathwise on `Ω₁`
`G(θ_1 ω) − G(ω) = ∫_0^1 v(θ_t ω) [f(Ψ_u θ_t ω) − f(θ_t ω)] dt` (cocycle, then the change of variables `w = U_ω(t)`,
Mathlib's `integral_image_eq_integral_abs_deriv_smul`, valid for every integrand), and taking `E₀` (Fubini and
`θ`-invariance) gives `E₀[v · f ∘ Ψ_u] = E₀[v · f]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ConformalDimension.Radial

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A jointly measurable flow `θ` which is a flow (`θ_0 = id`, `θ_{s+t} = θ_s θ_t`) on the `θ`-invariant measurable set
`Ω₁`. -/
structure IsFlowOn (θ : ℝ → Ω → Ω) (Ω₁ : Set Ω) : Prop where
  measurable : Measurable fun p : ℝ × Ω => θ p.1 p.2
  measurableSet : MeasurableSet Ω₁
  mapsTo : ∀ s, ∀ ω ∈ Ω₁, θ s ω ∈ Ω₁
  zero : ∀ ω ∈ Ω₁, θ 0 ω = ω
  add : ∀ s t, ∀ ω ∈ Ω₁, θ (s + t) ω = θ s (θ t ω)

/-- The hypotheses of Lemma B2.1 on the clock density `v`. -/
structure IsPalmClock (θ : ℝ → Ω → Ω) (Ω₁ : Set Ω) (v : Ω → ℝ) : Prop where
  measurable : Measurable v
  pos : ∀ ω ∈ Ω₁, ∀ s, 0 < v (θ s ω)
  continuous : ∀ ω ∈ Ω₁, Continuous fun s => v (θ s ω)
  tendsto_atTop : ∀ ω ∈ Ω₁, Tendsto (fun t => ∫ s in (0 : ℝ)..t, v (θ s ω)) atTop atTop
  tendsto_atBot : ∀ ω ∈ Ω₁, Tendsto (fun t => ∫ s in (0 : ℝ)..t, v (θ s ω)) atBot atBot

/-- The clock `U_ω(t) = ∫_0^t v(θ_s ω) ds`. -/
noncomputable def palmClock (θ : ℝ → Ω → Ω) (v : Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, v (θ s ω)

open Classical in
/-- The inverse clock `T_ω = U_ω⁻¹` on `Ω₁` (`T_ω(u) = inf {t : u ≤ U_ω(t)}`), junk `0` off `Ω₁`. -/
noncomputable def palmInv (θ : ℝ → Ω → Ω) (v : Ω → ℝ) (Ω₁ : Set Ω) (ω : Ω) (u : ℝ) : ℝ :=
  if ω ∈ Ω₁ then sInf {t | u ≤ palmClock θ v ω t} else 0

open Classical in
/-- The `u`-flow `Ψ_u ω = θ_{T_ω(u)} ω` on `Ω₁`, `Ψ_u = id` off `Ω₁`. -/
noncomputable def palmShift (θ : ℝ → Ω → Ω) (v : Ω → ℝ) (Ω₁ : Set Ω) (u : ℝ) (ω : Ω) : Ω :=
  if ω ∈ Ω₁ then θ (palmInv θ v Ω₁ ω u) ω else ω

/-- The Palm measure `P_* = (v / E₀ v) · P₀`. -/
noncomputable def palmMeasure (P₀ : Measure Ω) (v : Ω → ℝ) : Measure Ω :=
  P₀.withDensity fun ω => ENNReal.ofReal (v ω / ∫ ω', v ω' ∂P₀)

/-- Measurability of a parametric interval integral of a jointly measurable integrand. -/
theorem measurable_intervalIntegral_of_uncurry {F : Ω → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (a b : ℝ) :
    Measurable fun ω => ∫ x in a..b, F ω x := by
  have h1 := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b a))).measurable
  exact h1.sub h2

variable {θ : ℝ → Ω → Ω} {Ω₁ : Set Ω} {v : Ω → ℝ}

section Clock

omit [MeasurableSpace Ω] in
@[simp] theorem palmClock_zero (θ : ℝ → Ω → Ω) (v : Ω → ℝ) (ω : Ω) : palmClock θ v ω 0 = 0 :=
  intervalIntegral.integral_same

theorem hasDerivAt_palmClock (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (t : ℝ) :
    HasDerivAt (palmClock θ v ω) (v (θ t ω)) t :=
  ((hv.continuous ω hω).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_palmClock (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) : Continuous (palmClock θ v ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_palmClock hv hω t).continuousAt

theorem strictMono_palmClock (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) : StrictMono (palmClock θ v ω) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAt_palmClock hv hω t).deriv]
  exact hv.pos ω hω t

/-- `U_ω` is an increasing bijection of `ℝ` for `ω ∈ Ω₁`. -/
noncomputable def palmIso (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (palmClock θ v ω) (strictMono_palmClock hv hω)
    ((continuous_palmClock hv hω).surjective (hv.tendsto_atTop ω hω) (hv.tendsto_atBot ω hω))

@[simp] theorem coe_palmIso (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) :
    ⇑(palmIso hv hω) = palmClock θ v ω := rfl

theorem palmInv_eq_symm (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (u : ℝ) :
    palmInv θ v Ω₁ ω u = (palmIso hv hω).symm u := by
  have e : {t | u ≤ palmClock θ v ω t} = Ici ((palmIso hv hω).symm u) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici, OrderIso.symm_apply_le, coe_palmIso]
  simp only [palmInv, hω, ↓reduceIte, e, csInf_Ici]

theorem palmClock_palmInv (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (u : ℝ) :
    palmClock θ v ω (palmInv θ v Ω₁ ω u) = u := by
  rw [palmInv_eq_symm hv hω, ← coe_palmIso hv hω, OrderIso.apply_symm_apply]

theorem palmInv_palmClock (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (t : ℝ) :
    palmInv θ v Ω₁ ω (palmClock θ v ω t) = t := by
  rw [palmInv_eq_symm hv hω, ← coe_palmIso hv hω, OrderIso.symm_apply_apply]

theorem palmInv_le_iff (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) {u t : ℝ} :
    palmInv θ v Ω₁ ω u ≤ t ↔ u ≤ palmClock θ v ω t := by
  rw [palmInv_eq_symm hv hω, OrderIso.symm_apply_le, coe_palmIso]

omit [MeasurableSpace Ω] in
theorem palmShift_of_mem {ω : Ω} (hω : ω ∈ Ω₁) (u : ℝ) : palmShift θ v Ω₁ u ω = θ (palmInv θ v Ω₁ ω u) ω := by
  simp only [palmShift, hω, ↓reduceIte]

omit [MeasurableSpace Ω] in
theorem palmShift_of_not_mem {ω : Ω} (hω : ω ∉ Ω₁) (u : ℝ) : palmShift θ v Ω₁ u ω = ω := by
  simp only [palmShift, hω, ↓reduceIte]

/-! ### (a) Cocycles -/

/-- **Lemma B2.1 (a)**: `U_{θ_t ω}(s) = U_ω(t+s) − U_ω(t)`. -/
theorem palmClock_flow (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (t s : ℝ) :
    palmClock θ v (θ t ω) s = palmClock θ v ω (t + s) - palmClock θ v ω t := by
  have hc := hv.continuous ω hω
  have e : palmClock θ v (θ t ω) s = ∫ r in (0 : ℝ)..s, v (θ (r + t) ω) := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hθ.add r t ω hω]
  rw [e, intervalIntegral.integral_comp_add_right (fun r => v (θ r ω)) t, zero_add, add_comm s t, palmClock,
    palmClock, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

/-- **Lemma B2.1 (a)**: `T_{θ_t ω}(w) = T_ω(w + U_ω(t)) − t`. -/
theorem palmInv_flow (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (t w : ℝ) :
    palmInv θ v Ω₁ (θ t ω) w = palmInv θ v Ω₁ ω (w + palmClock θ v ω t) - t := by
  have hω' := hθ.mapsTo t ω hω
  refine (strictMono_palmClock hv hω').injective ?_
  rw [palmClock_palmInv hv hω', palmClock_flow hθ hv hω, add_sub_cancel, palmClock_palmInv hv hω]
  ring

/-- **Lemma B2.1 (a)**: `Ψ_w(θ_t ω) = Ψ_{w + U_ω(t)}(ω)`. -/
theorem palmShift_flow (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (t w : ℝ) :
    palmShift θ v Ω₁ w (θ t ω) = palmShift θ v Ω₁ (w + palmClock θ v ω t) ω := by
  rw [palmShift_of_mem (hθ.mapsTo t ω hω), palmShift_of_mem hω, palmInv_flow hθ hv hω,
    ← hθ.add _ _ ω hω, sub_add_cancel]

/-- `Ψ_{U_ω(t)} ω = θ_t ω`. -/
theorem palmShift_palmClock (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (t : ℝ) :
    palmShift θ v Ω₁ (palmClock θ v ω t) ω = θ t ω := by
  rw [palmShift_of_mem hω, palmInv_palmClock hv hω]

theorem palmShift_mem (hθ : IsFlowOn θ Ω₁) {ω : Ω} (hω : ω ∈ Ω₁) (u : ℝ) : palmShift θ v Ω₁ u ω ∈ Ω₁ := by
  rw [palmShift_of_mem hω]
  exact hθ.mapsTo _ ω hω

/-- **Lemma B2.1 (a)**: `Ψ_{w+w'} = Ψ_w Ψ_{w'}` on `Ω₁`. -/
theorem palmShift_add (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) {ω : Ω} (hω : ω ∈ Ω₁) (w w' : ℝ) :
    palmShift θ v Ω₁ (w + w') ω = palmShift θ v Ω₁ w (palmShift θ v Ω₁ w' ω) := by
  rw [palmShift_of_mem hω w', palmShift_flow hθ hv hω, palmClock_palmInv hv hω]

/-! ### Measurability -/

theorem measurable_flow_swap (hθ : IsFlowOn θ Ω₁) : Measurable fun p : Ω × ℝ => θ p.2 p.1 :=
  hθ.measurable.comp measurable_swap

theorem measurable_palmClock (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (t : ℝ) :
    Measurable fun ω => palmClock θ v ω t :=
  measurable_intervalIntegral_of_uncurry (F := fun ω s => v (θ s ω))
    (hv.measurable.comp (measurable_flow_swap hθ)) 0 t

/-- `(u, ω) ↦ T_ω(u)` is measurable. -/
theorem measurable_palmInv_uncurry (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) :
    Measurable fun p : ℝ × Ω => palmInv θ v Ω₁ p.2 p.1 := by
  classical
  refine measurable_of_Iic fun x => ?_
  have e : (fun p : ℝ × Ω => palmInv θ v Ω₁ p.2 p.1) ⁻¹' Iic x =
      ({p : ℝ × Ω | p.2 ∈ Ω₁} ∩ {p | p.1 ≤ palmClock θ v p.2 x}) ∪
        ({p : ℝ × Ω | p.2 ∉ Ω₁} ∩ {_p | (0 : ℝ) ≤ x}) := by
    ext ⟨u, ω⟩
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq]
    by_cases hω : ω ∈ Ω₁
    · simp only [hω, true_and, not_true_eq_false, false_and, or_false]
      exact palmInv_le_iff hv hω
    · simp only [hω, false_and, not_false_eq_true, true_and, false_or, palmInv, ↓reduceIte]
  rw [e]
  refine (MeasurableSet.inter (measurable_snd hθ.measurableSet)
    (measurableSet_le measurable_fst ((measurable_palmClock hθ hv x).comp measurable_snd))).union
    (MeasurableSet.inter (measurable_snd hθ.measurableSet.compl) (MeasurableSet.const _))

/-- **Lemma B2.1 (a)**: `(u, ω) ↦ Ψ_u ω` is measurable. -/
theorem measurable_palmShift_uncurry (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) :
    Measurable fun p : ℝ × Ω => palmShift θ v Ω₁ p.1 p.2 := by
  classical
  refine Measurable.ite (measurable_snd hθ.measurableSet) ?_ measurable_snd
  exact hθ.measurable.comp ((measurable_palmInv_uncurry hθ hv).prodMk measurable_snd)

theorem measurable_palmShift (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (u : ℝ) :
    Measurable (palmShift θ v Ω₁ u) :=
  (measurable_palmShift_uncurry hθ hv).comp (measurable_const.prodMk measurable_id)

/-! ### The pathwise identity -/

/-- The pathwise identity of the proof of Lemma B2.1 (b): for `ω ∈ Ω₁` and `f` measurable with `|f| ≤ 1`,
`∫_0^u f(Ψ_w θ_1 ω) dw − ∫_0^u f(Ψ_w ω) dw = ∫_0^1 v(θ_t ω) [f(Ψ_u θ_t ω) − f(θ_t ω)] dt`. -/
theorem palm_pathwise (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) {f : Ω → ℝ} (hf : Measurable f) (hfb : ∀ ω, |f ω| ≤ 1) {ω : Ω} (hω : ω ∈ Ω₁) (u : ℝ) :
    (∫ w in (0 : ℝ)..u, f (palmShift θ v Ω₁ w (θ 1 ω))) - ∫ w in (0 : ℝ)..u, f (palmShift θ v Ω₁ w ω) =
      ∫ t in (0 : ℝ)..1, v (θ t ω) * (f (palmShift θ v Ω₁ u (θ t ω)) - f (θ t ω)) := by
  set g : ℝ → ℝ := fun w => f (palmShift θ v Ω₁ w ω) with hg_def
  set U := palmClock θ v ω
  have hgm : Measurable g :=
    hf.comp ((measurable_palmShift_uncurry hθ hv).comp (measurable_id.prodMk measurable_const))
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hgm.aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hfb _
  have hgi' : ∀ a b c : ℝ, IntervalIntegrable (fun w => g (w + c)) volume a b := fun a b c => by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (hgm.comp (measurable_id.add_const c)).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hfb _
  -- the antiderivative
  have hΦ : ∀ b c : ℝ, ∫ x in c..b, g x = (∫ x in (0 : ℝ)..b, g x) - ∫ x in (0 : ℝ)..c, g x := fun b c =>
    (intervalIntegral.integral_interval_sub_left (hgi 0 b) (hgi 0 c)).symm
  have hc₁ : 0 < U 1 := by
    have := strictMono_palmClock hv hω (zero_lt_one' ℝ)
    rwa [palmClock_zero] at this
  -- step (ii): the shifted integral
  have h2 : (∫ w in (0 : ℝ)..u, f (palmShift θ v Ω₁ w (θ 1 ω))) = ∫ w in U 1..u + U 1, g w := by
    have hsh := intervalIntegral.integral_comp_add_right g (U 1) (a := 0) (b := u)
    rw [zero_add] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr fun w _ => ?_
    show f (palmShift θ v Ω₁ w (θ 1 ω)) = f (palmShift θ v Ω₁ (w + palmClock θ v ω 1) ω)
    rw [palmShift_flow hθ hv hω]
  -- step (iii): rearrangement
  have h3 : (∫ w in U 1..u + U 1, g w) - ∫ w in (0 : ℝ)..u, g w =
      ∫ w in (0 : ℝ)..U 1, (g (w + u) - g w) := by
    rw [intervalIntegral.integral_sub (hgi' _ _ u) (hgi _ _), intervalIntegral.integral_comp_add_right g u,
      zero_add, hΦ (u + U 1) (U 1), hΦ (U 1 + u) u, add_comm (U 1) u]
    ring
  -- step (iv): the change of variables `w = U(t)`
  have h4 : ∫ w in (0 : ℝ)..U 1, (g (w + u) - g w) =
      ∫ t in (0 : ℝ)..1, v (θ t ω) * (g (U t + u) - g (U t)) := by
    rw [intervalIntegral.integral_of_le hc₁.le, intervalIntegral.integral_of_le zero_le_one]
    have himg : U '' Ioc 0 1 = Ioc 0 (U 1) := by
      have := (palmIso hv hω).image_Ioc 0 1
      simp only [coe_palmIso] at this
      rw [this, palmClock_zero]
    have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
      (fun x _ => (hasDerivAt_palmClock hv hω x).hasDerivWithinAt)
      ((strictMono_palmClock hv hω).injective.injOn) (fun w => g (w + u) - g w)
    rw [himg] at hcv
    rw [hcv]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [abs_of_pos (hv.pos ω hω t), smul_eq_mul]
  -- step (v): back to `θ`
  have h5 : ∫ t in (0 : ℝ)..1, v (θ t ω) * (g (U t + u) - g (U t)) =
      ∫ t in (0 : ℝ)..1, v (θ t ω) * (f (palmShift θ v Ω₁ u (θ t ω)) - f (θ t ω)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg_def]
    rw [add_comm (U t) u, ← palmShift_flow hθ hv hω, palmShift_palmClock hv hω]
  rw [h2, h3, h4, h5]

end Clock

/-! ### (b) Invariance of the Palm measure -/

section Invariance

variable {P₀ : Measure Ω} [IsProbabilityMeasure P₀]

omit [IsProbabilityMeasure P₀] in
theorem palm_v_nonneg (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (hΩ₁ : ∀ᵐ ω ∂P₀, ω ∈ Ω₁) :
    0 ≤ᵐ[P₀] v := by
  filter_upwards [hΩ₁] with ω hω
  have := hv.pos ω hω 0
  rw [hθ.zero ω hω] at this
  exact this.le

theorem integral_palm_v_pos (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (hΩ₁ : ∀ᵐ ω ∂P₀, ω ∈ Ω₁)
    (hint : Integrable v P₀) : 0 < ∫ ω, v ω ∂P₀ := by
  rw [integral_pos_iff_support_of_nonneg_ae (palm_v_nonneg hθ hv hΩ₁) hint]
  have hsupp : Ω₁ ⊆ Function.support v := fun ω hω => by
    have := hv.pos ω hω 0
    rw [hθ.zero ω hω] at this
    exact this.ne'
  have h1 : P₀ Ω₁ = 1 := by
    rw [← prob_compl_eq_zero_iff hθ.measurableSet]
    exact ae_iff.1 hΩ₁
  calc (0 : ℝ≥0∞) < 1 := zero_lt_one
    _ = P₀ Ω₁ := h1.symm
    _ ≤ P₀ (Function.support v) := measure_mono hsupp

/-- `P_*(B) = c⁻¹ ∫_B v dP₀`. -/
theorem palmMeasure_apply (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (hΩ₁ : ∀ᵐ ω ∂P₀, ω ∈ Ω₁)
    (hint : Integrable v P₀) {B : Set Ω} (hB : MeasurableSet B) :
    palmMeasure P₀ v B = ENNReal.ofReal ((∫ ω in B, v ω ∂P₀) / ∫ ω, v ω ∂P₀) := by
  rw [palmMeasure, withDensity_apply _ hB, ← integral_div]
  refine (ofReal_integral_eq_lintegral_ofReal (hint.div_const _).integrableOn ?_).symm
  have hc := integral_palm_v_pos hθ hv hΩ₁ hint
  filter_upwards [ae_restrict_of_ae (palm_v_nonneg hθ hv hΩ₁)] with ω hω
  exact div_nonneg hω hc.le

/-- **Lemma B2.1 (b)**: `P_*` is a probability measure. -/
theorem isProbabilityMeasure_palmMeasure (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (hΩ₁ : ∀ᵐ ω ∂P₀, ω ∈ Ω₁)
    (hint : Integrable v P₀) : IsProbabilityMeasure (palmMeasure P₀ v) := by
  constructor
  rw [palmMeasure_apply hθ hv hΩ₁ hint MeasurableSet.univ, Measure.restrict_univ,
    div_self (integral_palm_v_pos hθ hv hΩ₁ hint).ne', ENNReal.ofReal_one]

/-- The key identity of Lemma B2.1 (b): `E₀[v · f ∘ Ψ_u] = E₀[v · f]` for measurable `f` with `|f| ≤ 1`. -/
theorem integral_mul_comp_palmShift (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (hΩ₁ : ∀ᵐ ω ∂P₀, ω ∈ Ω₁)
    (hpres : ∀ s, MeasurePreserving (θ s) P₀ P₀) (hint : Integrable v P₀) {f : Ω → ℝ} (hf : Measurable f)
    (hfb : ∀ ω, |f ω| ≤ 1) (u : ℝ) :
    ∫ ω, v ω * f (palmShift θ v Ω₁ u ω) ∂P₀ = ∫ ω, v ω * f ω ∂P₀ := by
  have hΨ := measurable_palmShift hθ hv u
  -- `G` and its invariance
  set G : Ω → ℝ := fun ω => ∫ w in (0 : ℝ)..u, f (palmShift θ v Ω₁ w ω) with hG_def
  have hGm : Measurable G := measurable_intervalIntegral_of_uncurry
    (F := fun ω w => f (palmShift θ v Ω₁ w ω))
    (hf.comp ((measurable_palmShift_uncurry hθ hv).comp measurable_swap)) 0 u
  have hGb : ∀ ω, ‖G ω‖ ≤ |u| := fun ω => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
      (f := fun w => f (palmShift θ v Ω₁ w ω)) (C := 1) fun w _ => by
        simpa [Real.norm_eq_abs] using hfb _
    simpa using this
  have hGi : Integrable G P₀ := (integrable_const |u|).mono' hGm.aestronglyMeasurable (ae_of_all _ hGb)
  have hG0 : ∫ ω, (G (θ 1 ω) - G ω) ∂P₀ = 0 := by
    rw [integral_sub (f := fun ω => G (θ 1 ω)) ((hpres 1).integrable_comp_of_integrable hGi) hGi]
    have : ∫ ω, G (θ 1 ω) ∂P₀ = ∫ ω, G ω ∂P₀ := by
      conv_rhs => rw [← (hpres 1).map_eq]
      rw [integral_map (hpres 1).measurable.aemeasurable hGm.aestronglyMeasurable]
    rw [this, sub_self]
  -- the integrand of the right side
  set F : Ω → ℝ → ℝ := fun ω t => v (θ t ω) * (f (palmShift θ v Ω₁ u (θ t ω)) - f (θ t ω)) with hF_def
  have hFm : Measurable (Function.uncurry F) := by
    have hθm := measurable_flow_swap hθ
    exact (hv.measurable.comp hθm).mul ((hf.comp (hΨ.comp hθm)).sub (hf.comp hθm))
  have hvθ : ∀ t, Integrable (fun ω => v (θ t ω)) P₀ := fun t => (hpres t).integrable_comp_of_integrable hint
  have hFbound : ∀ ω t, ‖F ω t‖ ≤ 2 * ‖v (θ t ω)‖ := fun ω t => by
    simp only [hF_def, norm_mul, Real.norm_eq_abs]
    have h1 := hfb (palmShift θ v Ω₁ u (θ t ω))
    have h2 := hfb (θ t ω)
    have h3 : |f (palmShift θ v Ω₁ u (θ t ω)) - f (θ t ω)| ≤ 2 := by
      calc _ ≤ |f (palmShift θ v Ω₁ u (θ t ω))| + |f (θ t ω)| := abs_sub _ _
        _ ≤ 2 := by linarith
    nlinarith [abs_nonneg (v (θ t ω))]
  -- Fubini on `P₀ ⊗ Leb|_{(0,1]}`
  have hFi : Integrable (Function.uncurry F) (P₀.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hbi : Integrable (fun p : Ω × ℝ => 2 * ‖v (θ p.2 p.1)‖) (P₀.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have hm : Measurable fun p : Ω × ℝ => 2 * ‖v (θ p.2 p.1)‖ :=
        measurable_const.mul (hv.measurable.comp (measurable_flow_swap hθ)).norm
      refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun t => ((hvθ t).norm.const_mul 2), ?_⟩
      have e : (fun t => ∫ ω, ‖2 * ‖v (θ t ω)‖‖ ∂P₀) = fun _ => 2 * ∫ ω, ‖v ω‖ ∂P₀ := by
        funext t
        simp only [norm_mul, Real.norm_ofNat, norm_norm]
        rw [integral_const_mul]
        congr 1
        conv_rhs => rw [← (hpres t).map_eq]
        rw [integral_map (hpres t).measurable.aemeasurable hv.measurable.norm.aestronglyMeasurable]
      rw [e]
      exact integrable_const _
    exact hbi.mono' hFm.aestronglyMeasurable (ae_of_all _ fun p => hFbound p.1 p.2)
  have hswap := integral_integral_swap hFi
  -- each time slice has the same mean
  have hslice : ∀ t, ∫ ω, F ω t ∂P₀ = ∫ ω, v ω * (f (palmShift θ v Ω₁ u ω) - f ω) ∂P₀ := fun t => by
    simp only [hF_def]
    conv_rhs => rw [← (hpres t).map_eq]
    rw [integral_map (f := fun ω => v ω * (f (palmShift θ v Ω₁ u ω) - f ω)) (hpres t).measurable.aemeasurable
      (hv.measurable.mul ((hf.comp hΨ).sub hf)).aestronglyMeasurable]
  -- the pathwise identity, integrated
  have hpath : ∫ ω, (G (θ 1 ω) - G ω) ∂P₀ = ∫ ω, (∫ t in Ioc (0 : ℝ) 1, F ω t) ∂P₀ := by
    refine integral_congr_ae ?_
    filter_upwards [hΩ₁] with ω hω
    simp only [hG_def, hF_def]
    rw [palm_pathwise hθ hv hf hfb hω u, intervalIntegral.integral_of_le zero_le_one]
  rw [hG0, hswap] at hpath
  simp_rw [hslice] at hpath
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, smul_eq_mul, one_mul] at hpath
  have hi1 : Integrable (fun ω => v ω * f (palmShift θ v Ω₁ u ω)) P₀ :=
    hint.norm.mono' (hv.measurable.mul (hf.comp hΨ)).aestronglyMeasurable (ae_of_all _ fun ω => by
      simp only [norm_mul, Real.norm_eq_abs]
      have := hfb (palmShift θ v Ω₁ u ω)
      nlinarith [abs_nonneg (v ω), abs_nonneg (f (palmShift θ v Ω₁ u ω))])
  have hi2 : Integrable (fun ω => v ω * f ω) P₀ :=
    hint.norm.mono' (hv.measurable.mul hf).aestronglyMeasurable (ae_of_all _ fun ω => by
      simp only [norm_mul, Real.norm_eq_abs]
      have := hfb ω
      nlinarith [abs_nonneg (v ω), abs_nonneg (f ω)])
  have e : (fun ω => v ω * (f (palmShift θ v Ω₁ u ω) - f ω)) =
      fun ω => v ω * f (palmShift θ v Ω₁ u ω) - v ω * f ω := funext fun ω => mul_sub _ _ _
  rw [e, integral_sub hi1 hi2] at hpath
  linarith

/-- **Lemma B2.1 (b)**: `P_* ∘ Ψ_u⁻¹ = P_*` for every `u ∈ ℝ`. -/
theorem map_palmShift_palmMeasure (hθ : IsFlowOn θ Ω₁) (hv : IsPalmClock θ Ω₁ v) (hΩ₁ : ∀ᵐ ω ∂P₀, ω ∈ Ω₁)
    (hpres : ∀ s, MeasurePreserving (θ s) P₀ P₀) (hint : Integrable v P₀) (u : ℝ) :
    (palmMeasure P₀ v).map (palmShift θ v Ω₁ u) = palmMeasure P₀ v := by
  have hΨ := measurable_palmShift hθ hv u
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hΨ hA, palmMeasure_apply hθ hv hΩ₁ hint (hΨ hA), palmMeasure_apply hθ hv hΩ₁ hint hA]
  congr 2
  have key := integral_mul_comp_palmShift hθ hv hΩ₁ hpres hint (f := A.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hA) (fun ω => by
      by_cases h : ω ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]) u
  calc ∫ ω in palmShift θ v Ω₁ u ⁻¹' A, v ω ∂P₀
      = ∫ ω, v ω * A.indicator (fun _ => (1 : ℝ)) (palmShift θ v Ω₁ u ω) ∂P₀ := by
        rw [← integral_indicator (hΨ hA)]
        congr 1
        funext ω
        by_cases h : palmShift θ v Ω₁ u ω ∈ A
        · rw [Set.indicator_of_mem (show ω ∈ palmShift θ v Ω₁ u ⁻¹' A from h), Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem (show ω ∉ palmShift θ v Ω₁ u ⁻¹' A from h), Set.indicator_of_notMem h,
            mul_zero]
    _ = ∫ ω, v ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P₀ := key
    _ = ∫ ω in A, v ω ∂P₀ := by
        rw [← integral_indicator hA]
        congr 1
        funext ω
        by_cases h : ω ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

end Invariance

end ConformalDimension.Radial
