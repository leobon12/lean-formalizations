import GMCTilings.Field.Moments
import GMCTilings.Field.TwoSidedBMGrowth
import GMCTilings.Cone.Dilation
import LBMHigherDim.Frozen.DriftBMLaw
import LBMHigherDim.DMS.RealWiener
import HigherDimLQGMetric.Field.Affine

/-!
# The Brownian environment (blueprint B, §B1: Definition B1.1 and Lemma B1.2)

The environment space `Ω = C(ℝ, ℝ) × 𝔇 × 𝕋` (`envSpace d`; `𝔇 = DistRd d`, `𝕋 = UnitAddCircle = ℝ/ℤ`), the law
`P₀ = μ_W ⊗ μ_G ⊗ Haar` (`envLaw₀ d a μG`), with `μ_W` the law of `(B_t + a t)_{t ∈ ℝ}`, `B` a two-sided Brownian motion
(`wienerDriftLaw a`), and the flow `θ_s(w, g, ϑ) = (w(s + ·) − w(s), g(e^s ·), ϑ − s)` (`envFlow s`).

The residual-field law `μ_G` is a parameter: any probability law on `𝔇` that is invariant under the dilations
`g ↦ g(e^s ·)` (`IsDilationInvariant μG`), so that this file does not depend on the field packets.

Lemma B1.2:
* (a) `measurable_envFlow` (joint measurability in `(s, ω)`), `envFlow_add`, `envFlow_zero` (flow property, everywhere);
* (b) `measurePreserving_envFlow`: `P₀` is `θ_s`-invariant for every `s`;
* (c) `map_fwd_past_envLaw₀`: under `P₀` the forward path `w|_{[0,∞)}` has the law `driftBMLaw a 0` of a Brownian motion
  with drift `a` started at `0`, and it is independent of `𝔉₀ = σ(w|_{(-∞,0]}, g, ϑ)` (`pastMap`; `indepFun_fwd_past`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric GMCTilings

/-! ### The phase circle -/

/-- The Haar probability measure on the phase circle `𝕋 = ℝ/ℤ`. -/
noncomputable def circleLaw : Measure UnitAddCircle := volume

instance : IsProbabilityMeasure circleLaw := ⟨UnitAddCircle.measure_univ⟩

/-- The rotation `ϑ ↦ ϑ − s` preserves the Haar measure of the circle. -/
theorem measurePreserving_circle_sub (s : ℝ) :
    MeasurePreserving (fun ϑ : UnitAddCircle => ϑ - (s : UnitAddCircle)) circleLaw circleLaw :=
  measurePreserving_sub_right volume (s : UnitAddCircle)

/-! ### The environment space and the drifted two-sided Wiener law -/

/-- The environment space `Ω = C(ℝ, ℝ) × 𝔇 × 𝕋` (blueprint Definition B1.1), `ω = (w, g, ϑ)`. -/
abbrev envSpace (d : ℕ) : Type := C(ℝ, ℝ) × DistRd d × UnitAddCircle

/-- Adding the drift: `w ↦ (t ↦ w t + a t)`. -/
def driftAdd (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => w t + a * t, by fun_prop⟩

@[simp] theorem driftAdd_apply (a : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) : driftAdd a w t = w t + a * t := rfl

theorem continuous_driftAdd (a : ℝ) : Continuous (driftAdd a) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 + a * p.2
  fun_prop

theorem measurable_driftAdd (a : ℝ) : Measurable (driftAdd a) := (continuous_driftAdd a).measurable

theorem driftAdd_driftAdd (a b : ℝ) (w : C(ℝ, ℝ)) : driftAdd a (driftAdd b w) = driftAdd (b + a) w := by
  ext t; simp only [driftAdd_apply]; ring

theorem driftAdd_neg_driftAdd (a : ℝ) (w : C(ℝ, ℝ)) : driftAdd (-a) (driftAdd a w) = w := by
  ext t; simp only [driftAdd_apply]; ring

/-- The recentred shift commutes with adding a linear drift. -/
theorem pathShift_driftAdd (a s : ℝ) (w : C(ℝ, ℝ)) :
    pathShift s (driftAdd a w) = driftAdd a (pathShift s w) := by
  ext u
  show (w (s + u) + a * (s + u)) - (w s + a * s) = (w (s + u) - w s) + a * u
  ring

@[simp] theorem pathShift_apply' (s u : ℝ) (w : C(ℝ, ℝ)) : pathShift s w u = w (s + u) - w s := rfl

/-- `μ_W`: the law of `(B_t + a t)_{t ∈ ℝ}`, `B` a standard two-sided Brownian motion. -/
noncomputable def wienerDriftLaw (a : ℝ) : Measure C(ℝ, ℝ) := twoSidedWienerLaw.map (driftAdd a)

instance (a : ℝ) : IsProbabilityMeasure (wienerDriftLaw a) := by
  unfold wienerDriftLaw; infer_instance

/-- The two-sided Wiener law is invariant under the recentred shifts. -/
theorem map_pathShift_twoSidedWienerLaw (s : ℝ) : twoSidedWienerLaw.map (pathShift s) = twoSidedWienerLaw := by
  have h := (isBMPath_id.pathShift s).map_eq isBMPath_id
  simpa using h

/-- The drifted two-sided Wiener law is invariant under the recentred shifts (Lemma B1.2(b), path factor). -/
theorem map_pathShift_wienerDriftLaw (a s : ℝ) : (wienerDriftLaw a).map (pathShift s) = wienerDriftLaw a := by
  rw [wienerDriftLaw, Measure.map_map (Cone.measurable_pathShift s) (measurable_driftAdd a)]
  have e : pathShift s ∘ driftAdd a = driftAdd a ∘ pathShift s := funext fun w => pathShift_driftAdd a s w
  rw [e, ← Measure.map_map (measurable_driftAdd a) (Cone.measurable_pathShift s), map_pathShift_twoSidedWienerLaw]

/-! ### Dilations of distributions -/

/-- The dilation `g ↦ g(e^s ·)`, `⟨g(e^s ·), φ⟩ = e^{-ds} ⟨g, φ(e^{-s} ·)⟩`. -/
noncomputable def distDilate {d : ℕ} (s : ℝ) (g : DistRd d) : DistRd d := affineComp (Real.exp s) 0 g

theorem distDilate_apply {d : ℕ} (s : ℝ) (g : DistRd d) (φ : TestRd d) :
    distDilate s g φ = (Real.exp s ^ d)⁻¹ * g (testAffinePull (Real.exp s) 0 φ) := rfl

theorem distDilate_distDilate {d : ℕ} (s t : ℝ) (g : DistRd d) :
    distDilate s (distDilate t g) = distDilate (s + t) g := by
  rw [distDilate, distDilate, affineComp_affineComp, smul_zero, add_zero, ← Real.exp_add, add_comm t s,
    distDilate]

@[simp] theorem distDilate_zero {d : ℕ} (g : DistRd d) : distDilate 0 g = g := by
  rw [distDilate, Real.exp_zero, affineComp_one_zero]

/-- `(s, g) ↦ g(e^s ·)` is jointly measurable. -/
theorem measurable_distDilate_uncurry {d : ℕ} :
    Measurable fun p : ℝ × DistRd d => distDilate p.1 p.2 := by
  have hm : Measurable fun p : ℝ × DistRd d => ((⟨Real.exp p.1, Real.exp_pos p.1⟩ : Ioi (0 : ℝ)), p.2) :=
    ((Real.measurable_exp.comp measurable_fst).subtype_mk).prodMk measurable_snd
  exact Cone.measurable_affineComp_uncurry.comp hm

theorem measurable_distDilate {d : ℕ} (s : ℝ) : Measurable (distDilate (d := d) s) :=
  measurable_distDilate_uncurry.comp (measurable_const.prodMk measurable_id)

/-- `μ_G` is invariant under the dilations `g ↦ g(e^s ·)` (the hypothesis on the residual-field law). -/
def IsDilationInvariant {d : ℕ} (μG : Measure (DistRd d)) : Prop :=
  ∀ s : ℝ, μG.map (distDilate s) = μG

/-! ### The law `P₀` and the flow `θ` -/

/-- `P₀ = μ_W ⊗ μ_G ⊗ Haar_𝕋` (blueprint Definition B1.1), for an arbitrary law `μG` of the residual field. -/
noncomputable def envLaw₀ (d : ℕ) (a : ℝ) (μG : Measure (DistRd d)) : Measure (envSpace d) :=
  (wienerDriftLaw a).prod (μG.prod circleLaw)

instance (d : ℕ) (a : ℝ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    IsProbabilityMeasure (envLaw₀ d a μG) := by
  unfold envLaw₀; infer_instance

/-- The flow `θ_s(w, g, ϑ) = (w(s + ·) − w(s), g(e^s ·), ϑ − s)`. -/
noncomputable def envFlow {d : ℕ} (s : ℝ) (ω : envSpace d) : envSpace d :=
  (pathShift s ω.1, distDilate s ω.2.1, ω.2.2 - (s : UnitAddCircle))

@[simp] theorem envFlow_fst {d : ℕ} (s : ℝ) (ω : envSpace d) : (envFlow s ω).1 = pathShift s ω.1 := rfl

@[simp] theorem envFlow_snd_fst {d : ℕ} (s : ℝ) (ω : envSpace d) : (envFlow s ω).2.1 = distDilate s ω.2.1 := rfl

@[simp] theorem envFlow_snd_snd {d : ℕ} (s : ℝ) (ω : envSpace d) :
    (envFlow s ω).2.2 = ω.2.2 - (s : UnitAddCircle) := rfl

theorem envFlow_fst_apply {d : ℕ} (s u : ℝ) (ω : envSpace d) : (envFlow s ω).1 u = ω.1 (s + u) - ω.1 s := rfl

/-- **Lemma B1.2(a)**, flow property: `θ_{s+t} = θ_s ∘ θ_t` (everywhere). -/
theorem envFlow_add {d : ℕ} (s t : ℝ) (ω : envSpace d) : envFlow (s + t) ω = envFlow s (envFlow t ω) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext u
    simp only [envFlow_fst, pathShift_apply']
    rw [show t + (s + u) = s + t + u by ring, show t + s = s + t by ring]
    ring
  · simp only [envFlow_snd_fst, distDilate_distDilate]
  · simp only [envFlow_snd_snd, AddCircle.coe_add]
    abel

/-- `θ_0 ω = ω` when `w(0) = 0` (in general `θ_0` recentres the path). -/
theorem envFlow_zero {d : ℕ} {ω : envSpace d} (h0 : ω.1 0 = 0) : envFlow 0 ω = ω := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext u; simp [pathShift_apply', h0]
  · simp
  · simp

/-- **Lemma B1.2(a)**, measurability: `(s, ω) ↦ θ_s ω` is jointly measurable. -/
theorem measurable_envFlow {d : ℕ} : Measurable fun p : ℝ × envSpace d => envFlow p.1 p.2 := by
  refine (Cone.measurable_pathShift_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_distDilate_uncurry.comp (measurable_fst.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk ?_)
  have hc : Continuous fun p : ℝ × UnitAddCircle => p.2 - (p.1 : UnitAddCircle) := by fun_prop
  exact hc.measurable.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))

theorem measurable_envFlow_const {d : ℕ} (s : ℝ) : Measurable (envFlow (d := d) s) :=
  measurable_envFlow.comp (measurable_const.prodMk measurable_id)

/-- **Lemma B1.2(b)**: `P₀` is `θ_s`-invariant for every `s`. -/
theorem map_envFlow_envLaw₀ {d : ℕ} {a : ℝ} {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]
    (hG : IsDilationInvariant μG) (s : ℝ) : (envLaw₀ d a μG).map (envFlow s) = envLaw₀ d a μG := by
  have e : envFlow (d := d) s = Prod.map (pathShift s)
      (Prod.map (distDilate s) fun ϑ : UnitAddCircle => ϑ - (s : UnitAddCircle)) := rfl
  rw [envLaw₀, e, ← Measure.map_prod_map _ _ (Cone.measurable_pathShift s)
      ((measurable_distDilate s).prodMap (measurePreserving_circle_sub s).measurable),
    ← Measure.map_prod_map _ _ (measurable_distDilate s) (measurePreserving_circle_sub s).measurable,
    map_pathShift_wienerDriftLaw, hG s, (measurePreserving_circle_sub s).map_eq]

theorem measurePreserving_envFlow {d : ℕ} {a : ℝ} {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]
    (hG : IsDilationInvariant μG) (s : ℝ) :
    MeasurePreserving (envFlow s) (envLaw₀ d a μG) (envLaw₀ d a μG) :=
  ⟨measurable_envFlow_const s, map_envFlow_envLaw₀ hG s⟩

/-! ### The forward path and the past σ-algebra (Lemma B1.2(c)) -/

instance (a x : ℝ) : IsProbabilityMeasure (LBMHigherDim.driftBMLaw a x) := by
  unfold LBMHigherDim.driftBMLaw; infer_instance

/-- The forward path `w|_{[0,∞)}` as an element of `C([0,∞), ℝ)`. -/
def fwdPath (w : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t => w t, by fun_prop⟩

@[simp] theorem fwdPath_apply (w : C(ℝ, ℝ)) (t : ℝ≥0) : fwdPath w t = w t := rfl

theorem measurable_fwdPath : Measurable fwdPath :=
  ContinuousMap.measurable_iff_eval.2 fun t => (continuous_eval_const (t : ℝ)).measurable

/-- The path stopped at time `0`: `t ↦ w(min t 0)`; it carries exactly the information of `w|_{(-∞,0]}`. -/
def pastStop (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => w (min t 0), by fun_prop⟩

@[simp] theorem pastStop_apply (w : C(ℝ, ℝ)) (t : ℝ) : pastStop w t = w (min t 0) := rfl

theorem pastStop_apply_of_nonpos (w : C(ℝ, ℝ)) {t : ℝ} (ht : t ≤ 0) : pastStop w t = w t := by
  rw [pastStop_apply, min_eq_left ht]

theorem measurable_pastStop : Measurable pastStop :=
  ContinuousMap.measurable_iff_eval.2 fun t => (continuous_eval_const (min t 0)).measurable

/-- The past data `(w|_{(-∞,0]}, g, ϑ)`; `𝔉₀ = σ(pastMap)` (`pastSigma`). -/
def pastMap {d : ℕ} (ω : envSpace d) : envSpace d := (pastStop ω.1, ω.2)

theorem measurable_pastMap {d : ℕ} : Measurable (pastMap (d := d)) :=
  (measurable_pastStop.comp measurable_fst).prodMk measurable_snd

/-- The past σ-algebra `𝔉₀ = σ(w|_{(-∞,0]}, g, ϑ)`. -/
@[instance_reducible] noncomputable def pastSigma (d : ℕ) : MeasurableSpace (envSpace d) :=
  MeasurableSpace.comap (pastMap (d := d)) inferInstance

theorem pastSigma_le (d : ℕ) : pastSigma d ≤ (inferInstance : MeasurableSpace (envSpace d)) :=
  measurable_pastMap.comap_le

/-- The forward Wiener path `w₁ ↦ (t ↦ w₁ t − w₁ 0 + a t)` (the forward part of `driftAdd a ∘ twoSidedPath`). -/
private def fwdOf (a : ℝ) (w₁ : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t => w₁ t - w₁ 0 + a * t, by fun_prop⟩

private theorem measurable_fwdOf (a : ℝ) : Measurable (fwdOf a) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (((continuous_eval_const t).measurable.sub (continuous_eval_const 0).measurable).add measurable_const)

/-- The stopped past of `driftAdd a (twoSidedPath (w₁, w₂))`, a function of `w₂` only. -/
private def pastOf (a : ℝ) (w₂ : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => w₂ (-min t 0).toNNReal - w₂ 0 + a * min t 0, by fun_prop⟩

private theorem measurable_pastOf (a : ℝ) : Measurable (pastOf a) :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    (((continuous_eval_const _).measurable.sub (continuous_eval_const 0).measurable).add measurable_const)

private theorem fwdPath_driftAdd_twoSidedPath (a : ℝ) (w₁ w₂ : C(ℝ≥0, ℝ)) :
    fwdPath (driftAdd a (twoSidedPath (w₁, w₂))) = fwdOf a w₁ := by
  ext t
  simp only [fwdPath_apply, driftAdd_apply, twoSidedPath_apply, fwdOf]
  have h1 : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  have h2 : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (by simp)
  rw [h1, h2, sub_self, add_zero]
  rfl

private theorem pastStop_driftAdd_twoSidedPath (a : ℝ) (w₁ w₂ : C(ℝ≥0, ℝ)) :
    pastStop (driftAdd a (twoSidedPath (w₁, w₂))) = pastOf a w₂ := by
  ext t
  simp only [pastStop_apply, driftAdd_apply, twoSidedPath_apply, pastOf]
  have h1 : (min t 0).toNNReal = 0 := Real.toNNReal_of_nonpos (min_le_right _ _)
  rw [h1, sub_self, zero_add]
  rfl

private theorem fwdOf_ae_eq (a : ℝ) : fwdOf a =ᵐ[BouRabeeGwynne.realWienerLaw] LBMHigherDim.driftPath a 0 := by
  filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw
  ext t
  simp only [fwdOf, hw, LBMHigherDim.driftPath]
  show w t - 0 + a * t = 0 + w t + a * t
  ring

/-- **Lemma B1.2(c)**: under `P₀` the joint law of the forward path `w|_{[0,∞)}` and the past data is the product of
`driftBMLaw a 0` (Brownian motion with drift `a` from `0`) and the law of the past data. -/
theorem map_fwd_past_envLaw₀ {d : ℕ} (a : ℝ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    (envLaw₀ d a μG).map (fun ω => (fwdPath ω.1, pastMap ω)) =
      (LBMHigherDim.driftBMLaw a 0).prod ((envLaw₀ d a μG).map pastMap) := by
  set W := BouRabeeGwynne.realWienerLaw
  set ν := μG.prod circleLaw
  set φ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ, ℝ) := driftAdd a ∘ twoSidedPath
  have hφ : Measurable φ := (measurable_driftAdd a).comp measurable_twoSidedPath
  -- `P₀` as an image of the triple product
  have hP : envLaw₀ d a μG = (((W.prod W).prod ν).map (Prod.map φ id)) := by
    rw [envLaw₀, wienerDriftLaw, twoSidedWienerLaw, Measure.map_map (measurable_driftAdd a)
      measurable_twoSidedPath, ← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id]
  have hT : ((W.prod W).prod ν) = (W.prod (W.prod ν)).map MeasurableEquiv.prodAssoc.symm := by
    rw [← Measure.prodAssoc_prod (μ := W) (ν := W) (τ := ν), Measure.map_map
      MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hpast : (envLaw₀ d a μG).map pastMap = (W.prod ν).map (Prod.map (pastOf a) id) := by
    rw [hP, hT, Measure.map_map (hφ.prodMap measurable_id) MeasurableEquiv.prodAssoc.symm.measurable,
      Measure.map_map measurable_pastMap ((hφ.prodMap measurable_id).comp
        MeasurableEquiv.prodAssoc.symm.measurable)]
    have e : pastMap (d := d) ∘ Prod.map φ id ∘ MeasurableEquiv.prodAssoc.symm =
        Prod.map (pastOf a) id ∘ Prod.snd := by
      funext p
      rcases p with ⟨w₁, w₂, y⟩
      show ((pastStop (driftAdd a (twoSidedPath (w₁, w₂))), y) : envSpace d) = (pastOf a w₂, y)
      rw [pastStop_driftAdd_twoSidedPath]
    rw [e, ← Measure.map_map (measurable_pastOf a |>.prodMap measurable_id) measurable_snd,
      Measure.map_snd_prod]
    simp
  rw [hpast, hP, hT, Measure.map_map (hφ.prodMap measurable_id) MeasurableEquiv.prodAssoc.symm.measurable,
    Measure.map_map hΞ ((hφ.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable)]
  have e : (fun ω : envSpace d => (fwdPath ω.1, pastMap ω)) ∘ Prod.map φ id ∘ MeasurableEquiv.prodAssoc.symm =
      Prod.map (fwdOf a) (Prod.map (pastOf a) id) := by
    funext p
    rcases p with ⟨w₁, w₂, y⟩
    show (fwdPath (driftAdd a (twoSidedPath (w₁, w₂))),
      ((pastStop (driftAdd a (twoSidedPath (w₁, w₂))), y) : envSpace d)) = (fwdOf a w₁, (pastOf a w₂, y))
    rw [fwdPath_driftAdd_twoSidedPath, pastStop_driftAdd_twoSidedPath]
  rw [e, ← Measure.map_prod_map _ _ (measurable_fwdOf a) ((measurable_pastOf a).prodMap measurable_id),
    Measure.map_congr (fwdOf_ae_eq a)]
  rfl

/-- The forward path has the law `driftBMLaw a 0` under `P₀`. -/
theorem map_fwdPath_envLaw₀ {d : ℕ} (a : ℝ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    (envLaw₀ d a μG).map (fun ω => fwdPath ω.1) = LBMHigherDim.driftBMLaw a 0 := by
  have h := congrArg (Measure.map Prod.fst) (map_fwd_past_envLaw₀ a μG)
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  rw [Measure.map_map measurable_fst hΞ, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

/-- **Lemma B1.2(c)**, independence form: the forward path is independent of `𝔉₀` under `P₀`. -/
theorem indepFun_fwd_past {d : ℕ} (a : ℝ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    IndepFun (fun ω : envSpace d => fwdPath ω.1) pastMap (envLaw₀ d a μG) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (f := fun ω : envSpace d => fwdPath ω.1) (g := pastMap)
    (measurable_fwdPath.comp measurable_fst).aemeasurable measurable_pastMap.aemeasurable).2 ?_
  rw [map_fwd_past_envLaw₀, map_fwdPath_envLaw₀]

end ConformalDimension.Radial
