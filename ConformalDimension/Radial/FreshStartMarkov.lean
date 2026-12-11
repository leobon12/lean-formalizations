import ConformalDimension.Radial.Stationary
import LBMHigherDim.DMS.RealWiener

/-!
# Fresh start (blueprint B, §B3): the drifted Brownian motion, its filtration and the simple Markov property

Setting of blueprint B §B3: `V ~ driftBMLaw a 0` (Brownian motion with drift `a` started at `0`) on `C([0,∞), ℝ)`, with
the natural filtration `realFilt` of the canonical path (LBMHigherDim). This file provides:

* `measurable_realFilt_of_eval`: a path-valued map is `realFilt s`-measurable as soon as its coordinates up to time `s`
  are; `stopAt s` (the path stopped at `s`) is `realFilt s`-measurable; a Borel functional that only depends on the path
  up to time `s` is `realFilt s`-measurable (`measurable_realFilt_of_stopAt`);
* `driftPath` is adapted (`measurable_driftPath_realFilt`) and commutes with `realShift` (`realShift_driftPath`);
* **the simple Markov property of the drifted Brownian motion at deterministic times**
  (`lintegral_mul_realShift_driftBMLaw`): `E[h · F(V_{s+·} − V_s)] = E[h] · E[F]` for `h` `realFilt s`-measurable;
* Gaussian moments `E e^{μ V_t} = e^{(μ a + μ²/2) t}` (`lintegral_exp_driftBMLaw`) and `V_0 = 0` a.s.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-! ### Measurability with respect to the natural filtration -/

/-- A path-valued map is `realFilt s`-measurable when its coordinates up to time `s` are measurable. -/
theorem measurable_realFilt_of_eval {Z : Type*} {m : MeasurableSpace Z} {f : Z → C(ℝ≥0, ℝ)} {s : ℝ≥0}
    (h : ∀ r ≤ s, Measurable[m] fun z => f z r) : Measurable[m, realFilt s] f := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (⨆ j ≤ s, MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w j) inferInstance) ≤ m
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hj => ?_
  rw [MeasurableSpace.comap_comp]
  exact (h j hj).comap_le

/-- The path stopped at time `s`: `r ↦ w (min r s)`. -/
def stopAt (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun r => w (min r s), by fun_prop⟩

@[simp] theorem stopAt_apply (s r : ℝ≥0) (w : C(ℝ≥0, ℝ)) : stopAt s w r = w (min r s) := rfl

theorem stopAt_apply_of_le {s r : ℝ≥0} (h : r ≤ s) (w : C(ℝ≥0, ℝ)) : stopAt s w r = w r := by
  rw [stopAt_apply, min_eq_left h]

/-- The stopped path is `realFilt s`-measurable (for the Borel σ-algebra on the target). -/
theorem measurable_stopAt (s : ℝ≥0) : Measurable[realFilt s] (stopAt s) :=
  @ContinuousMap.measurable_iff_eval ℝ≥0 ℝ _ _ _ _ _ _ _ _ C(ℝ≥0, ℝ) (realFilt s) (stopAt s) |>.2
    fun r => measurable_eval_realFilt (min_le_right r s)

/-- A Borel functional that only depends on the path up to time `s` is `realFilt s`-measurable. -/
theorem measurable_realFilt_of_stopAt {β : Type*} [MeasurableSpace β] {F : C(ℝ≥0, ℝ) → β} (hF : Measurable F)
    {s : ℝ≥0} (hs : ∀ w, F (stopAt s w) = F w) : Measurable[realFilt s] F := by
  have h := hF.comp (measurable_stopAt s)
  have e : F ∘ stopAt s = F := funext hs
  rwa [e] at h

/-- Real-valued version of `measurable_eval_realFilt`, for the `ℝ`-indexed coordinate `w (r.toNNReal)`. -/
theorem measurable_eval_toNNReal_realFilt {s : ℝ≥0} {r : ℝ} (hr : r ≤ s) :
    Measurable[realFilt s] fun w : C(ℝ≥0, ℝ) => w r.toNNReal :=
  measurable_eval_realFilt (Real.toNNReal_le_iff_le_coe.2 hr)

/-! ### The drift map -/

theorem measurable_driftPath (a x : ℝ) : Measurable (driftPath a x) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (measurable_const.add (continuous_eval_const t).measurable).add measurable_const

@[simp] theorem driftPath_apply' (a x : ℝ) (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) : driftPath a x w t = x + w t + a * t := rfl

/-- The drift map is adapted. -/
theorem measurable_driftPath_realFilt (a x : ℝ) (s : ℝ≥0) : Measurable[realFilt s, realFilt s] (driftPath a x) :=
  measurable_realFilt_of_eval fun _ hr =>
    (measurable_const.add (measurable_eval_realFilt hr)).add measurable_const

/-- `realShift` commutes with adding the drift (from `0`). -/
theorem realShift_driftPath (a : ℝ) (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    realShift s (driftPath a 0 w) = driftPath a 0 (realShift s w) := by
  ext r
  simp only [realShift_apply, driftPath_apply', NNReal.coe_add]
  ring

theorem measurable_realShift (s : ℝ≥0) : Measurable (realShift s) :=
  measurable_realShift_uncurry.comp (measurable_const.prodMk measurable_id)

/-! ### The simple Markov property of the drifted Brownian motion -/

/-- **Simple Markov property at a deterministic time** (blueprint B, proof of Lemma B3.1(a)): for `h`
`realFilt s`-measurable and `F` measurable, `E[h(V) F(V_{s+·} − V_s)] = E[h(V)] E[F(V)]` under `driftBMLaw a 0`. From
LBMHigherDim's strong Markov property `realWiener_map_hist_shift` at the constant stopping time `s`. -/
theorem lintegral_mul_realShift_driftBMLaw (a : ℝ) {s : ℝ≥0} {h : C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hh : Measurable[realFilt s] h) {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, h V * F (realShift s V) ∂(driftBMLaw a 0) =
      (∫⁻ V, h V ∂(driftBMLaw a 0)) * ∫⁻ V, F V ∂(driftBMLaw a 0) := by
  set W := BouRabeeGwynne.realWienerLaw
  set D := driftPath a 0
  have hD : Measurable D := measurable_driftPath a 0
  have hhm : Measurable h := hh.mono (realFilt.le s) le_rfl
  have hsh := measurable_realShift s
  rw [driftBMLaw, lintegral_map (f := fun V => h V * F (realShift s V)) (hhm.mul (hF.comp hsh)) hD,
    lintegral_map hhm hD, lintegral_map hF hD]
  simp only [D, realShift_driftPath]
  have hτ : IsStoppingTime realFilt (fun _ : C(ℝ≥0, ℝ) => ((s : ℝ≥0) : ℝ≥0∞)) := isStoppingTime_const realFilt s
  have hhist : Measurable[hτ.measurableSpace] (fun w => h (driftPath a 0 w)) := by
    have e : hτ.measurableSpace = realFilt s := IsStoppingTime.measurableSpace_const realFilt s
    rw [e]
    exact hh.comp (measurable_driftPath_realFilt a 0 s)
  have key := realWiener_map_hist_shift hτ hhist
  have huniv : {w : C(ℝ≥0, ℝ) | ((s : ℝ≥0) : ℝ≥0∞) < ⊤} = univ := by ext; simp
  simp only [huniv, Measure.restrict_univ, ENNReal.toNNReal_coe] at key
  have hFD : Measurable fun v => F (driftPath a 0 v) := hF.comp hD
  have hpair : Measurable fun w => (h (driftPath a 0 w), realShift s w) := (hhm.comp hD).prodMk hsh
  have hG : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => p.1 * F (driftPath a 0 p.2) :=
    measurable_fst.mul (hFD.comp measurable_snd)
  calc ∫⁻ w, h (driftPath a 0 w) * F (driftPath a 0 (realShift s w)) ∂W
      = ∫⁻ p, p.1 * F (driftPath a 0 p.2) ∂(W.map fun w => (h (driftPath a 0 w), realShift s w)) := by
        rw [lintegral_map hG hpair]
    _ = ∫⁻ p, p.1 * F (driftPath a 0 p.2) ∂((W.map fun w => h (driftPath a 0 w)).prod W) := by rw [key]
    _ = ∫⁻ x, ∫⁻ v, x * F (driftPath a 0 v) ∂W ∂(W.map fun w => h (driftPath a 0 w)) :=
        lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ x, x * ∫⁻ v, F (driftPath a 0 v) ∂W ∂(W.map fun w => h (driftPath a 0 w)) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ hFD]
    _ = (∫⁻ x, x ∂(W.map fun w => h (driftPath a 0 w))) * ∫⁻ v, F (driftPath a 0 v) ∂W :=
        lintegral_mul_const _ measurable_id
    _ = (∫⁻ w, h (driftPath a 0 w) ∂W) * ∫⁻ v, F (driftPath a 0 v) ∂W := by
        rw [lintegral_map (f := fun x : ℝ≥0∞ => x) (g := fun w => h (driftPath a 0 w)) measurable_id
          (hhm.comp hD)]

/-- Set form of the simple Markov property. -/
theorem setLIntegral_realShift_driftBMLaw (a : ℝ) {s : ℝ≥0} {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[realFilt s] A)
    {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V in A, F (realShift s V) ∂(driftBMLaw a 0) = driftBMLaw a 0 A * ∫⁻ V, F V ∂(driftBMLaw a 0) := by
  have hAm : MeasurableSet A := realFilt.le s _ hA
  have h1 : Measurable[realFilt s] (A.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hA
  have h := lintegral_mul_realShift_driftBMLaw a h1 hF
  rw [lintegral_indicator_const hAm, one_mul] at h
  rw [← h, ← lintegral_indicator hAm]
  refine lintegral_congr fun V => ?_
  by_cases hV : V ∈ A <;> simp [hV]

/-! ### Gaussian moments and the starting point -/

/-- Under the Wiener law, `w_t ~ N(0, t)`. -/
theorem hasLaw_eval_realWienerLaw (t : ℝ≥0) :
    HasLaw (fun w : C(ℝ≥0, ℝ) => w t) (gaussianReal 0 t) BouRabeeGwynne.realWienerLaw :=
  BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal.hasLaw_eval t

/-- `E e^{μ w_t} = e^{μ² t/2}` under the Wiener law. -/
theorem lintegral_exp_realWienerLaw (μ : ℝ) (t : ℝ≥0) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (μ * w t)) ∂BouRabeeGwynne.realWienerLaw =
      ENNReal.ofReal (Real.exp (μ ^ 2 * t / 2)) := by
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => w t := (continuous_eval_const t).measurable
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (μ * x)) := by fun_prop
  rw [← lintegral_map hg hev, (hasLaw_eval_realWienerLaw t).map_eq,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal μ)
      (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := t)) μ
  rw [mgf] at h
  simp only [id, zero_mul, zero_add] at h
  rw [h]
  ring_nf

/-- `E e^{μ V_t} = e^{(μ a + μ²/2) t}` under `driftBMLaw a 0`. -/
theorem lintegral_exp_driftBMLaw (a μ : ℝ) (t : ℝ≥0) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V t)) ∂(driftBMLaw a 0) =
      ENNReal.ofReal (Real.exp ((μ * a + μ ^ 2 / 2) * t)) := by
  have hg : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (μ * V t)) := by
    have : Measurable fun V : C(ℝ≥0, ℝ) => V t := (continuous_eval_const t).measurable
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul this))
  rw [driftBMLaw, lintegral_map hg (measurable_driftPath a 0)]
  have e : ∀ w : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (μ * driftPath a 0 w t)) =
      ENNReal.ofReal (Real.exp (μ * a * t)) * ENNReal.ofReal (Real.exp (μ * w t)) := fun w => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, driftPath_apply']
    ring_nf
  simp_rw [e]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_realWienerLaw, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  ring_nf

/-- `V_0 = 0` almost surely under `driftBMLaw a 0`. -/
theorem ae_driftBMLaw_zero (a : ℝ) : ∀ᵐ V ∂(driftBMLaw a 0), V 0 = 0 := by
  rw [driftBMLaw, ae_map_iff (measurable_driftPath a 0).aemeasurable
    (measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const)]
  filter_upwards [ae_realWiener_zero] with w hw
  simp [hw]

/-- Joint measurability of the evaluation `(V, s) ↦ V s`. -/
theorem measurable_eval_uncurry : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 :=
  continuous_eval.measurable

/-- Joint measurability of the evaluation `(V, s) ↦ V s.toNNReal` (real time). -/
theorem measurable_eval_toNNReal_uncurry : Measurable fun p : C(ℝ≥0, ℝ) × ℝ => p.1 p.2.toNNReal :=
  measurable_eval_uncurry.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

end ConformalDimension.Radial
