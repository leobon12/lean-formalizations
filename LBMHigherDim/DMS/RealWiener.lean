import LBMHigherDim.Prototype.DMS
import LBMHigherDim.Brownian.StrongMarkov
import LBMHigherDim.Coupling.Invariance
import GMCTilings.Field.TwoSidedBMGrowth

/-!
# The real Wiener law: bridge to `euclideanWienerLaw 1` and the strong Markov property (block DMS)

Blueprint L5B, Lemma L5B.5 (the strong Markov property at stopping times of the natural filtration, for the one-sided
real Wiener law `realWienerLaw` of BouRabeeGwynne). The real Wiener law is the image of the one-dimensional Euclidean Wiener
law under the coordinate map `coordPath`; the strong Markov property is transported from LBM's `wiener_map_hist_shift`
(block BM), which holds for `𝓕⁺`-stopping times of `BrownianPath 1`.

* `realWienerLaw_eq_map`: `realWienerLaw = (euclideanWienerLaw 1).map coordPath`;
* `realFilt`: the natural filtration of the canonical real path;
* `realShift t w = w(t + ·) − w(t)`;
* `realWiener_map_hist_shift`: for a `realFilt`-stopping time `τ` and an `𝓕_τ`-measurable history, the history and the
  increments after `τ` are independent on `{τ < ∞}`, the increments with the Wiener law.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open BouRabeeGwynne

/-! ### The coordinate bridge -/

/-- The coordinate of a one-dimensional Euclidean path. -/
def coordPath (ω : BrownianPath 1) : C(ℝ≥0, ℝ) := ⟨fun t => ω t 0, by fun_prop⟩

@[simp] theorem coordPath_apply (ω : BrownianPath 1) (t : ℝ≥0) : coordPath ω t = ω t 0 := rfl

theorem measurable_coordPath : Measurable coordPath :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (by fun_prop : Continuous fun ω : BrownianPath 1 => ω t 0).measurable

/-- The real Wiener law is the image of the one-dimensional Euclidean Wiener law. -/
theorem realWienerLaw_eq_map : realWienerLaw = (euclideanWienerLaw 1).map coordPath := by
  rw [euclideanWienerLaw, Measure.map_map measurable_coordPath measurable_assembleBrownianPath]
  have e : coordPath ∘ assembleBrownianPath = fun f : Fin 1 → C(ℝ≥0, ℝ) => f 0 := by
    funext f; ext t; rfl
  rw [e, (measurePreserving_eval (fun _ : Fin 1 => realWienerLaw) 0).map_eq]

/-! ### The natural filtration of the real path -/

/-- The natural filtration `σ(w_s : s ≤ t)` of the canonical real path. -/
noncomputable def realFilt : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
  Filtration.natural (fun t (w : C(ℝ≥0, ℝ)) => w t) fun t => (continuous_eval_const t).stronglyMeasurable

theorem measurable_eval_realFilt {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[realFilt t] fun w : C(ℝ≥0, ℝ) => w s := by
  intro A hA
  exact (le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w j) inferInstance) s hst) _
    ⟨A, hA, rfl⟩

/-- `coordPath` is measurable from `𝓕⁰_t` of `BrownianPath 1` to `realFilt t`. -/
theorem measurable_coordPath_filt (t : ℝ≥0) :
    Measurable[brownianNaturalFiltration 1 t, realFilt t] coordPath := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap coordPath (⨆ j ≤ t, MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w j) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hj => ?_
  rw [MeasurableSpace.comap_comp]
  rintro _ ⟨A, hA, rfl⟩
  have hm : Measurable[brownianNaturalFiltration 1 t] fun ω : BrownianPath 1 => ω j := by
    intro B hB
    exact (le_iSup₂ (f := fun i (_ : i ≤ t) => MeasurableSpace.comap (fun ω : BrownianPath 1 => ω i) inferInstance)
      j hj) _ ⟨B, hB, rfl⟩
  have h0 : Measurable fun v : Euc 1 => v 0 := (by fun_prop : Continuous fun v : Euc 1 => v 0).measurable
  exact (h0.comp hm) hA

theorem isStoppingTime_comp_coordPath {τ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hτ : IsStoppingTime realFilt τ) :
    IsStoppingTime (pathFiltPlus 1) (τ ∘ coordPath) := by
  intro t
  have h1 : MeasurableSet[brownianNaturalFiltration 1 t] {ω : BrownianPath 1 | (τ ∘ coordPath) ω ≤ t} :=
    measurable_coordPath_filt t (hτ t)
  rw [pathFiltPlus_apply]
  exact pathSigma_le_pathSigmaPlus 1 t _ (by rw [pathSigma_eq]; exact h1)

theorem measurableSet_comp_coordPath {τ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hτ : IsStoppingTime realFilt τ) {A : Set C(ℝ≥0, ℝ)}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_comp_coordPath hτ).measurableSpace] (coordPath ⁻¹' A) := by
  rw [measurableSet_of_pathFiltPlus]
  refine ⟨measurable_coordPath (hτ.measurableSpace_le _ hA), fun t => ?_⟩
  have h2 : MeasurableSet[realFilt t] (A ∩ {w | τ w ≤ t}) := hA.2 t
  have h3 : MeasurableSet[brownianNaturalFiltration 1 t] (coordPath ⁻¹' (A ∩ {w | τ w ≤ t})) :=
    measurable_coordPath_filt t h2
  rw [← pathSigma_eq] at h3
  exact pathSigma_le_pathSigmaPlus 1 t _ h3

/-! ### The strong Markov property -/

/-- `ϑ⁰_t w = w(t + ·) − w(t)`: the increments after `t`. -/
def realShift (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun s => w (t + s) - w t, by fun_prop⟩

@[simp] theorem realShift_apply (t s : ℝ≥0) (w : C(ℝ≥0, ℝ)) : realShift t w s = w (t + s) - w t := rfl

theorem coordPath_shiftedBrownianPath (t : ℝ≥0) (ω : BrownianPath 1) :
    coordPath (shiftedBrownianPath t ω) = realShift t (coordPath ω) := rfl

theorem measurable_realShift_uncurry : Measurable fun p : ℝ≥0 × C(ℝ≥0, ℝ) => realShift p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have hev : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 := continuous_eval.measurable
  exact (hev.comp (measurable_snd.prodMk (measurable_fst.add measurable_const))).sub
    (hev.comp (measurable_snd.prodMk measurable_fst))

theorem measurable_realShift_toNNReal {τ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hτ : Measurable τ) :
    Measurable fun w => realShift (τ w).toNNReal w :=
  measurable_realShift_uncurry.comp ((ENNReal.measurable_toNNReal.comp hτ).prodMk measurable_id)

/-- **The strong Markov property of the real Wiener law** at a stopping time of the natural filtration (blueprint L5B,
Lemma L5B.5(b)): on `{τ < ∞}`, an `𝓕_τ`-measurable history and the increments after `τ` are independent, the increments with
the Wiener law. -/
theorem realWiener_map_hist_shift {τ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hτ : IsStoppingTime realFilt τ)
    {H : Type*} [MeasurableSpace H] {hist : C(ℝ≥0, ℝ) → H} (hhist : Measurable[hτ.measurableSpace] hist) :
    (realWienerLaw.restrict {w | τ w < ⊤}).map (fun w => (hist w, realShift (τ w).toNNReal w)) =
      ((realWienerLaw.restrict {w | τ w < ⊤}).map hist).prod realWienerLaw := by
  have hτ' := isStoppingTime_comp_coordPath hτ
  have hhist' : Measurable[hτ'.measurableSpace] (hist ∘ coordPath) := fun s hs =>
    measurableSet_comp_coordPath hτ (hhist hs)
  have h := wiener_map_hist_shift hτ' hhist'
  have hmH : Measurable hist := hhist.mono hτ.measurableSpace_le le_rfl
  have hτm : Measurable τ := hτ.measurable'
  have hS : MeasurableSet {w : C(ℝ≥0, ℝ) | τ w < ⊤} := measurableSet_lt hτm measurable_const
  have hF : Measurable fun w => (hist w, realShift (τ w).toNNReal w) :=
    hmH.prodMk (measurable_realShift_toNNReal hτm)
  have hG : Measurable fun ω : BrownianPath 1 =>
      ((hist ∘ coordPath) ω, shiftedBrownianPath ((τ ∘ coordPath) ω).toNNReal ω) :=
    (hmH.comp measurable_coordPath).prodMk (measurable_shift_toNNReal (hτm.comp measurable_coordPath))
  have hP : Measurable (Prod.map (id : H → H) coordPath) := measurable_id.prodMap measurable_coordPath
  rw [realWienerLaw_eq_map, Measure.restrict_map measurable_coordPath hS, Measure.map_map hF measurable_coordPath,
    Measure.map_map hmH measurable_coordPath]
  have e : (fun w => (hist w, realShift (τ w).toNNReal w)) ∘ coordPath =
      Prod.map id coordPath ∘ fun ω : BrownianPath 1 =>
        ((hist ∘ coordPath) ω, shiftedBrownianPath ((τ ∘ coordPath) ω).toNNReal ω) := by
    funext ω; rfl
  rw [e, ← Measure.map_map hP hG]
  change (((euclideanWienerLaw 1).restrict {ω | (τ ∘ coordPath) ω < ⊤}).map _).map _ = _
  erw [h]
  rw [← Measure.map_prod_map _ _ measurable_id measurable_coordPath, Measure.map_id]
  rfl

/-! ### Sign invariance and sublinearity -/

/-- `w ↦ −w`. -/
def negPath (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t => -w t, by fun_prop⟩

@[simp] theorem negPath_apply (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) : negPath w t = -w t := rfl

theorem measurable_negPath : Measurable negPath :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).neg

/-- The real Wiener law is invariant under `w ↦ −w`. -/
theorem map_negPath_realWienerLaw : realWienerLaw.map negPath = realWienerLaw := by
  have h := isWienerInvariant_neg (d := 1)
  unfold IsWienerInvariant at h
  have hm : Measurable (mapPath (d := 1) (-ContinuousLinearMap.id ℝ (Euc 1))) := measurable_mapPath _
  have e : negPath ∘ coordPath = coordPath ∘ mapPath (-ContinuousLinearMap.id ℝ (Euc 1)) := by
    funext ω; ext t; simp [coordPath, negPath, mapPath]
  rw [realWienerLaw_eq_map, Measure.map_map measurable_negPath measurable_coordPath, e,
    ← Measure.map_map measurable_coordPath hm, h]

theorem ae_realWiener_zero : ∀ᵐ w ∂realWienerLaw, w 0 = 0 := by
  have h := isBrownianReal_realWienerLaw.toIsPreBrownianReal.hasLaw_eval (0 : ℝ≥0)
  have h0 : realWienerLaw.map (fun w : C(ℝ≥0, ℝ) => w 0) = Measure.dirac 0 := by
    rw [h.map_eq]; simp
  have hm : Measurable fun w : C(ℝ≥0, ℝ) => w 0 := ContinuousMap.measurable_eval 0
  have : (realWienerLaw.map (fun w : C(ℝ≥0, ℝ) => w 0)) {(0 : ℝ)}ᶜ = 0 := by rw [h0]; simp
  rw [Measure.map_apply hm (measurableSet_singleton 0).compl] at this
  exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun w hw => by simpa using hw

/-- **Sublinearity of the one-sided Brownian path** (blueprint L4, Lemma L4.8(f); the proof of Lemma L5B.6):
`W`-a.s. `w_t / t → 0` as `t → ∞`. From GMCTilings' `IsBMPath.ae_sublinear` for the two-sided path. -/
theorem ae_tendsto_div_realWiener :
    ∀ᵐ w ∂realWienerLaw, Tendsto (fun t : ℝ => w t.toNNReal / t) atTop (𝓝 0) := by
  have h := GMCTilings.isBMPath_twoSidedPath.ae_sublinear
  have h2 : ∀ᵐ p ∂(realWienerLaw.prod realWienerLaw), p.1 0 = 0 ∧
      Tendsto (fun t : ℝ => GMCTilings.twoSidedPath p t / t) atTop (𝓝 0) := by
    have h0 : ∀ᵐ p ∂(realWienerLaw.prod realWienerLaw), p.1 0 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae ae_realWiener_zero
    filter_upwards [h, h0] with p hp hp0 using ⟨hp0, hp.1⟩
  have h3 := Measure.ae_ae_of_ae_prod h2
  filter_upwards [h3] with w hw
  obtain ⟨w', hw'⟩ := hw.exists
  refine hw'.2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [GMCTilings.twoSidedPath_apply]
  have : (-t).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
  simp [this, hw'.1]

end DMS
end LBMHigherDim
