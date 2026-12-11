import LBMHigherDim.Prototype.Brownian
import GMCTilings.Clock.Heat
import BouRabeeGwynne.BrownianStrongMarkov
import BouRabeeGwynne.BrownianStoppingHistory
import BouRabeeGwynne.BrownianScaling

/-!
# Brownian motion from every start: basic facts (block BM)

Blueprint L2, §"Brownian motion" (the laws `P_x`, the filtrations `𝓕⁰_t`, `𝓕⁺_t`, the heat kernel (5.17)).

* `pathSigma_eq`: the prototype's `𝓕⁰_t` is BouRabeeGwynne's natural filtration at `t`;
* `pathFiltPlus`: `𝓕⁺` as a Mathlib filtration (`rightCont` of the natural one), `pathFiltPlus_apply`;
* `bm_eq_map_pathFrom'`: the bridge to GMCTilings' `pathFrom` (prototype `bm_eq_map_pathFrom`);
* `measurable_bm`, `bmKernel`: `x ↦ P_x` is a Markov kernel;
* `ae_bm_eval_zero`: `B_0 = x`, `P_x`-a.s.;
* `bm_map_eval_eq`: one-dimensional marginals (prototype `bm_map_eval`);
* `bm_map_scalePath`: Brownian scaling for `P_x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Filtrations -/

/-- The prototype's `𝓕⁰_t` is BouRabeeGwynne's natural filtration at time `t`. -/
theorem pathSigma_eq (d : ℕ) (t : ℝ≥0) : pathSigma d t = brownianNaturalFiltration d t :=
  (brownianNaturalFiltration_eq_comap d t).symm

/-- `𝓕⁺ = (𝓕⁰)₊`, the right-continuous filtration of the canonical path, as a Mathlib filtration. -/
noncomputable def pathFiltPlus (d : ℕ) : Filtration ℝ≥0 (brownianPathMeasurableSpace d) :=
  (brownianNaturalFiltration d).rightCont

/-- `pathFiltPlus d t` is the prototype's `𝓕⁺_t = ⋂_{u > t} 𝓕⁰_u`. -/
theorem pathFiltPlus_apply (d : ℕ) (t : ℝ≥0) : pathFiltPlus d t = pathSigmaPlus d t := by
  rw [pathFiltPlus, Filtration.rightCont_eq, pathSigmaPlus]
  simp only [pathSigma_eq]

theorem pathSigma_le_pathSigmaPlus (d : ℕ) (t : ℝ≥0) : pathSigma d t ≤ pathSigmaPlus d t := by
  rw [← pathFiltPlus_apply, pathSigma_eq]
  exact (brownianNaturalFiltration d).le_rightCont t

theorem pathSigmaPlus_le_pathSigma {d : ℕ} {s t : ℝ≥0} (hst : s < t) : pathSigmaPlus d s ≤ pathSigma d t :=
  iInf₂_le t hst

theorem pathSigma_mono {d : ℕ} {s t : ℝ≥0} (hst : s ≤ t) : pathSigma d s ≤ pathSigma d t := by
  rw [pathSigma_eq, pathSigma_eq]
  exact (brownianNaturalFiltration d).mono hst

theorem pathSigma_le (d : ℕ) (t : ℝ≥0) : pathSigma d t ≤ brownianPathMeasurableSpace d := by
  rw [pathSigma_eq]
  exact (brownianNaturalFiltration d).le t

theorem pathSigmaPlus_le (d : ℕ) (t : ℝ≥0) : pathSigmaPlus d t ≤ brownianPathMeasurableSpace d := by
  rw [← pathFiltPlus_apply]
  exact (pathFiltPlus d).le t

theorem pathSigmaPlus_mono {d : ℕ} {s t : ℝ≥0} (hst : s ≤ t) : pathSigmaPlus d s ≤ pathSigmaPlus d t := by
  rw [← pathFiltPlus_apply, ← pathFiltPlus_apply]
  exact (pathFiltPlus d).mono hst

/-- An `𝓕⁺`-stopping time in the prototype's terms. -/
theorem isStoppingTime_pathFiltPlus_iff {τ : BrownianPath d → ℝ≥0∞} :
    IsStoppingTime (pathFiltPlus d) τ ↔ ∀ t : ℝ≥0, MeasurableSet[pathSigmaPlus d t] {ω | τ ω ≤ t} := by
  refine forall_congr' fun t => ?_
  rw [pathFiltPlus_apply]
  exact Iff.rfl

/-! ### The laws `P_x` -/

/-- Bridge to GMCTilings' `pathFrom` (definitional; prototype `bm_eq_map_pathFrom`). -/
theorem bm_eq_map_pathFrom' (x : Euc d) : bm x = (euclideanWienerLaw d).map (GMCTilings.pathFrom x) := rfl

instance isProbabilityMeasure_bm (x : Euc d) : IsProbabilityMeasure (bm x) :=
  (Measure.isProbabilityMeasure_map_iff (GMCTilings.measurable_pathFrom x).aemeasurable).mpr inferInstance

theorem lintegral_bm (x : Euc d) {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(bm x) = ∫⁻ w, F (GMCTilings.pathFrom x w) ∂(euclideanWienerLaw d) :=
  lintegral_map hF (GMCTilings.measurable_pathFrom x)

theorem measurable_eval_path (t : ℝ≥0) : Measurable fun ω : BrownianPath d => ω t :=
  (continuous_eval_const t).measurable

/-- `x ↦ P_x` is measurable. -/
theorem measurable_bm : Measurable (fun x : Euc d => bm x) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hS' : MeasurableSet {p : Euc d × BrownianPath d | GMCTilings.pathFrom p.1 p.2 ∈ S} :=
    GMCTilings.measurable_pathFrom_uncurry hS
  convert measurable_measure_prodMk_left (ν := euclideanWienerLaw d) hS' using 1
  funext x
  simp only [bm_eq_map_pathFrom', Measure.map_apply (GMCTilings.measurable_pathFrom x) hS]
  rfl

/-- The Markov kernel `x ↦ P_x`. -/
noncomputable def bmKernel (d : ℕ) : Kernel (Euc d) (BrownianPath d) := ⟨fun x => bm x, measurable_bm⟩

@[simp] theorem bmKernel_apply (x : Euc d) : bmKernel d x = bm x := rfl

instance : IsMarkovKernel (bmKernel d) := ⟨fun x => by rw [bmKernel_apply]; infer_instance⟩

theorem measurable_lintegral_bm {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x : Euc d => ∫⁻ ω, F ω ∂(bm x) :=
  hF.lintegral_kernel (κ := bmKernel d)

theorem ae_wiener_eval_zero : ∀ᵐ w ∂(euclideanWienerLaw d), w 0 = 0 := by
  have h := fun i : Fin d => (isBrownianReal_euclideanWienerLaw (d := d) i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [← ae_all_iff] at h
  filter_upwards [h] with w hw
  ext i
  simpa using hw i

/-- `B_0 = x`, `P_x`-almost surely. -/
theorem ae_bm_eval_zero (x : Euc d) : ∀ᵐ ω ∂(bm x), ω 0 = x := by
  rw [bm_eq_map_pathFrom', ae_map_iff (GMCTilings.measurable_pathFrom x).aemeasurable
    (measurableSet_eq_fun (measurable_eval_path 0) measurable_const)]
  filter_upwards [ae_wiener_eval_zero] with w hw
  simp [hw]

/-- **One-dimensional marginals** (prototype `bm_map_eval`): `P_x(B_t ∈ A) = ∫_A p_t(x,y) dy` for `t > 0`. -/
theorem bm_map_eval_eq (x : Euc d) {t : ℝ≥0} (ht : 0 < t) :
    (bm x).map (fun ω => ω t) = volume.withDensity fun y => ENNReal.ofReal (heat t x y) := by
  ext S hS
  have hF : Measurable (((fun ω : BrownianPath d => ω t) ⁻¹' S).indicator (1 : BrownianPath d → ℝ≥0∞)) :=
    measurable_one.indicator (measurable_eval_path t hS)
  rw [Measure.map_apply (measurable_eval_path t) hS, withDensity_apply _ hS, ← lintegral_indicator_one
    ((measurable_eval_path t) hS), lintegral_bm x hF]
  have h := GMCTilings.lintegral_eval_eq_heat x ht.ne' (g := S.indicator 1) (measurable_one.indicator hS)
  refine (Eq.trans ?_ h).trans ?_
  · rfl
  · rw [← lintegral_indicator hS]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ S <;> simp [hy, heat, Copy.heatK_eq]

/-! ### Brownian scaling -/

theorem scalePath_pathFrom (z x : Euc d) (c : ℝ≥0) (w : BrownianPath d) :
    GMCTilings.scalePath z c (GMCTilings.pathFrom x w) =
      GMCTilings.pathFrom ((c : ℝ)⁻¹ • (x - z)) (scaledBrownianPath c w) := by
  refine ContinuousMap.ext fun t => ?_
  simp only [GMCTilings.scalePath_apply, GMCTilings.pathFrom_apply, scaledBrownianPath_apply]
  rw [← smul_add]
  congr 1
  abel

theorem measurable_scalePath (z : Euc d) (c : ℝ≥0) : Measurable (GMCTilings.scalePath z c) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [GMCTilings.scalePath_apply]
  exact (continuous_const_smul ((c : ℝ)⁻¹)).measurable.comp
    ((measurable_eval_path (d := d) _).sub measurable_const)

/-- **Brownian scaling** (blueprint L3, (Br3) for `P_x`): under `P_x`, `c⁻¹(B_{c²·} − z)` has law `P_{c⁻¹(x−z)}`. -/
theorem bm_map_scalePath (z x : Euc d) {c : ℝ≥0} (hc : 0 < c) :
    (bm x).map (GMCTilings.scalePath z c) = bm ((c : ℝ)⁻¹ • (x - z)) := by
  rw [bm_eq_map_pathFrom', Measure.map_map (measurable_scalePath z c) (GMCTilings.measurable_pathFrom x)]
  have : GMCTilings.scalePath z c ∘ GMCTilings.pathFrom x =
      GMCTilings.pathFrom ((c : ℝ)⁻¹ • (x - z)) ∘ scaledBrownianPath c :=
    funext fun w => scalePath_pathFrom z x c w
  rw [this, ← Measure.map_map (GMCTilings.measurable_pathFrom _) (measurable_scaledBrownianPath c),
    standardBrownianLaw_map_scale (isStandardBrownianLaw_euclideanWienerLaw d) hc]
  rfl

end LBMHigherDim
