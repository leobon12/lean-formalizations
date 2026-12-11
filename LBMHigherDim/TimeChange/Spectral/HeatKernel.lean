import LBMHigherDim.TimeChange.Spectral.KilledHeat
import LBMHigherDim.Prototype.LBM

/-!
# The heat kernel at every fixed time (blueprint L2A, Theorem L2A.11(a), (b))

For a Markov family `κ` of continuous paths with the Markov property at fixed times and the killed Green identity
(`HasGreenIdentity κ µ`, Lemma L2A.4) for `µ ∈ 𝒦_pb`:

* `map_eval_absolutelyContinuous`: `P_t(x, ·) ≪ µ` for every `t > 0` and every `x` (Theorem L2A.11(a)): `P_t(x, N)` is
  the increasing limit of `P^R_t(x, N) = 0` as `R ↑ ∞` (every continuous path stays in some ball up to time `t`);
* `hasHeatKernel_of_greenIdentity`: the prototype's `HasHeatKernel κ µ` — a Borel `p : ℝ × ℝ^d × ℝ^d → [0, ∞)` with
  `P_t(x, dy) = p(t, x, y) µ(dy)` for every `t > 0` and `x` (Theorem L2A.11(b)), from Mathlib's kernel Radon–Nikodym
  derivative (`Kernel.rnDeriv`, `Kernel.withDensity_rnDeriv_eq`) with respect to the finite equivalent measure
  `µ.toFinite` (the blueprint's `µ' = wµ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- Every continuous path stays in some ball `B(0, n+1)` up to time `t`. -/
theorem exists_lt_pexit (p : PathSpace d) (t : ℝ≥0) : ∃ n : ℕ, (t : ℝ≥0∞) < pexit ((n : ℝ) + 1) p := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    p.path.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, lt_pexit_iff.2 fun u hu => ?_⟩
  rw [mem_ball, dist_zero_right]
  have := hC u ⟨zero_le, hu⟩
  linarith

/-- The kernel `(t, x) ↦ Law_{κ x}(X_{t⁺})` (`t⁺ = max t 0`). -/
noncomputable def evalKernel (κ : Kernel (Euc d) (PathSpace d)) [IsMarkovKernel κ] : Kernel (ℝ × Euc d) (Euc d) where
  toFun tx := (κ tx.2).map fun p => p.path tx.1.toNNReal
  measurable' := by
    let κ' : Kernel (ℝ × Euc d) (PathSpace d) := κ.comap Prod.snd measurable_snd
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have e : ∀ tx : ℝ × Euc d, ((κ tx.2).map fun p => p.path tx.1.toNNReal) A =
        ∫⁻ p, A.indicator (1 : Euc d → ℝ≥0∞) (p.path tx.1.toNNReal) ∂κ' tx := by
      intro tx
      rw [Measure.map_apply (PathSpace.measurable_eval _) hA, Kernel.comap_apply,
        ← lintegral_indicator_one ((PathSpace.measurable_eval _) hA)]
      rfl
    simp_rw [e]
    have hF : Measurable fun z : (ℝ × Euc d) × PathSpace d => A.indicator (1 : Euc d → ℝ≥0∞) (z.2.path z.1.1.toNNReal) :=
      (measurable_one.indicator hA).comp
        (measurable_path_eval_of measurable_snd (measurable_real_toNNReal.comp measurable_fst.fst))
    exact hF.lintegral_kernel_prod_right'

theorem evalKernel_apply (κ : Kernel (Euc d) (PathSpace d)) [IsMarkovKernel κ] (tx : ℝ × Euc d) :
    evalKernel κ tx = (κ tx.2).map fun p => p.path tx.1.toNNReal := rfl

instance (κ : Kernel (Euc d) (PathSpace d)) [IsMarkovKernel κ] : IsMarkovKernel (evalKernel κ) :=
  ⟨fun tx => by
    rw [evalKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (PathSpace.measurable_eval _).aemeasurable).2 inferInstance⟩

section Family

variable {κ : Kernel (Euc d) (PathSpace d)} [IsMarkovKernel κ] {μ : Measure (Euc d)} [SFinite μ]

/-- **Theorem L2A.11(a)**: `P_t(x, ·) ≪ µ` for every `t > 0` and every `x`. -/
theorem map_eval_absolutelyContinuous (hd : 2 ≤ d) (hμ : IsKatoPB μ) (hκ : IsMarkovPathFamily κ)
    (hG : HasGreenIdentity κ μ) {t : ℝ≥0} (ht : 0 < t) (x : Euc d) :
    (κ x).map (fun p => p.path t) ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hμN => ?_
  rw [Measure.map_apply (PathSpace.measurable_eval t) hN]
  have hsub : (fun p : PathSpace d => p.path t) ⁻¹' N ⊆
      ⋃ n : ℕ, {p | (t : ℝ≥0∞) < pexit ((n : ℝ) + 1) p} ∩ (fun p : PathSpace d => p.path t) ⁻¹' N := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_lt_pexit p t
    exact mem_iUnion.2 ⟨n, hn, hp⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hac := killedLaw_absolutelyContinuous hd hμ hR hG hκ x (s := (t : ℝ)) (by exact_mod_cast ht)
  rw [Real.toNNReal_coe] at hac
  have h0 : killedLaw κ ((n : ℝ) + 1) t x N = 0 :=
    hac (le_antisymm ((Measure.restrict_apply_le _ N).trans hμN.le) bot_le)
  rw [killedLaw, Measure.map_apply (PathSpace.measurable_eval t) hN,
    Measure.restrict_apply ((PathSpace.measurable_eval t) hN)] at h0
  rwa [inter_comm] at h0

/-- **Theorem L2A.11(b)** in the prototype's form: a Borel heat kernel `p : ℝ × ℝ^d × ℝ^d → [0, ∞)` with
`P_t(x, dy) = p(t, x, y) µ(dy)` for every `t > 0` and `x`. -/
theorem hasHeatKernel_of_greenIdentity (hd : 2 ≤ d) (hμ : IsKatoPB μ) (hκ : IsMarkovPathFamily κ)
    (hG : HasGreenIdentity κ μ) : HasHeatKernel (fun x => κ x) μ := by
  have := hμ.1
  set μ' := μ.toFinite
  set η : Kernel (ℝ × Euc d) (Euc d) := Kernel.const _ μ'
  set K := evalKernel κ
  have hac : ∀ t : ℝ≥0, 0 < t → ∀ x, K ((t : ℝ), x) ≪ η ((t : ℝ), x) := fun t ht x => by
    rw [evalKernel_apply, Kernel.const_apply, Real.toNNReal_coe]
    exact (map_eval_absolutelyContinuous hd hμ hκ hG ht x).trans (absolutelyContinuous_toFinite μ)
  set w := μ'.rnDeriv μ
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  have hμ' : μ' = μ.withDensity w :=
    (Measure.withDensity_rnDeriv_eq μ' μ (toFinite_absolutelyContinuous μ)).symm
  set r := K.rnDeriv η
  have hr : Measurable fun z : (ℝ × Euc d) × Euc d => r z.1 z.2 := Kernel.measurable_rnDeriv K η
  refine ⟨fun z => (w z.2.2 * r (z.1, z.2.1) z.2.2).toNNReal, ?_, fun t ht x => ?_⟩
  · exact ((hw.comp measurable_snd.snd).mul (hr.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk
      measurable_snd.snd))).ennreal_toNNReal
  · have h1 := Kernel.withDensity_rnDeriv_eq (hac t ht x)
    rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _), Kernel.const_apply] at h1
    have hK : (κ x).map (fun q => q.path t) = K ((t : ℝ), x) := by rw [evalKernel_apply, Real.toNNReal_coe]
    have hrm : Measurable (r ((t : ℝ), x)) := Kernel.measurable_rnDeriv_right K η _
    rw [hK, ← h1, hμ', ← withDensity_mul μ hw hrm]
    refine withDensity_congr_ae ?_
    have hfin : ∫⁻ y, (w * r ((t : ℝ), x)) y ∂μ ≠ ⊤ := by
      have e : (μ.withDensity (w * r ((t : ℝ), x))) univ = ∫⁻ y, (w * r ((t : ℝ), x)) y ∂μ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← e, withDensity_mul μ hw hrm, ← hμ', h1]
      exact measure_ne_top _ _
    filter_upwards [ae_lt_top (hw.mul hrm) hfin] with y hy
    simp only [Pi.mul_apply] at hy ⊢
    rw [ENNReal.coe_toNNReal hy.ne]

end Family

end LBMHigherDim.Spectral
