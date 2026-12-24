import AllChargeCovariance.DenDefs
import AllChargeCovariance.CloTr
import AllChargeCovariance.CoaNorm
import HigherDimLQGMetric.Field.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Random fields and random metrics

* `close_of_pairings`: two families of fields of one law whose pairings are close in probability have metrics whose codes `(X g).fam` are close in probability.
* `le_prod`: `P E ≤ Q (E × Y)` for every set `E`, if `P` is the first marginal of `Q`.
* `osc_small`: the oscillation of a random continuous function at small scales, uniformly in the centre.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Den
open NonposCharge.Proofs.S10Loc

attribute [local instance] cylinder

variable {d : ℕ}

/-- The pairings with a countable generating family. -/
def pairs (T : Distribution d) : ℕ × ℕ → ℝ := fun j => T (distGen (⊤ : Opens (Space d)) j)

theorem measurable_pairs : Measurable (pairs (d := d)) := measurable_pi_iff.2 fun j => ST.measurable_cylinder_iff.1 measurable_id (distGen (⊤ : Opens (Space d)) j)

theorem embedding_pairs : MeasurableEmbedding (pairs (d := d)) := by
  have : StandardBorelSpace (Distribution d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := (⊤ : Opens (Space d)))
  exact measurable_pairs.measurableEmbedding (injective_distOn_pairings (⊤ : Opens (Space d)))

theorem close_of_pairings {X : Distribution d → LSCMetric (Space d)} (hX : Measurable X) {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {μ : Measure (Distribution d)} [IsProbabilityMeasure μ] {g g' : ∀ k, Ω k → Distribution d} (hg : ∀ k, Measurable (g k)) (hg' : ∀ k, Measurable (g' k))
    (hl : ∀ k, (P k).map (g k) = μ) (hl' : ∀ k, (P k).map (g' k) = μ)
    (h : ∀ (f : Test d) (ε : ℝ), 0 < ε → Tendsto (fun k => P k {ω | ε ≤ |g k ω f - g' k ω f|}) atTop (𝓝 0)) {U : Set (FamLSC d × FamLSC d)} (hU : U ∈ 𝓝ˢ (diagonal (FamLSC d))) :
    Tendsto (fun k => P k {ω | ((X (g k ω)).toExtMetric.fam, (X (g' k ω)).toExtMetric.fam) ∉ U}) atTop (𝓝 0) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  let _ := metrizableSpaceMetric (FamLSC d)
  have hF : Measurable fun T : Distribution d => (X T).toExtMetric.fam := measurable_pi_iff.2 fun F => (measurable_fam_lsc F).comp hX
  obtain ⟨Φ, hΦ, hΦe⟩ := embedding_pairs.exists_measurable_extend hF fun _ => ⟨(X 0).toExtMetric.fam⟩
  have e : ∀ T, Φ (pairs T) = (X T).toExtMetric.fam := fun T => congrFun hΦe T
  have : IsProbabilityMeasure (μ.map pairs) := (Measure.isProbabilityMeasure_map_iff measurable_pairs.aemeasurable).2 inferInstance
  have key := Clo.transfer (P := P) (μ := μ.map pairs) (Φ := Φ) hΦ.aemeasurable (X := fun k ω => pairs (g k ω)) (Y := fun k ω => pairs (g' k ω))
    (fun k => (measurable_pairs.comp (hg k)).aemeasurable) (fun k => (measurable_pairs.comp (hg' k)).aemeasurable)
    (fun k => by rw [← hl k, Measure.map_map measurable_pairs (hg k)]; rfl) (fun k => by rw [← hl' k, Measure.map_map measurable_pairs (hg' k)]; rfl) (fun i => h _) hU
  simpa only [e] using key

theorem le_prod {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} {Q : Measure (Ω × Y)} [IsProbabilityMeasure Q]
    (h : Q.map Prod.fst = P) (E : Set Ω) : P E ≤ Q (Prod.fst ⁻¹' E) := by
  set B := toMeasurable Q (Prod.fst ⁻¹' E) with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hfst : Q.fst = P := h
  rw [← measure_toMeasurable (Prod.fst ⁻¹' E), ← hB, ← Q.disintegrate Q.condKernel, Measure.compProd_apply hBm, hfst]
  have hm : Measurable fun ω => Q.condKernel ω (Prod.mk ω ⁻¹' B) := Kernel.measurable_kernel_prodMk_left hBm
  have hA : MeasurableSet {ω | Q.condKernel ω (Prod.mk ω ⁻¹' B) = 1} := hm (measurableSet_singleton 1)
  have hE : E ⊆ {ω | Q.condKernel ω (Prod.mk ω ⁻¹' B) = 1} := fun ω hω => by
    have : Prod.mk ω ⁻¹' B = univ := eq_univ_of_forall fun y => subset_toMeasurable Q _ (show (ω, y).1 ∈ E from hω)
    change Q.condKernel ω (Prod.mk ω ⁻¹' B) = 1
    rw [this, measure_univ]
  calc P E ≤ P {ω | Q.condKernel ω (Prod.mk ω ⁻¹' B) = 1} := measure_mono hE
    _ = ∫⁻ ω in {ω | Q.condKernel ω (Prod.mk ω ⁻¹' B) = 1}, Q.condKernel ω (Prod.mk ω ⁻¹' B) ∂P := by
        rw [setLIntegral_congr_fun hA (g := fun _ => 1) fun ω hω => hω]; simp
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Events which eventually fail at every outcome have probabilities tending to `0`. -/
theorem prob_of_eventually_not {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {B : ℕ → Set Ω} (hB : ∀ k, MeasurableSet (B k))
    (h : ∀ ω, ∀ᶠ k in atTop, ω ∉ B k) : Tendsto (fun k => P (B k)) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (L := atTop) (A := (∅ : Set Ω)) P hB fun ω => by
    filter_upwards [h ω] with k hk
    exact iff_of_false hk (notMem_empty ω)
  simpa using h1

theorem osc_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → C(Space d, ℝ)} (hG : Measurable G) {R : ℝ} {z : ℕ → Space d} (hz : ∀ k, z k ∈ cbox (0 : Space d) R)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {F : Set (Space d)} (hF : IsCompact F) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => P {ω | ¬ ∀ x ∈ F, |G ω (z k + r k • x) - G ω (z k)| ≤ δ}) atTop (𝓝 0) := by
  refine prob_of_eventually_not (fun k => ?_) fun ω => ?_
  · have hc : IsClosed {g : C(Space d, ℝ) | ∀ x ∈ F, |g (z k + r k • x) - g (z k)| ≤ δ} := by
      simp only [ofPred_forall]
      refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
      exact ((continuous_eval_const _).sub (continuous_eval_const _)).abs
    exact (hG hc.measurableSet).compl
  · obtain ⟨m, hm⟩ := hF.isBounded.exists_norm_le
    have hK : IsCompact (Metric.cthickening 1 (cbox (0 : Space d) R)) := (NonposCharge.isCompact_cbox _ _).cthickening
    obtain ⟨η, hη, h1⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous (G ω).continuous.continuousOn) δ hδ
    have h2 : Tendsto (fun k => |r k| * (|m| + 1)) atTop (𝓝 0) := by simpa using hr.abs.mul_const (|m| + 1)
    filter_upwards [h2.eventually (gt_mem_nhds (lt_min hη one_pos))] with k hk
    refine not_not.2 fun x hx => ?_
    have h3 : dist (z k + r k • x) (z k) ≤ |r k| * (|m| + 1) := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hm x hx).trans ((le_abs_self m).trans (by linarith))) (abs_nonneg _)
    have h4 := h1 (z k + r k • x) (Metric.mem_cthickening_of_dist_le _ (z k) _ _ (hz k) (h3.trans (hk.le.trans (min_le_right _ _)))) (z k) (Metric.self_subset_cthickening _ (hz k))
      (h3.trans_lt (hk.trans_le (min_le_left _ _)))
    rw [Real.dist_eq] at h4
    exact h4.le

end AllChargeCovariance.Den
