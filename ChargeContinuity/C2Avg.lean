import ChargeContinuity.SkelC
import ChargeContinuity.A2Main

/-!
# `StC2`, part 5: the average over the translations, translation of the metric, change of the noise

* `avg_le`: a bound which holds on a set `E` (not assumed measurable) for each translation almost surely gives the bound of the average with probability at least `P(E)`.
* `ae_transl`: almost surely `D(X(· + v))` is `D(X)` moved by `v`.
* `transfer`: the probability of `{ḡ ≤ M}` is the same for all noises.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open HigherDimLQGMetric (affineComp)
open scoped ENNReal NNReal

namespace ChargeContinuity.C2
open Skel Skel.Sec3

theorem avg_le {V Ω : Type*} [MeasurableSpace V] [MeasurableSpace Ω] {μ : Measure V} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {G : V × Ω → ℝ} (hG : AEMeasurable G (μ.prod P)) {E : Set Ω} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ v ∂μ, ∀ᵐ ω ∂P, ω ∈ E → G (v, ω) ≤ M) : P E ≤ P {ω | ∫ v, G (v, ω) ∂μ ≤ M} := by
  let G' := hG.mk G
  have hG' : Measurable G' := hG.measurable_mk
  have he : ∀ᵐ p ∂(μ.prod P), G p = G' p := hG.ae_eq_mk
  let E' := toMeasurable P E
  have hE' : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hN : MeasurableSet {p : V × Ω | p.2 ∈ E' → G' p ≤ M} := (measurable_snd hE').imp (measurableSet_le hG' measurable_const)
  have h1 : ∀ᵐ v ∂μ, ∀ᵐ ω ∂P, ω ∈ E' → G' (v, ω) ≤ M := by
    filter_upwards [h, Measure.ae_ae_of_ae_prod he] with v hv hv'
    have hs : MeasurableSet {ω | M < G' (v, ω)} := measurableSet_lt measurable_const (hG'.comp measurable_prodMk_left)
    have h2 : P (E ∩ {ω | M < G' (v, ω)}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hv.and hv'))
      rintro ⟨h3, h4⟩
      exact absurd (h3 hω.1) (not_le.2 (h4 ▸ hω.2))
    rw [← Measure.measure_toMeasurable_inter hs (measure_ne_top _ _)] at h2
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h2
    rw [mem_ofPred_eq, Classical.not_imp, not_le] at hω
    exact hω
  have h2 := (Measure.ae_ae_comm hN).1 h1
  have h3 : ∀ᵐ ω ∂P, ∀ᵐ v ∂μ, G (v, ω) = G' (v, ω) := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  rw [← measure_toMeasurable E]
  refine measure_mono_ae ?_
  filter_upwards [h2, h3] with ω h4 h5 hω
  by_cases hi : Integrable (fun v => G (v, ω)) μ
  · refine (integral_mono_ae hi (integrable_const M) ?_).trans_eq (by simp)
    filter_upwards [h4, h5] with v h6 h7
    rw [h7]; exact h6 hω
  · rw [integral_undef hi]; exact hM

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem ae_transl {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : Space d) :
    ∀ᵐ ω ∂P, (D (affineComp 1 v (S.Hfine ω))).toExtMetric = affMet 1 1 v (D (S.Hfine ω)).toExtMetric := by
  have : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure
  filter_upwards [hD.similarity P S.Hfine (ST.isAdmissible_X S) v 1 one_pos (LinearIsometryEquiv.refl ℝ _)] with ω h
  refine ExtMetric.ext fun p => ?_
  have h1 := h p.1 p.2
  rw [A2.similarO_refl, Can.similar_eq (NeZero.pos d), Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
  rw [show p = (p.1, p.2) from rfl, affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]
  exact h1.symm

/-- the functional of translation and noise is almost everywhere measurable -/
theorem aemeasurable_trans {Q : Par d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) [IsProbabilityMeasure P]
    (h : AEMeasurable (fun p : Space d × St d => Q.g (shSt p.1 p.2)) ((tru d Q.m).prod (P.map (stX S)))) : AEMeasurable (fun p : Space d × Ω => Q.g (shSt p.1 (stX S p.2))) ((tru d Q.m).prod P) := by
  have h1 : (tru d Q.m).prod (P.map (stX S)) = ((tru d Q.m).prod P).map (Prod.map id (stX S)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_stX S), Measure.map_id]
  rw [h1] at h
  exact h.comp_measurable (measurable_id.prodMap (measurable_stX S))

theorem gbar_law {Q : Par d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) [IsProbabilityMeasure P]
    (h : AEMeasurable (fun p : Space d × St d => Q.g (shSt p.1 p.2)) ((tru d Q.m).prod (P.map (stX S)))) (M : ℝ) : P {ω | Q.gbar (stX S ω) ≤ M} = (P.map (stX S)) {x | Q.gbar x ≤ M} := by
  have : IsProbabilityMeasure (P.map (stX S)) := (Measure.isProbabilityMeasure_map_iff (measurable_stX S).aemeasurable).2 inferInstance
  have h1 : AEStronglyMeasurable (fun x : St d => Q.gbar x) (P.map (stX S)) := h.aestronglyMeasurable.prod_swap.integral_prod_right'
  exact (Measure.map_apply₀ (measurable_stX S).aemeasurable (h1.aemeasurable.nullMeasurable measurableSet_Iic : NullMeasurableSet {x | Q.gbar x ≤ M} _)).symm

end ChargeContinuity.C2
