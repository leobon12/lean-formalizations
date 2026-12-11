import PositiveQMetric.Prelim.E21FiniteMaxMoment
import LQGMetric.Gaussian.SupTailField

/-! Exponential moments of continuous Gaussian suprema. This is an
internal Gaussian theorem; the chaining bound is supplied by the band
field library when applying it to Lemma 2.5. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- The exponential moment of a continuous centered Gaussian supremum,
with the sharp marginal-variance constant. -/
theorem gaussian_sup_exp_moment
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hc : ∀ ω, Continuous fun t => X t ω)
    (hint : Integrable (fun ω => ⨆ t, X t ω) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ t, Var[X t; P] ≤ σ ^ 2)
    {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun ω => Real.exp (u * (⨆ t, X t ω))) P ∧
      ∫ ω, Real.exp (u * (⨆ t, X t ω)) ∂P ≤
        Real.exp (u * (∫ ω, (⨆ t, X t ω) ∂P) + u ^ 2 * σ ^ 2 / 2) := by
  obtain ⟨v, hv⟩ := exists_dense_seq T
  have hb : ∀ ω, BddAbove (range fun k => X (v k) ω) := fun ω =>
    (LQGMetric.SupTail.bddAbove_range_of_continuous hc ω).mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨v k, rfl⟩)
  have hm : ∀ n, ∫ ω, LQGMetric.SupTail.seqMax X v n ω ∂P ≤
      ∫ ω, (⨆ t, X t ω) ∂P := fun n =>
    integral_mono (LQGMetric.SupTail.integrable_seqMax hX n) hint fun ω =>
      ciSup_le fun i => le_ciSup
        (LQGMetric.SupTail.bddAbove_range_of_continuous hc ω) (v i)
  have hbound : ∀ n,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (u * LQGMetric.SupTail.seqMax X v n ω)) ∂P) ≤
        ENNReal.ofReal (Real.exp
          (u * (∫ ω, (⨆ t, X t ω) ∂P) + u ^ 2 * σ ^ 2 / 2)) := by
    intro n
    have h := gaussian_max_exp_moment
      (LQGMetric.SupTail.hasGaussianLaw_finVec hX (fun i : Fin (n + 1) => v i))
      (fun i => h0 (v i)) hσ (fun i => hvar (v i)) u
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    exact add_le_add (mul_le_mul_of_nonneg_left (hm n) hu) le_rfl
  have hlim : ∀ ω, Tendsto
      (fun n => ENNReal.ofReal (Real.exp (u * LQGMetric.SupTail.seqMax X v n ω)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (u * (⨆ t, X t ω))))) := by
    intro ω
    have h := LQGMetric.SupTail.tendsto_seqMax (hb ω)
    rw [← LQGMetric.SupTail.iSup_eq_iSup_seq hc hv ω] at h
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((h.const_mul u).rexp)
  have hfatou : (∫⁻ ω, ENNReal.ofReal (Real.exp (u * (⨆ t, X t ω))) ∂P) ≤
      ENNReal.ofReal (Real.exp
        (u * (∫ ω, (⨆ t, X t ω) ∂P) + u ^ 2 * σ ^ 2 / 2)) := by
    calc
      _ = ∫⁻ ω, liminf (fun n =>
          ENNReal.ofReal (Real.exp (u * LQGMetric.SupTail.seqMax X v n ω))) atTop ∂P :=
        lintegral_congr fun ω => (hlim ω).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω,
          ENNReal.ofReal (Real.exp (u * LQGMetric.SupTail.seqMax X v n ω)) ∂P) atTop :=
        lintegral_liminf_le' fun n =>
          ((LQGMetric.SupTail.aemeasurable_seqMax hX n).const_mul u).exp.ennreal_ofReal
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hexp : Integrable (fun ω => Real.exp (u * (⨆ t, X t ω))) P :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hint.aestronglyMeasurable.aemeasurable.const_mul u).exp.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  refine ⟨hexp, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact hfatou

end PositiveQMetric

#print axioms PositiveQMetric.gaussian_sup_exp_moment
