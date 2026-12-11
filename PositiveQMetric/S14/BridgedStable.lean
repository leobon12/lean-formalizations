import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measurable functions of a fixed-law, almost surely convergent sequence

INDEP-1's finding F9: the complete blocks of Proposition 12.17 involve the noise restricted to
multi-scale regions, which is a measurable but not continuous function of the coupling's retained
noise coordinates. The coupling's prelimit noise has the SAME law at every index and converges
almost surely, and this suffices:

* `tendstoInMeasure_comp_of_fixed_law`: if `Uₖ → U` almost surely and every `Uₖ` has the law of
  `U`, then `f ∘ Uₖ → f ∘ U` in measure for every bounded measurable `f` (approximate `f` in
  `L¹(law U)` by a bounded continuous function, `Integrable.exists_boundedContinuous_lintegral_sub_le`);
* `exists_subseq_tendsto_ae_comp_of_fixed_law`: along a subsequence, almost surely.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

variable {Ω S E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [NormalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **Convergence in measure of a bounded measurable function of a fixed-law sequence.** -/
theorem tendstoInMeasure_comp_of_fixed_law {U : ℕ → Ω → S} {Ulim : Ω → S}
    (hU : ∀ k, Measurable (U k)) (hUlim : Measurable Ulim) (hlaw : ∀ k, P.map (U k) = P.map Ulim)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (Ulim ω)))
    {f : S → E} (hf : Measurable f) {B : ℝ} (hB : ∀ s, ‖f s‖ ≤ B) :
    TendstoInMeasure P (fun k ω => f (U k ω)) atTop (fun ω => f (Ulim ω)) := by
  set ν := P.map Ulim with hν
  have hνprob : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  -- reduce to a finite threshold
  set η : ℝ≥0∞ := min ε 1 / 3 with hηdef
  have hη0 : η ≠ 0 := by
    rw [hηdef]
    exact ENNReal.div_ne_zero.mpr ⟨(lt_min hε one_pos).ne', by norm_num⟩
  have hηt : η ≠ ⊤ := by
    rw [hηdef]
    exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
      (by norm_num)
  have h3η : 3 * η ≤ ε := by
    rw [hηdef, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact min_le_left _ _
  -- the bounded continuous approximation
  have hδ3 : δ / 3 * η ≠ 0 := mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨hδ.ne', by norm_num⟩) hη0
  obtain ⟨g, hg, -⟩ := hfi.exists_boundedContinuous_lintegral_sub_le hδ3
  have hfg : Measurable fun s => ‖f s - g s‖ₑ :=
    (hf.sub g.continuous.measurable).enorm
  -- the far event of the approximation, at any index
  have hfar : ∀ V : Ω → S, Measurable V → P.map V = ν →
      P {ω | η ≤ ‖f (V ω) - g (V ω)‖ₑ} ≤ δ / 3 := by
    intro V hV hVlaw
    have hm : Measurable fun ω => ‖f (V ω) - g (V ω)‖ₑ := hfg.comp hV
    calc P {ω | η ≤ ‖f (V ω) - g (V ω)‖ₑ}
        ≤ (∫⁻ ω, ‖f (V ω) - g (V ω)‖ₑ ∂P) / η :=
          meas_ge_le_lintegral_div hm.aemeasurable hη0 hηt
      _ = (∫⁻ s, ‖f s - g s‖ₑ ∂ν) / η := by
          rw [← hVlaw, lintegral_map hfg hV]
      _ ≤ (δ / 3 * η) / η := ENNReal.div_le_div_right hg _
      _ = δ / 3 := ENNReal.mul_div_cancel_right hη0 hηt
  -- the continuous part converges in measure
  have hcont : TendstoInMeasure P (fun k ω => g (U k ω)) atTop (fun ω => g (Ulim ω)) :=
    tendstoInMeasure_of_tendsto_ae (fun k => (g.continuous.measurable.comp (hU k)).aestronglyMeasurable)
      (hconv.mono fun ω hω => (g.continuous.tendsto _).comp hω)
  have hev := (ENNReal.tendsto_nhds_zero.mp (hcont η (pos_iff_ne_zero.mpr hη0))) (δ / 3)
    (ENNReal.div_pos hδ.ne' (by norm_num))
  filter_upwards [hev] with k hk
  have hsub : {ω | ε ≤ edist (f (U k ω)) (f (Ulim ω))} ⊆
      {ω | η ≤ ‖f (U k ω) - g (U k ω)‖ₑ} ∪ {ω | η ≤ edist (g (U k ω)) (g (Ulim ω))} ∪
        {ω | η ≤ ‖f (Ulim ω) - g (Ulim ω)‖ₑ} := by
    intro ω hω
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno hω
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    have htri : edist (f (U k ω)) (f (Ulim ω)) ≤ ‖f (U k ω) - g (U k ω)‖ₑ +
        edist (g (U k ω)) (g (Ulim ω)) + ‖f (Ulim ω) - g (Ulim ω)‖ₑ := by
      rw [edist_eq_enorm_sub, edist_eq_enorm_sub]
      have e : f (U k ω) - f (Ulim ω) = (f (U k ω) - g (U k ω)) + (g (U k ω) - g (Ulim ω)) -
          (f (Ulim ω) - g (Ulim ω)) := by abel
      rw [e]
      exact (enorm_sub_le).trans (add_le_add (enorm_add_le _ _) le_rfl)
    have : edist (f (U k ω)) (f (Ulim ω)) < 3 * η := by
      calc edist (f (U k ω)) (f (Ulim ω)) ≤ _ := htri
        _ < η + η + η := ENNReal.add_lt_add (ENNReal.add_lt_add h1 h2) h3
        _ = 3 * η := by ring
    exact absurd (lt_of_le_of_lt hω (this.trans_le h3η)) (lt_irrefl ε)
  calc P {ω | ε ≤ edist (f (U k ω)) (f (Ulim ω))}
      ≤ P {ω | η ≤ ‖f (U k ω) - g (U k ω)‖ₑ} + P {ω | η ≤ edist (g (U k ω)) (g (Ulim ω))} +
          P {ω | η ≤ ‖f (Ulim ω) - g (Ulim ω)‖ₑ} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ δ / 3 + δ / 3 + δ / 3 :=
        add_le_add (add_le_add (hfar (U k) (hU k) (hlaw k)) hk) (hfar Ulim hUlim rfl)
    _ = δ := ENNReal.add_thirds δ

/-- **Along a subsequence, almost surely.** -/
theorem exists_subseq_tendsto_ae_comp_of_fixed_law {U : ℕ → Ω → S} {Ulim : Ω → S}
    (hU : ∀ k, Measurable (U k)) (hUlim : Measurable Ulim) (hlaw : ∀ k, P.map (U k) = P.map Ulim)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (Ulim ω)))
    {f : S → E} (hf : Measurable f) {B : ℝ} (hB : ∀ s, ‖f s‖ ≤ B) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => f (U (ns k) ω)) atTop (𝓝 (f (Ulim ω))) :=
  (tendstoInMeasure_comp_of_fixed_law hU hUlim hlaw hconv hf hB).exists_seq_tendsto_ae

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.tendstoInMeasure_comp_of_fixed_law
#print axioms PositiveQMetric.S14.exists_subseq_tendsto_ae_comp_of_fixed_law
