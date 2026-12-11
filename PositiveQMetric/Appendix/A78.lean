import SmallGammaGeodesics.CC.Lusin
import SupercriticalConformalCovariance.Selection.JVN
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Measurable maps, graph limits, analytic projections and selection

Lemmas A.7–A.8 of `source/positive-q-metric-2026-11-16.pdf`, pp. 102–103
(text lines 5383–5465). All results are independent of the random-field setting.
`NullMeasurableSet` and `NullMeasurable` express measurability in the completion.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace PositiveQMetric.Appendix

section MeasurableMaps

variable {S T : Type*} [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace T] [PolishSpace T]
  [MeasurableSpace T] [BorelSpace T]

omit [TopologicalSpace S] [PolishSpace S] [BorelSpace S] in
/-- Lemma A.7, opening proof step (p. 102): completion-measurable maps have
Borel versions under each fixed law. -/
theorem lemmaA7_borel_version {μ : Measure S} {F : S → T}
    (hF : NullMeasurable F μ) :
    ∃ G : S → T, Measurable G ∧ F =ᵐ[μ] G := by
  exact ⟨hF.aemeasurable.mk F, hF.aemeasurable.measurable_mk,
    hF.aemeasurable.ae_eq_mk⟩

/-- Lemma A.7, first assertion (p. 102): a Borel map is continuous on a compact
set whose complement has arbitrarily small measure. -/
theorem lemmaA7_lusin {F : S → T} (hF : Measurable F)
    (μ : Measure S) [IsFiniteMeasure μ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set S, IsCompact K ∧ μ Kᶜ < ε ∧ ContinuousOn F K := by
  exact SmallGammaGeodesics.CC.exists_isCompact_measure_compl_lt_continuousOn hF μ hε

end MeasurableMaps

section GraphLimits

variable {Ω S T : Type*} [MeasurableSpace Ω]
  [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetricSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]

/-- Lemma A.7, graph-limit assertion (p. 102): joint convergence in law to
the graph of a Borel map, with the same first coordinate on the original
probability space for every index, implies convergence in probability.
The prelimit second coordinates need not be functions of the first. -/
theorem lemmaA7_graph_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → S) (X : ℕ → Ω → T) {F : S → T} (hF : Measurable F)
    (h : TendstoInDistribution (fun n ω => (W ω, X n ω)) atTop
      (fun ω => (W ω, F (W ω))) (fun _ => P) P) :
    TendstoInMeasure P X atTop (F ∘ W) := by
  have hW : AEMeasurable W P := measurable_fst.comp_aemeasurable h.aemeasurable_limit
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨K, hK, hKμ, hFK⟩ := lemmaA7_lusin hF (P.map W) (ENNReal.half_pos hε.ne')
  let C : Set (S × T) := {p | p.1 ∈ K ∧ δ ≤ dist p.2 (F p.1)}
  have hCc : IsClosed C := by
    exact (hK.isClosed.preimage continuous_fst).isClosed_le continuousOn_const
      (continuous_dist.continuousOn.comp
        (continuousOn_snd.prodMk (hFK.comp continuousOn_fst (fun _ hx => hx)))
        (fun _ _ => mem_univ _))
  have hCzero : P.map (fun ω => (W ω, F (W ω))) C = 0 := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hCc.measurableSet]
    have hempty : (fun ω => (W ω, F (W ω))) ⁻¹' C = ∅ := by
      ext ω
      simp [C, hδ.not_ge]
    rw [hempty, measure_empty]
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hCc
  change (atTop.limsup fun n => P.map (fun ω => (W ω, X n ω)) C) ≤
    P.map (fun ω => (W ω, F (W ω))) C at hlim
  rw [hCzero] at hlim
  have hev : ∀ᶠ n in atTop, P.map (fun ω => (W ω, X n ω)) C < ε / 2 :=
    eventually_lt_of_limsup_lt (hlim.trans_lt (ENNReal.half_pos hε.ne'))
  filter_upwards [hev] with n hn
  calc
    P {ω | δ ≤ dist (X n ω) ((F ∘ W) ω)} ≤
        P (W ⁻¹' Kᶜ) + P ((fun ω => (W ω, X n ω)) ⁻¹' C) := by
      apply (measure_mono ?_).trans (measure_union_le _ _)
      intro ω hω
      by_cases hωK : W ω ∈ K
      · exact Or.inr ⟨hωK, hω⟩
      · exact Or.inl hωK
    _ = P.map W Kᶜ + P.map (fun ω => (W ω, X n ω)) C := by
      rw [Measure.map_apply_of_aemeasurable hW hK.isClosed.measurableSet.compl,
        Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hCc.measurableSet]
    _ ≤ ε := (ENNReal.add_lt_add hKμ hn).le.trans_eq (ENNReal.add_halves ε)

end GraphLimits

section AnalyticSelection

variable {S T : Type*} [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace T] [PolishSpace T]
  [MeasurableSpace T] [BorelSpace T]

omit [PolishSpace T] [BorelSpace T] in
/-- Lemma A.8 (pp. 102–103): analytic projections and their complements are
measurable in the completion of every finite Borel measure. -/
theorem lemmaA8_analytic_projection {A : Set (S × T)} (hA : AnalyticSet A) :
    ∀ μ : Measure S, IsFiniteMeasure μ →
      NullMeasurableSet (Prod.fst '' A) μ ∧
        NullMeasurableSet (Prod.fst '' A)ᶜ μ := by
  intro μ hμ
  have h := SupercriticalConformalCovariance.Selection.analytic_projection_um hA μ hμ
  exact ⟨h, h.compl⟩

/-- Lemma A.8, Borel projection assertion (pp. 102–103), including analyticity
needed for the failure-event applications in the main text. -/
theorem lemmaA8_borel_projection {A : Set (S × T)} (hA : MeasurableSet A) :
    AnalyticSet (Prod.fst '' A) ∧
      ∀ μ : Measure S, IsFiniteMeasure μ →
        NullMeasurableSet (Prod.fst '' A) μ ∧
          NullMeasurableSet (Prod.fst '' A)ᶜ μ := by
  exact ⟨hA.analyticSet.image_of_continuous continuous_fst,
    lemmaA8_analytic_projection hA.analyticSet⟩

omit [BorelSpace T] in
/-- Lemma A.8, extra Polish witness assertion (p. 103). -/
theorem lemmaA8_closed_witness_projection {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    {C : Set ((S × T) × Z)} (hC : IsClosed C) :
    AnalyticSet (Prod.fst '' C) ∧
      ∀ μ : Measure S, IsFiniteMeasure μ →
        NullMeasurableSet (Prod.fst '' (Prod.fst '' C)) μ ∧
          NullMeasurableSet (Prod.fst '' (Prod.fst '' C))ᶜ μ := by
  have hA := hC.analyticSet.image_of_continuous continuous_fst
  exact ⟨hA, lemmaA8_analytic_projection hA⟩

/-- Lemma A.8, measurable selection (p. 103): a single selector works in every
finite-measure completion. Nonemptiness of the target permits total extension
off the projection; no condition is imposed on its values there. -/
theorem lemmaA8_analytic_selection [Nonempty T] {A : Set (S × T)} (hA : AnalyticSet A) :
    ∃ f : S → T, (∀ x ∈ Prod.fst '' A, (x, f x) ∈ A) ∧
      ∀ μ : Measure S, IsFiniteMeasure μ → NullMeasurable f μ := by
  obtain ⟨f, hf, hm⟩ := SupercriticalConformalCovariance.Selection.analytic_uniformization hA
  exact ⟨f, hf, fun μ hμ s hs => hm s hs μ hμ⟩

/-- Lemma A.8, nonempty-section assertion (p. 103): an analytic relation with
nonempty sections has one selector measurable in every finite-law completion.
This form also covers empty source and target spaces. -/
theorem lemmaA8_selection {A : Set (S × T)} (hA : AnalyticSet A)
    (hsections : ∀ x : S, ∃ y : T, (x, y) ∈ A) :
    ∃ f : S → T, (∀ x, (x, f x) ∈ A) ∧
      ∀ μ : Measure S, IsFiniteMeasure μ → NullMeasurable f μ := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨fun x => isEmptyElim x, ?_, ?_⟩
    · intro x
      exact isEmptyElim x
    · intro μ _
      exact (measurable_of_empty _).nullMeasurable
  · let : Nonempty T := ⟨Classical.choose (hsections (Classical.choice hS))⟩
    obtain ⟨f, hf, hm⟩ := lemmaA8_analytic_selection hA
    refine ⟨f, fun x => hf x ?_, hm⟩
    obtain ⟨y, hy⟩ := hsections x
    exact ⟨(x, y), hy, rfl⟩

/-- Lemma A.8, selection from a Borel relation (p. 103). -/
theorem lemmaA8_borel_selection [Nonempty T] {A : Set (S × T)} (hA : MeasurableSet A) :
    ∃ f : S → T, (∀ x ∈ Prod.fst '' A, (x, f x) ∈ A) ∧
      ∀ μ : Measure S, IsFiniteMeasure μ → NullMeasurable f μ := by
  exact lemmaA8_analytic_selection hA.analyticSet

/-- Lemma A.8, selection with an additional Polish witness (p. 103). -/
theorem lemmaA8_closed_witness_selection [Nonempty T]
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    {C : Set ((S × T) × Z)} (hC : IsClosed C) :
    ∃ f : S → T,
      (∀ x ∈ Prod.fst '' (Prod.fst '' C), ∃ z : Z, ((x, f x), z) ∈ C) ∧
      ∀ μ : Measure S, IsFiniteMeasure μ → NullMeasurable f μ := by
  obtain ⟨f, hf, hm⟩ :=
    lemmaA8_analytic_selection (hC.analyticSet.image_of_continuous continuous_fst)
  refine ⟨f, ?_, hm⟩
  intro x hx
  obtain ⟨⟨p, z⟩, hz, hp⟩ := hf x hx
  exact ⟨z, hp ▸ hz⟩

/-- Lemmas A.7–A.8, as used at text line 4369: under a fixed finite input law,
a universally measurable analytic selector has a Borel version selecting almost
everywhere on the projection. -/
theorem lemmaA8_selection_borel_version [Nonempty T] {A : Set (S × T)}
    (hA : AnalyticSet A) (μ : Measure S) [IsFiniteMeasure μ] :
    ∃ f : S → T, Measurable f ∧
      ∀ᵐ x ∂μ, x ∈ Prod.fst '' A → (x, f x) ∈ A := by
  obtain ⟨f, hf, hm⟩ := lemmaA8_analytic_selection hA
  obtain ⟨g, hg, hfg⟩ := lemmaA7_borel_version (hm μ inferInstance)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hfg] with x hx
  simpa only [← hx] using hf x

end AnalyticSelection

end PositiveQMetric.Appendix

#print axioms PositiveQMetric.Appendix.lemmaA7_borel_version
#print axioms PositiveQMetric.Appendix.lemmaA7_lusin
#print axioms PositiveQMetric.Appendix.lemmaA7_graph_limit
#print axioms PositiveQMetric.Appendix.lemmaA8_analytic_projection
#print axioms PositiveQMetric.Appendix.lemmaA8_borel_projection
#print axioms PositiveQMetric.Appendix.lemmaA8_closed_witness_projection
#print axioms PositiveQMetric.Appendix.lemmaA8_analytic_selection
#print axioms PositiveQMetric.Appendix.lemmaA8_selection
#print axioms PositiveQMetric.Appendix.lemmaA8_borel_selection
#print axioms PositiveQMetric.Appendix.lemmaA8_closed_witness_selection
#print axioms PositiveQMetric.Appendix.lemmaA8_selection_borel_version
