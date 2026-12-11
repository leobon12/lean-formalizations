import PositiveQMetric.S20.S20CoreDefs
import PositiveQMetric.Appendix.A78
import HigherDimLQGMetric.Field.StandardBorel

/-!
# S20c-BallMarks (1/3): A.8 selection on the recentred local field

Paper: Lemma 13.39's proof, text 4770–4772 ("Mark curves can be retained by a universally
measurable selector … Under the local law take a Borel version of this selector").

`s20cb_local_selection`: for a Borel relation `R ⊆ Distribution × T` (`T` Polish) and a Borel set
`G` of fields, A.8 (`Appendix.lemmaA8_analytic_selection`) applied to the analytic image of
`R ∩ (G × T)` under `(g, τ) ↦ (e24Recentered V 0 1 g, τ)` gives a selector on the standard Borel
space `DistOn V` of recentred local fields. Composed with `e24Recentered V 0 1`, the selected value
is literally a function of the field modulo constants on `V` (locality for every field, not only
almost surely), and it agrees almost surely with a Borel version (Lemma A.7,
`Appendix.lemmaA7_borel_version`, under the pushed-forward law). The projection is replaced by a
Borel set in the same way (`Appendix.lemmaA8_analytic_projection`).

See `planning/reports/S20c-BallMarks.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {p : Parameters}


/-- The recentred local field is a Borel function of the field. -/
theorem s20cb_measurable_e24Recentered (V : TopologicalSpace.Opens (Space p.d)) :
    Measurable (e24Recentered (d := p.d) V 0 1) :=
  (measurable_restrictTo V).comp
    (Measurable.addConst measurable_id (measurable_sphereAvg_left 1 0).neg)

/-- **Local A.8 selection.** For a Borel relation `R` between fields and a Polish space `T` and a
Borel set `G` of fields, there is a selector `f` on the recentred local fields `DistOn V`: whenever
the recentred local field of some `g ∈ G` with a nonempty `R`-section is `φ`, the selected value
`f φ` lies in the `R`-section of some `g' ∈ G` with the same recentred local field. The selector
and the projection agree almost surely with Borel versions. -/
theorem s20cb_local_selection {T : Type} [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T]
    [BorelSpace T] [Nonempty T] (V : TopologicalSpace.Opens (Space p.d))
    {R : Set (Distribution p.d × T)} (hR : MeasurableSet R)
    {G : Set (Distribution p.d)} (hG : MeasurableSet G) :
    ∃ (f f' : DistOn V → T) (P B : Set (DistOn V)), Measurable f' ∧ MeasurableSet B ∧
      (∀ g ∈ G, ∀ τ, (g, τ) ∈ R → e24Recentered V 0 1 g ∈ P) ∧
      (∀ φ ∈ P, ∃ g ∈ G, e24Recentered V 0 1 g = φ ∧ (g, f φ) ∈ R) ∧
      ∀ᵐ g ∂normLGFLaw p.d, f (e24Recentered V 0 1 g) = f' (e24Recentered V 0 1 g) ∧
        (e24Recentered V 0 1 g ∈ P ↔ e24Recentered V 0 1 g ∈ B) := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have : IsProbabilityMeasure (normLGFLaw p.d) := (s21_normLGFLaw_isLGFPlusCont hd2).1
  set e := e24Recentered (d := p.d) V 0 1 with he_def
  have he : Measurable e := s20cb_measurable_e24Recentered V
  let U := upgradeStandardBorel (DistOn V)
  let _ : TopologicalSpace (DistOn V) := U.toTopologicalSpace
  have : PolishSpace (DistOn V) := U.toPolishSpace
  have : BorelSpace (DistOn V) := U.toBorelSpace
  set A : Set (DistOn V × T) :=
    (fun x : Distribution p.d × T => (e x.1, x.2)) '' (R ∩ G ×ˢ univ) with hA_def
  have hA : AnalyticSet A :=
    MeasurableSet.analyticSet_image (hR.inter (hG.prod MeasurableSet.univ))
      ((he.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨f, hf, hfm⟩ := Appendix.lemmaA8_analytic_selection hA
  set ν : Measure (DistOn V) := (normLGFLaw p.d).map e with hν
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  obtain ⟨f', hf'm, hff'⟩ := Appendix.lemmaA7_borel_version (hfm ν inferInstance)
  have hP : NullMeasurableSet (Prod.fst '' A) ν :=
    (Appendix.lemmaA8_analytic_projection hA ν inferInstance).1
  refine ⟨f, f', Prod.fst '' A, toMeasurable ν (Prod.fst '' A), hf'm,
    measurableSet_toMeasurable _ _, ?_, ?_, ?_⟩
  · intro g hg τ hτ
    exact ⟨(e g, τ), ⟨(g, τ), ⟨hτ, hg, trivial⟩, rfl⟩, rfl⟩
  · intro φ hφ
    obtain ⟨⟨g, τ⟩, ⟨hgR, hgG, -⟩, hgeq⟩ := hf φ hφ
    simp only [Prod.mk.injEq] at hgeq
    obtain ⟨h1, h2⟩ := hgeq
    refine ⟨g, hgG, h1, ?_⟩
    rw [← h2]
    exact hgR
  · have h1 : ∀ᵐ g ∂normLGFLaw p.d, f (e g) = f' (e g) := ae_of_ae_map he.aemeasurable hff'
    have h2 : ∀ᵐ g ∂normLGFLaw p.d,
        (e g ∈ Prod.fst '' A ↔ e g ∈ toMeasurable ν (Prod.fst '' A)) := by
      have hae : toMeasurable ν (Prod.fst '' A) =ᵐ[ν] Prod.fst '' A := hP.toMeasurable_ae_eq
      have := ae_of_ae_map he.aemeasurable hae
      filter_upwards [this] with g hg
      exact (Iff.of_eq hg).symm
    filter_upwards [h1, h2] with g hg1 hg2
    exact ⟨hg1, hg2⟩
end PositiveQMetric
