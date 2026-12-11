import PositiveQMetric.Prelim.E24CappedLabels
import PositiveQMetric.S13.LocalVersion
import HigherDimLQGMetric.Events.Locality
import HigherDimLQGMetric.Field.StandardBorel

/-!
# E-24: local versions of field events (round 4, ASM-5 field 6)

A null-measurable event of the pinned field that is constant on the fibres of the field's
restriction to an open set `V` **modulo additive constants** (recentred by its sphere average
on a sphere inside `J ⊇ V`) is a.e. equal to an event measurable for
`restrictionSigma id J`, the σ-field of the field on `J` modulo constants.

Proof: `exists_measurable_recentered_restrict` (HigherDimLQGMetric) gives a version `G` of the
recentred restriction measurable for that σ-field. Lemma A.8's selection, packaged in
`S13.local_version_of_fiber_const`, turns fibre-constancy on a conull Borel set into a version
measurable for `comap G`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- The pinned field restricted to `V`, recentred by its sphere average on `sphere z ρ`. -/
def e24Recentered {d : ℕ} (V : TopologicalSpace.Opens (Space d)) (z : Space d) (ρ : ℝ)
    (h : Distribution d) : HigherDimLQGMetric.DistOn V :=
  HigherDimLQGMetric.restrictTo V
    (HigherDimLQGMetric.addConst h (-HigherDimLQGMetric.sphereAvg h ρ z))

/-- **Local version of a fibre-constant field event.** -/
theorem e24_localVersion_of_fiber (p : Parameters) {J V : TopologicalSpace.Opens (Space p.d)}
    (hVJ : V ≤ J) (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) (hSJ : Metric.sphere z ρ ⊆ J)
    (Ev : Set (Distribution p.d)) (hEv : NullMeasurableSet Ev (i11Law p))
    (Good : Distribution p.d → Prop) (hGood : ∀ᵐ h ∂i11Law p, Good h)
    (hfib : ∀ h h', Good h → Good h' → e24Recentered V z ρ h = e24Recentered V z ρ h' →
      (h ∈ Ev ↔ h' ∈ Ev)) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F ∧
      Ev =ᵐ[i11Law p] F := by
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hh := (i11_isNormalizedLGF_id p).1
  obtain ⟨G, hGm, hGeq⟩ := HigherDimLQGMetric.exists_measurable_recentered_restrict hd hh
    V J hVJ z hρ hSJ
  have hGamb : Measurable G := hGm.mono (restrictionSigma_le_ambient hh.measurable J) le_rfl
  set Ev' := toMeasurable (i11Law p) Ev with hEv'
  have hEv'm : MeasurableSet Ev' := measurableSet_toMeasurable _ _
  have hEvae : Ev' =ᵐ[i11Law p] Ev := hEv.toMeasurable_ae_eq
  -- the conull set of good points
  let T : Set (Distribution p.d) :=
    {h | Good h ∧ G h = e24Recentered V z ρ h ∧ (h ∈ Ev' ↔ h ∈ Ev)}
  have hT : ∀ᵐ h ∂i11Law p, h ∈ T := by
    filter_upwards [hGood, hGeq, hEvae] with h h1 h2 h3
    exact ⟨h1, h2, Iff.of_eq (congrArg (fun s : Prop => s) h3)⟩
  set S := (toMeasurable (i11Law p) Tᶜ)ᶜ with hSdef
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hST : S ⊆ T := by
    intro h hS
    by_contra hT'
    exact hS (subset_toMeasurable _ _ hT')
  have hSae : ∀ᵐ h ∂i11Law p, h ∈ S := by
    have hnull : i11Law p (toMeasurable (i11Law p) Tᶜ) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 hT
    exact measure_eq_zero_iff_ae_notMem.1 hnull |>.mono fun h hh => hh
  let f : Distribution p.d → ℝ := Ev'.indicator 1
  have hf : Measurable f := measurable_one.indicator hEv'm
  have hconst : ∀ a ∈ S, ∀ a' ∈ S, G a = G a' → f a = f a' := by
    intro a ha a' ha' hGaa
    obtain ⟨hga, hGa, hea⟩ := hST ha
    obtain ⟨hga', hGa', hea'⟩ := hST ha'
    have hiff : a ∈ Ev' ↔ a' ∈ Ev' := by
      rw [hea, hea']
      exact hfib a a' hga hga' (hGa.symm.trans (hGaa.trans hGa'))
    by_cases hm : a ∈ Ev'
    · simp [f, indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]
    · simp [f, indicator_of_notMem hm, indicator_of_notMem (fun h => hm (hiff.2 h))]
  obtain ⟨Y, hYm, hYf⟩ := S13.local_version_of_fiber_const (i11Law p) G hGamb f hf hSm hSae
    hconst
  refine ⟨Y ⁻¹' {1}, ?_, ?_⟩
  · exact (hGm.comap_le) _ (hYm (measurableSet_singleton 1))
  · filter_upwards [hYf, hEvae] with h hY hE
    have : (h ∈ Ev) = (h ∈ Y ⁻¹' {1}) := by
      rw [← hE]
      simp only [mem_preimage, mem_singleton_iff, hY, f]
      by_cases hm : h ∈ Ev'
      · simp [hm]
      · simp [hm]
    exact this

end PositiveQMetric
