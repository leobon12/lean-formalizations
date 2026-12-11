import PositiveQMetric.S06.SectionMinimum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The literal averaged section penalty

SV-06.2, definition (6.1), paper p. 25, text lines 1352–1368.
Integration on the closed interval subtype uses the canonical pullback of
Lebesgue measure. It has total mass `b-a` for `a≤b`. Thus this definition
is exactly the normalized interval integral and has no empty-fiber branch.
-/

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Lebesgue measure on the actual coordinate interval. -/
def sectionLevelMeasure (a b : ℝ) : Measure (Icc a b) :=
  (volume : Measure ℝ).comap Subtype.val

theorem sectionLevelMeasure_univ (a b : ℝ) :
    sectionLevelMeasure a b univ = ENNReal.ofReal (b - a) := by
  rw [sectionLevelMeasure,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  simp only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq, Real.volume_Icc]

instance (a b : ℝ) : IsFiniteMeasure (sectionLevelMeasure a b) :=
  ⟨by rw [sectionLevelMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The literal normalized integral in (6.1). Coverage is part of its source carrier. -/
def sectionPenalty {E : Type*} (A : Set E) (coord Z : E → ℝ)
    (a b : ℝ) (hcover : Icc a b ⊆ coord '' A) : ℝ :=
  (b - a)⁻¹ * ∫ t : Icc a b,
    sectionMinimum A coord Z ⟨t.val, hcover t.property⟩ ∂sectionLevelMeasure a b

section Properties

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
variable [MeasurableSpace E] [BorelSpace E]
variable {A : Set E} {coord Z : E → ℝ} {a b : ℝ}

theorem measurable_sectionMinimum_interval (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : Continuous Z)
    (hcover : Icc a b ⊆ coord '' A) :
    Measurable (fun t : Icc a b =>
      sectionMinimum A coord Z ⟨t.val, hcover t.property⟩) := by
  have ht : Measurable (fun t : Icc a b =>
      (⟨t.val, hcover t.property⟩ : coord '' A)) :=
    measurable_subtype_coe.subtype_mk
  have hp : Measurable (fun t : Icc a b =>
      ((⟨Z, hZ⟩ : C(E, ℝ)), (⟨t.val, hcover t.property⟩ : coord '' A))) :=
    measurable_const.prodMk ht
  have hcomp := (measurable_sectionMinimum hA hcoord).comp hp
  exact hcomp

/-- Finite-cutoff section minima are integrable on their whole interval. -/
theorem integrable_sectionMinimum_interval (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : Continuous Z)
    (hcover : Icc a b ⊆ coord '' A) :
    Integrable (fun t : Icc a b =>
      sectionMinimum A coord Z ⟨t.val, hcover t.property⟩) (sectionLevelMeasure a b) := by
  obtain ⟨M, hM⟩ := hA.bddAbove_image hZ.norm.continuousOn
  apply Integrable.of_bound
    (measurable_sectionMinimum_interval hA hcoord hZ hcover).aestronglyMeasurable M
  apply Filter.Eventually.of_forall
  intro t
  obtain ⟨x, hx, _, heq⟩ := exists_sectionMinimum hA hcoord hZ.continuousOn
    ⟨t.val, hcover t.property⟩
  rw [← heq]
  exact hM (mem_image_of_mem (fun x => ‖Z x‖) hx)

theorem sectionPenalty_nonneg (hab : a < b) (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : Continuous Z) (hZ0 : ∀ x ∈ A, 0 ≤ Z x)
    (hcover : Icc a b ⊆ coord '' A) : 0 ≤ sectionPenalty A coord Z a b hcover := by
  apply mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le)
  apply integral_nonneg
  intro t
  exact sectionMinimum_nonneg hA hcoord hZ.continuousOn hZ0 _

/-- A common compact bound on the barrier also bounds its averaged penalty. -/
theorem sectionPenalty_le_bound (hab : a < b) (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : Continuous Z) {M : ℝ}
    (hM : ∀ x ∈ A, Z x ≤ M) (hcover : Icc a b ⊆ coord '' A) :
    sectionPenalty A coord Z a b hcover ≤ M := by
  have hmin := integrable_sectionMinimum_interval hA hcoord hZ hcover
  have hle : (∫ t : Icc a b,
      sectionMinimum A coord Z ⟨t.val, hcover t.property⟩ ∂sectionLevelMeasure a b) ≤
        ∫ _t : Icc a b, M ∂sectionLevelMeasure a b :=
    integral_mono hmin (integrable_const M)
      (fun t => sectionMinimum_le_bound hA hcoord hZ.continuousOn hM _)
  unfold sectionPenalty
  apply (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sub_pos.mpr hab).le)).trans_eq
  rw [integral_const, Measure.real, sectionLevelMeasure_univ,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul]
  field_simp [(sub_pos.mpr hab).ne']

/-- The real penalty equals the normalized nonnegative integral used in reverse Fatou. -/
theorem sectionPenalty_eq_toReal_lintegral (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : Continuous Z) (hZ0 : ∀ x ∈ A, 0 ≤ Z x)
    (hcover : Icc a b ⊆ coord '' A) :
    sectionPenalty A coord Z a b hcover = (b - a)⁻¹ *
      (∫⁻ t : Icc a b, ENNReal.ofReal
        (sectionMinimum A coord Z ⟨t.val, hcover t.property⟩)
          ∂sectionLevelMeasure a b).toReal := by
  unfold sectionPenalty
  congr 1
  apply integral_eq_lintegral_of_nonneg_ae
  · exact Filter.Eventually.of_forall fun t =>
      sectionMinimum_nonneg hA hcoord hZ.continuousOn hZ0 _
  · exact (measurable_sectionMinimum_interval hA hcoord hZ hcover).aestronglyMeasurable

/-- Parameterized integration proves sample measurability of (6.1). -/
theorem measurable_random_sectionPenalty {Ω : Type*} [MeasurableSpace Ω]
    (hA : IsCompact A) (hcoord : Continuous coord) (Zr : Ω → C(E, ℝ))
    (hZr : Measurable Zr) (hcover : Icc a b ⊆ coord '' A) :
    Measurable (fun ω => sectionPenalty A coord (Zr ω) a b hcover) := by
  have ht : Measurable (fun t : Icc a b =>
      (⟨t.val, hcover t.property⟩ : coord '' A)) :=
    measurable_subtype_coe.subtype_mk
  have harg : Measurable (fun p : Ω × Icc a b =>
      (p.1, (⟨p.2.val, hcover p.2.property⟩ : coord '' A))) :=
    measurable_fst.prodMk (ht.comp measurable_snd)
  have hcomp := (measurable_random_sectionMinimum hA hcoord Zr hZr).comp harg
  have hint := hcomp.stronglyMeasurable.integral_prod_right'
    (ν := sectionLevelMeasure a b)
  exact measurable_const.mul hint.measurable

end Properties

end PositiveQMetric

#print axioms PositiveQMetric.integrable_sectionMinimum_interval
#print axioms PositiveQMetric.sectionPenalty_nonneg
#print axioms PositiveQMetric.sectionPenalty_le_bound
#print axioms PositiveQMetric.sectionPenalty_eq_toReal_lintegral
#print axioms PositiveQMetric.measurable_random_sectionPenalty
