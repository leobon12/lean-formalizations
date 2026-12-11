import Mathlib.Topology.Order.Compact
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Compact coordinate fibers and their literal minima

SV-06.2, (6.1), Lemma 6.1, paper pp. 25–26, text lines 1352–1384.
The level carrier is the actual coordinate image, so every fiber is nonempty.
The minimum is the literal real infimum, characterized by attainment below.
Compact projection proves lower semicontinuity jointly in a continuous density
and the coordinate level, including horizontal segments and exceptional levels.
-/

noncomputable section

open Set MeasureTheory Topology

namespace PositiveQMetric

/-- The minimum in (6.1), on its exact nonempty-fiber carrier. -/
def sectionMinimum {E : Type*} (A : Set E) (coord : E → ℝ) (Z : E → ℝ)
    (t : coord '' A) : ℝ := sInf (Z '' (A ∩ coord ⁻¹' {t.val}))

section CompactFibers

variable {E : Type*} [TopologicalSpace E] [T2Space E]
variable {A : Set E} {coord Z : E → ℝ}

theorem sectionFiber_nonempty (t : coord '' A) : (A ∩ coord ⁻¹' {t.val}).Nonempty := by
  obtain ⟨x, hx, hxt⟩ := t.property
  exact ⟨x, hx, hxt⟩

theorem isCompact_sectionFiber (hA : IsCompact A) (hcoord : Continuous coord)
    (t : coord '' A) : IsCompact (A ∩ coord ⁻¹' {t.val}) :=
  hA.inter_right (isClosed_singleton.preimage hcoord)

/-- Every section has an attained minimum, not merely an infimum. -/
theorem exists_sectionMinimum (hA : IsCompact A) (hcoord : Continuous coord)
    (hZ : ContinuousOn Z A) (t : coord '' A) :
    ∃ x ∈ A, coord x = t.val ∧ Z x = sectionMinimum A coord Z t := by
  obtain ⟨x, hx, heq⟩ := (isCompact_sectionFiber hA hcoord t).exists_sInf_image_eq
    (sectionFiber_nonempty t) (hZ.mono inter_subset_left)
  exact ⟨x, hx.1, hx.2, heq.symm⟩

theorem sectionMinimum_le (hA : IsCompact A) (hcoord : Continuous coord)
    (hZ : ContinuousOn Z A) (t : coord '' A) {x : E}
    (hx : x ∈ A) (hxt : coord x = t.val) : sectionMinimum A coord Z t ≤ Z x := by
  apply csInf_le
  · exact ((isCompact_sectionFiber hA hcoord t).image_of_continuousOn
      (hZ.mono inter_subset_left)).bddBelow
  · exact ⟨x, ⟨hx, hxt⟩, rfl⟩

theorem le_sectionMinimum (hA : IsCompact A) (hcoord : Continuous coord)
    (hZ : ContinuousOn Z A) (t : coord '' A) {c : ℝ}
    (hc : ∀ x ∈ A, coord x = t.val → c ≤ Z x) : c ≤ sectionMinimum A coord Z t := by
  obtain ⟨x, hx, hxt, heq⟩ := exists_sectionMinimum hA hcoord hZ t
  rw [← heq]
  exact hc x hx hxt

theorem sectionMinimum_nonneg (hA : IsCompact A) (hcoord : Continuous coord)
    (hZ : ContinuousOn Z A) (hZ0 : ∀ x ∈ A, 0 ≤ Z x) (t : coord '' A) :
    0 ≤ sectionMinimum A coord Z t :=
  le_sectionMinimum hA hcoord hZ t fun x hx _ => hZ0 x hx

theorem sectionMinimum_le_bound (hA : IsCompact A) (hcoord : Continuous coord)
    (hZ : ContinuousOn Z A) {M : ℝ} (hM : ∀ x ∈ A, Z x ≤ M)
    (t : coord '' A) : sectionMinimum A coord Z t ≤ M := by
  obtain ⟨x, hx, _, heq⟩ := exists_sectionMinimum hA hcoord hZ t
  rw [← heq]
  exact hM x hx

end CompactFibers

section JointMeasurability

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
variable {A : Set E} {coord : E → ℝ}

/-- Compact projection gives joint lower semicontinuity of the attained fiber minimum. -/
theorem lowerSemicontinuous_sectionMinimum (hA : IsCompact A) (hcoord : Continuous coord) :
    LowerSemicontinuous (fun p : C(E, ℝ) × (coord '' A) =>
      sectionMinimum A coord p.1 p.2) := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  let S : Set ((C(E, ℝ) × (coord '' A)) × A) :=
    {p | coord p.2.val = p.1.2.val ∧ p.1.1 p.2.val ≤ c}
  have hS : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_eq (hcoord.comp (continuous_subtype_val.comp continuous_snd))
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    · have heval : Continuous (fun p : (C(E, ℝ) × (coord '' A)) × A =>
          p.1.1 p.2.val) := by
        exact continuous_eval.comp
          ((show Continuous (fun p : (C(E, ℝ) × (coord '' A)) × A => p.1.1) from
            continuous_fst.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))
      exact isClosed_le heval continuous_const
  have himage : Prod.fst '' S =
      (fun p : C(E, ℝ) × (coord '' A) => sectionMinimum A coord p.1 p.2) ⁻¹' Iic c := by
    ext p
    constructor
    · rintro ⟨⟨q, x⟩, hx, rfl⟩
      exact (sectionMinimum_le hA hcoord q.1.continuous.continuousOn q.2
        x.property hx.1).trans hx.2
    · intro hp
      obtain ⟨x, hx, hxt, heq⟩ := exists_sectionMinimum hA hcoord
        p.1.continuous.continuousOn p.2
      exact ⟨(p, ⟨x, hx⟩), ⟨hxt, heq.trans_le hp⟩, rfl⟩
  rw [← himage]
  exact isClosedMap_fst_of_compactSpace S hS

variable [MeasurableSpace E] [BorelSpace E]
variable [MeasurableSpace C(E, ℝ)] [BorelSpace C(E, ℝ)]

theorem measurable_sectionMinimum (hA : IsCompact A) (hcoord : Continuous coord) :
    Measurable (fun p : C(E, ℝ) × (coord '' A) => sectionMinimum A coord p.1 p.2) :=
  (lowerSemicontinuous_sectionMinimum hA hcoord).measurable

/-- Random continuous barriers give jointly measurable section minima. -/
theorem measurable_random_sectionMinimum {Ω : Type*} [MeasurableSpace Ω]
    (hA : IsCompact A) (hcoord : Continuous coord) (Zr : Ω → C(E, ℝ))
    (hZr : Measurable Zr) :
    Measurable (fun p : Ω × (coord '' A) =>
      sectionMinimum A coord ((Zr p.1) : E → ℝ) p.2) := by
  have hpair : Measurable (fun p : Ω × (coord '' A) => (Zr p.1, p.2)) :=
    (hZr.comp measurable_fst).prodMk measurable_snd
  have hcomp := (measurable_sectionMinimum hA hcoord).comp hpair
  exact hcomp


end JointMeasurability

end PositiveQMetric

#print axioms PositiveQMetric.exists_sectionMinimum
#print axioms PositiveQMetric.lowerSemicontinuous_sectionMinimum
#print axioms PositiveQMetric.measurable_random_sectionMinimum
