import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Constant-speed geodesics and their occupation measures

SV-15.2, Proposition 13.10, paper pp. 60–62, text lines 3266–3275.
The metric is the project's extended metric; continuity of a curve below is
in the ambient topology. Unit-interval volume is precisely Lebesgue measure
restricted to `[0,1]`, transported to the subtype.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- The source's finite positive constant-speed geodesic on `[0,1]`.
The distance identity supplies metric continuity as well as ambient continuity. -/
def IsConstantSpeedGeodesic {X : Type*} [TopologicalSpace X]
    (D : ExtMetric X) (p q : X) (P : C(unitInterval, X)) (L : ℝ≥0) : Prop :=
  0 < L ∧ P 0 = p ∧ P 1 = q ∧
    ∀ s t, D (P s, P t) = (L : ℝ≥0∞) * ENNReal.ofReal |(s : ℝ) - t|

/-- Spatial occupation, with total mass equal to the geodesic length. -/
def occupation {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : C(unitInterval, X)) (L : ℝ≥0) : Measure X :=
  (L : ℝ≥0∞) • Measure.map P volume

/-- The endpoint triangle inequality upgrades a speed upper bound to equality.
No continuity of the distance in the ambient topology is used. -/
theorem constantSpeed_of_speedBound {X : Type*} [TopologicalSpace X]
    (D : ExtMetric X) (p q : X) (P : C(unitInterval, X)) (L : ℝ≥0)
    (hL : 0 < L) (h0 : P 0 = p) (h1 : P 1 = q)
    (hend : D (p, q) = L)
    (hb : ∀ s t, D (P s, P t) ≤ (L : ℝ≥0∞) * ENNReal.ofReal |(s : ℝ) - t|) :
    IsConstantSpeedGeodesic D p q P L := by
  have hfin (s t : unitInterval) : D (P s, P t) ≠ ∞ :=
    ne_of_lt ((hb s t).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
  have hr (s t : unitInterval) : (D (P s, P t)).toReal ≤ (L : ℝ) * |(s : ℝ) - t| := by
    have h := ENNReal.toReal_mono (by finiteness) (hb s t)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (abs_nonneg _)] using h
  have hord (s t : unitInterval) (hst : s ≤ t) :
      D (P s, P t) = (L : ℝ≥0∞) * ENNReal.ofReal |(s : ℝ) - t| := by
    apply le_antisymm (hb s t)
    apply (ENNReal.toReal_le_toReal (by finiteness) (hfin s t)).mp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    have ht := (D.triangle (P 0) (P s) (P 1)).trans
      (add_le_add le_rfl (D.triangle (P s) (P t) (P 1)))
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin 0 s, ENNReal.add_ne_top.mpr ⟨hfin s t, hfin t 1⟩⟩) ht
    have hend' : D (P 0, P 1) = L := by simpa only [h0, h1] using hend
    rw [hend', ENNReal.coe_toReal,
      ENNReal.toReal_add (hfin 0 s) (ENNReal.add_ne_top.mpr ⟨hfin s t, hfin t 1⟩),
      ENNReal.toReal_add (hfin s t) (hfin t 1)] at htr
    have hs := hr 0 s
    have ht' := hr t 1
    have hmid := hr s t
    change (D (P 0, P s)).toReal ≤ (L : ℝ) * |(0 : ℝ) - s| at hs
    simp only [zero_sub, abs_neg, abs_of_nonneg s.2.1] at hs
    change (D (P t, P 1)).toReal ≤ (L : ℝ) * |(t : ℝ) - 1| at ht'
    rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)] at ht'
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ t from hst))] at hmid ⊢
    nlinarith
  refine ⟨hL, h0, h1, fun s t => ?_⟩
  rcases le_total s t with hst | hts
  · exact hord s t hst
  · rw [D.comm, abs_sub_comm]
    exact hord t s hts

theorem IsConstantSpeedGeodesic.injective {X : Type*} [TopologicalSpace X]
    {D : ExtMetric X} {p q : X} {P : C(unitInterval, X)} {L : ℝ≥0}
    (h : IsConstantSpeedGeodesic D p q P L) : Function.Injective P := by
  intro s t hst
  have hz : (L : ℝ≥0∞) * ENNReal.ofReal |(s : ℝ) - t| = 0 := by
    rw [← h.2.2.2 s t, hst, D.self]
  have hL : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.1.ne'
  have ht : |(s : ℝ) - t| ≤ 0 := ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hL)
  apply Subtype.ext
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))

section Occupation
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (P : C(unitInterval, X)) (L : ℝ≥0)

@[simp] theorem occupation_univ : occupation P L univ = (L : ℝ≥0∞) := by
  simp [occupation, Measure.map_apply P.continuous.measurable MeasurableSet.univ]

instance occupation_isFiniteMeasure : IsFiniteMeasure (occupation P L) :=
  ⟨by simp⟩

theorem occupation_compl_range [T2Space X] : occupation P L (range P)ᶜ = 0 := by
  have hc : IsCompact (range P) := isCompact_range P.continuous
  rw [occupation, Measure.smul_apply, Measure.map_apply P.continuous.measurable
    hc.isClosed.measurableSet.compl]
  have he : P ⁻¹' (range P)ᶜ = ∅ := by ext t; simp
  rw [he, measure_empty, smul_eq_mul, mul_zero]

theorem occupation_compact_support [T2Space X] :
    ∃ K : Set X, IsCompact K ∧ occupation P L Kᶜ = 0 :=
  ⟨range P, isCompact_range P.continuous, occupation_compl_range P L⟩

theorem occupation_nullSingletonClass [T1Space X] (hP : Function.Injective P) :
    NullSingletonClass (occupation P L) := by
  refine ⟨fun x => ?_⟩
  rw [occupation, Measure.smul_apply, Measure.map_apply P.continuous.measurable
    (measurableSet_singleton x)]
  have hs : (P ⁻¹' {x}).Subsingleton := by
    intro s hs t ht
    exact hP ((mem_singleton_iff.mp hs).trans (mem_singleton_iff.mp ht).symm)
  rw [hs.measure_zero volume, smul_eq_mul, mul_zero]

/-- Pushforward integration for every Borel real test, including bounded
continuous tests used to measure the random occupation measure. -/
theorem integral_occupation (f : X → ℝ) (hf : StronglyMeasurable f) :
    ∫ x, f x ∂occupation P L = (L : ℝ) * ∫ t, f (P t) ∂(volume : Measure unitInterval) := by
  rw [occupation, integral_smul_measure, integral_map_of_stronglyMeasurable
    P.continuous.measurable hf]
  simp

end Occupation

section RandomOccupation
variable {Z X : Type*} [MeasurableSpace Z] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (P : Z → C(unitInterval, X)) (L : Z → ℝ≥0)
  (hP : Measurable (fun zt : Z × unitInterval => P zt.1 zt.2)) (hL : Measurable L)

include hP hL

/-- Jointly measurable curves have measurable occupation of every Borel cell. -/
theorem measurable_occupation_apply (U : Set X) (hU : MeasurableSet U) :
    Measurable (fun z => occupation (P z) (L z) U) := by
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (hP hU)
  have he : (fun z => occupation (P z) (L z) U) =
      fun z => (L z : ℝ≥0∞) * volume ((fun t => P z t) ⁻¹' U) := by
    funext z
    rw [occupation, Measure.smul_apply,
      Measure.map_apply (P z).continuous.measurable hU, smul_eq_mul]
  rw [he]
  exact hL.coe_nnreal_ennreal.mul hm

/-- In particular, the random spatial measure is measurable for its evaluation
sigma field. This applies simultaneously to any countable family of cells. -/
theorem measurable_occupation : Measurable (fun z => occupation (P z) (L z)) :=
  Measure.measurable_of_measurable_coe _ (fun U hU =>
    measurable_occupation_apply P L hP hL U hU)

/-- The integral of every bounded continuous spatial test is measurable. -/
theorem measurable_integral_occupation (f : X → ℝ) (hf : Continuous f) :
    Measurable (fun z => ∫ x, f x ∂occupation (P z) (L z)) := by
  have hm : Measurable (fun zt : Z × unitInterval => f (P zt.1 zt.2)) :=
    hf.measurable.comp hP
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure unitInterval))
  have he : (fun z => ∫ x, f x ∂occupation (P z) (L z)) =
      fun z => (L z : ℝ) * ∫ t, f (P z t) ∂(volume : Measure unitInterval) := by
    funext z
    exact integral_occupation (P z) (L z) f hf.stronglyMeasurable
  rw [he]
  exact hL.coe_nnreal_real.mul hi.measurable

end RandomOccupation

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.IsConstantSpeedGeodesic.injective
#print axioms PositiveQMetric.S15.occupation_univ
#print axioms PositiveQMetric.S15.occupation_compact_support
#print axioms PositiveQMetric.S15.occupation_nullSingletonClass
#print axioms PositiveQMetric.S15.integral_occupation
