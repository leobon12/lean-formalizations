import StrongConfluence.StatementCheckCanonical
import HigherDimLQGMetric.LGF.Exists
import PositiveQMetric.S07.Final

/-!
# The pinned field (`Space d`, every `d ≥ 1`)

* `exists_isPinnedField`: for every pin there is a pinned field; `nonempty_pin`: pins exist.
* `law_unique`: its law is determined by the pin. So the hypotheses (M1) to (M3) are about one law on the space of distributions, and "almost surely" may be read on that space: `ae_of_canonical`.
* `isPinnedField_repin`: subtracting `(h,ρ')` from a whole-space field pins it by `ρ'`.
* `isPinnedField_similar`: the field `h(z+r·) - m` on the right of the scaling rule (M3) is pinned by the same `ρ`, so (M3) evaluates `D` only where (M1) speaks about it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsWholeSpaceLGF affineComp)
open scoped Distributions ENNReal

namespace StrongConfluence.Pin

variable {d : ℕ}

theorem field_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} : IsWholeSpaceField h P ↔ IsWholeSpaceLGF h P := ST.isWholeSpaceField_iff_LGF h P

/-- `(h + c, ρ) = (h, ρ) + c`. -/
theorem addF_const_apply (ρ : PinDensity (Space d)) (h : Dist (Space d)) (c : ℝ) : (addF h fun _ => c) ρ.toFun = h ρ.toFun + c := by
  change HigherDimLQGMetric.addConst h c ρ.toFun = _
  rw [HigherDimLQGMetric.addConst_apply, ρ.mass, mul_one]

theorem isPinnedField_repin (ρ : PinDensity (Space d)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) :
    IsPinnedField ρ (fun ω => addF (h ω) fun _ => -(h ω ρ.toFun)) P := by
  refine ⟨field_iff.2 ((field_iff.1 hh).addConst ((HigherDimLQGMetric.measurable_distOn_apply ρ.toFun).comp (field_iff.1 hh).measurable).neg), Eventually.of_forall fun ω => ?_⟩
  change (addF (h ω) fun _ => -(h ω ρ.toFun)) ρ.toFun = 0
  rw [addF_const_apply, add_neg_cancel]

/-- **(M3) is consistent with the pin**: for `m = (h(z+r·),ρ)`, the field `h(z+r·) - m` is the field pinned by the same `ρ`. -/
theorem isPinnedField_similar (hd : 0 < d) (ρ : PinDensity (Space d)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (z : Space d) :
    IsPinnedField ρ (fun ω => addF (similar hr z (h ω)) fun _ => -(similar hr z (h ω) ρ.toFun)) P := by
  refine isPinnedField_repin ρ (h := fun ω => similar hr z (h ω)) (field_iff.2 ?_)
  simpa only [Can.similar_eq hd hr z] using (field_iff.1 hh).affineComp hr z

theorem nonempty_pin (d : ℕ) : Nonempty (PinDensity (Space d)) := ⟨⟨(s07Mollifier d).1, (s07Mollifier d).2.1, (s07Mollifier d).2.2.2⟩⟩

theorem exists_isPinnedField (hd : 1 ≤ d) (ρ : PinDensity (Space d)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → Dist (Space d)), IsPinnedField ρ h P := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := HigherDimLQGMetric.exists_isWholeSpaceLGF hd
  exact ⟨Ω, _, P, hP, _, isPinnedField_repin ρ (field_iff.2 hh)⟩

/-- **The law of the pinned field depends only on the pin.** -/
theorem law_unique (ρ : PinDensity (Space d)) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {h : Ω → Dist (Space d)} {h' : Ω' → Dist (Space d)}
    (hh : IsPinnedField ρ h P) (hh' : IsPinnedField ρ h' P') : P.map h = P'.map h' :=
  HigherDimLQGMetric.map_eq_of_normalized ρ.mass (N := fun g => g ρ.toFun) (HigherDimLQGMetric.measurable_distOn_apply ρ.toFun) (fun g c => addF_const_apply ρ g c)
    (field_iff.1 hh.field) (field_iff.1 hh'.field) hh.pinned hh'.pinned

/-- A property which holds almost surely for the canonical pinned field, on the space of distributions, holds almost surely for every pinned field, on every probability space in every universe. -/
theorem ae_of_canonical (ρ : PinDensity (Space d)) {p : Dist (Space d) → Prop}
    (hp : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsPinnedField ρ h P → ∀ᵐ ω ∂P, p (h ω))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsPinnedField ρ h P) : ∀ᵐ ω ∂P, p (h ω) := by
  have hm := (field_iff.1 hh.field).measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 inferInstance
  refine ae_of_ae_map hm.aemeasurable (hp (P.map h) id ⟨field_iff.2 (field_iff.1 hh.field).map_id, ?_⟩)
  exact (ae_map_iff hm.aemeasurable (HigherDimLQGMetric.measurable_distOn_apply ρ.toFun (measurableSet_singleton 0))).2 hh.pinned

end StrongConfluence.Pin
