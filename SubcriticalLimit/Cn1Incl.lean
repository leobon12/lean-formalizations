import SubcriticalLimit.StatementCheckMetric
import PositiveQMetric.S11.CubeCoordinates
import HigherDimLQGMetric.Metric.WeylBridge
import HigherDimLQGMetric.Sec10.Lemma101
import HigherDimLQGMetric.Sec10.Lemma103

/-!
# The inclusion of `ContMetric d` in `LSCMetric (Space d)`

`ofCont M` is the extended metric `(x,y) ↦ M(x,y) ∈ [0,∞)`. One lemma for each notion which occurs in the axioms:
* `continuous_ofCont`: the inclusion is continuous from locally uniform convergence to the epigraph topology, so it is Borel;
* `ofCont_isLength`, `ofCont_internal`: length metrics and internal metrics are the same;
* `ofCont_weyl`: `NonposCharge.weyl` (paths of finite length, integral against arclength) is `HigherDimLQGMetric.weylScale` (paths parametrized by length);
* `ofCont_internal_lt_top`: internal distances in connected open sets are finite.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric LQGMetric.MetricGeometry
open HigherDimLQGMetric (ContMetric weylDistOn weylDistOn_le le_weylDistOn weylScale)
open scoped ENNReal

namespace SubcriticalLimit.Cn1

variable {d : ℕ}

/-- **The inclusion** of the finite continuous metrics in the lower semicontinuous extended metrics. -/
def ofCont (M : ContMetric d) : LSCMetric (Space d) :=
  ⟨S11.contExtMetric M, (S11.contExtMetric M).isExtMetric, (ENNReal.continuous_ofReal.comp M.1.continuous).lowerSemicontinuous⟩

theorem ofCont_apply (M : ContMetric d) (p : Space d × Space d) : ofCont M p = ENNReal.ofReal (M.1 p) := rfl

theorem ofCont_toExtMetric (M : ContMetric d) : (ofCont M).toExtMetric = S11.contExtMetric M := rfl

theorem continuous_ofCont : Continuous (ofCont (d := d)) := by
  refine SeqContinuous.continuous fun M M₀ h => (LSCMetric.tendsto_iff_epigraphCriterion _ _).2 ?_
  have key : ∀ (p : ℕ → Space d × Space d) (q : Space d × Space d), Tendsto p atTop (𝓝 q) → Tendsto (fun n => ofCont (M n) (p n)) atTop (𝓝 (ofCont M₀ q)) := fun p q hp => by
    have h1 : Tendsto (fun n => (M n).1) atTop (𝓝 M₀.1) := (continuous_subtype_val.tendsto M₀).comp h
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((ContinuousEval.continuous_eval.tendsto (M₀.1, q)).comp (h1.prodMk_nhds hp))
  exact ⟨fun p q hp => (key p q hp).liminf_eq.ge, fun q => ⟨fun _ => q, tendsto_const_nhds, key _ q tendsto_const_nhds⟩⟩

theorem measurable_ofCont : Measurable (ofCont (d := d)) := continuous_ofCont.measurable

theorem ofCont_isLength {M : ContMetric d} (hM : M.IsLength) : (ofCont M).toExtMetric.IsLength := S11.contExtMetric_isLength M hM

theorem ofCont_internal (M : ContMetric d) (U : Set (Space d)) (x y : Space d) :
    internalEDist ((ofCont M).toExtMetric.pt '' U) ((ofCont M).toExtMetric.pt x) ((ofCont M).toExtMetric.pt y) = M.internal U x y := by
  let e : (S11.contExtMetric M).Space ≃ M.Space := ⟨S11.contToSpace M, S11.spaceToCont M, fun _ => rfl, fun _ => rfl⟩
  have h := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top (fun a b => (S11.isometry_contToSpace M a b).trans (one_mul _).symm)
    ((S11.contExtMetric M).pt '' U) ((S11.contExtMetric M).pt x) ((S11.contExtMetric M).pt y)
  rw [one_mul, image_image] at h
  exact h.symm

theorem ofCont_internal_lt_top {M : ContMetric d} (hM : M.IsLength) {U : Set (Space d)} (hU : IsOpen U) (hc : IsPreconnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    internalEDist ((ofCont M).toExtMetric.pt '' U) ((ofCont M).toExtMetric.pt x) ((ofCont M).toExtMetric.pt y) < ∞ := by
  rw [ofCont_internal]
  exact lt_top_iff_ne_top.2 (HigherDimLQGMetric.ContMetric.internal_ne_top_of_isPreconnected M hM hU hc hx hy)

theorem weightedLength_comp_isometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {e : X → Y} (he : Isometry e) (w : Y → ℝ) (P : ℝ → X) (a b : ℝ) :
    HigherDimLQGMetric.weightedLength w (e ∘ P) a b = HigherDimLQGMetric.weightedLength (w ∘ e) P a b := by
  have h : ∀ u v, curveLength (e ∘ P) u v = curveLength P u v := fun u v => by
    simpa only [one_mul] using curveLength_comp_of_edist_eq (c := 1) (fun a b => (he a b).trans (one_mul _).symm) P u v
  simp only [HigherDimLQGMetric.weightedLength, h]
  rfl

/-- **The two Weyl scalings agree.** -/
theorem ofCont_weyl (M : ContMetric d) (ξ : ℝ) (f : C(Space d, ℝ)) (x y : Space d) :
    NonposCharge.weyl (ofCont M).toExtMetric (fun z => Real.exp (ξ * f z)) (x, y) = weylScale ξ f M x y := by
  have hc : Continuous ((fun z => Real.exp (ξ * f z)) ∘ (S11.contExtMetric M).val) :=
    (Real.continuous_exp.comp (continuous_const.mul f.continuous)).comp (S11.continuous_contExtMetric_val M)
  rw [ofCont_toExtMetric, NonposCharge.weyl_eq_weightedDistOn _ hc (fun z => Real.exp_pos _), HigherDimLQGMetric.weylScale_eq_weylDistOn]
  unfold ExtMetric.weightedDistOn
  apply le_antisymm
  · refine le_weylDistOn fun P hP h0 h1 _ => ?_
    refine (weylDistOn_le (S := (S11.contExtMetric M).pt '' univ) ((S11.isometry_spaceToCont M).continuous.comp_continuousOn hP) (congrArg (S11.spaceToCont M) h0) (congrArg (S11.spaceToCont M) h1)
      fun t _ => ⟨M.unpt (P t), mem_univ _, rfl⟩).trans_eq ?_
    exact weightedLength_comp_isometry (S11.isometry_spaceToCont M) _ P 0 1
  · refine le_weylDistOn fun P hP h0 h1 _ => ?_
    refine (weylDistOn_le ((S11.isometry_contToSpace M).continuous.comp_continuousOn hP) (congrArg (S11.contToSpace M) h0) (congrArg (S11.contToSpace M) h1)
      fun t _ => mem_univ _).trans_eq ?_
    exact weightedLength_comp_isometry (S11.isometry_contToSpace M) _ P 0 1

end SubcriticalLimit.Cn1
