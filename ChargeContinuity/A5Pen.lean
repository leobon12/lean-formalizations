import ChargeContinuity.A5Code
import ChargeContinuity.A5Tests

/-!
# `StA5`, part 6: subarcs, hits and sections as Borel functions

`f z` is a random path in `X`, `u z`, `v z` random times.

* `measurableSet_subarc_closed`, `measurableSet_subarc_open`: "`f(r) ∈ F` for all `r ∈ [u,v]`" is Borel, `F` closed or open;
* `measurable_hitAfter`, `measurable_hitBefore`: first hit after a random time, last hit before a random time, of a closed set which may depend on a record `y` (`C ⊆ Y × X` closed); `measurable_hitAfter_ball`: balls with random centre and radius;
* `measurable_penalty`: the integral over the levels `v ∈ J` of `min(c, inf {Q(h,x) : x ∈ G, x ∈ W, p(x) = v})`, `G` the union of countably many paths, is Borel in the record `h` and the paths. This is `U_i(G)` in (3.4) of the paper, `p` a coordinate; an empty section contributes `c`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {Z X Y : Type*} [MeasurableSpace Z] [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {f : Z → C(I, X)} {u v : Z → ℝ}

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem forall_subarc_iff {g : C(I, X)} {s t : ℝ} (hst : s ≤ t) {F : Set X} : (∀ r ∈ Icc s t, ext g r ∈ F) ↔ ∀ r : I, ext g (s + r * (t - s)) ∈ F := by
  constructor
  · intro h r
    refine h _ ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
  · intro h r hr
    rcases hst.eq_or_lt with rfl | hlt
    · have := h 0; simp only [sub_self, mul_zero, add_zero] at this; rwa [le_antisymm hr.2 hr.1]
    · have h0 : 0 < t - s := sub_pos.2 hlt
      have h1 := h ⟨(r - s) / (t - s), div_nonneg (sub_nonneg.2 hr.1) h0.le, (div_le_one h0).2 (by linarith [hr.2])⟩
      simp only [div_mul_cancel₀ _ h0.ne', add_sub_cancel] at h1
      exact h1

theorem measurableSet_subarc_closed {F : Set X} (hF : IsClosed F) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) : MeasurableSet {z | ∀ r ∈ Icc (u z) (v z), ext (f z) r ∈ F} := by
  have h1 : IsClosed {q : C(I, X) × (ℝ × ℝ) | ∀ r : I, ext q.1 (q.2.1 + r * (q.2.2 - q.2.1)) ∈ F} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun r => hF.preimage (continuous_ext.comp (by fun_prop : Continuous fun q : C(I, X) × (ℝ × ℝ) => (q.1, q.2.1 + r * (q.2.2 - q.2.1))))
  have h2 := (measurableSet_lt hv hu).union (h1.measurableSet.preimage (hf.prodMk (hu.prodMk hv)))
  convert h2 using 1
  ext z
  rcases lt_or_ge (v z) (u z) with h | h
  · exact iff_of_true (fun r hr => absurd (hr.1.trans hr.2) (not_le.2 h)) (.inl h)
  · exact ⟨fun h3 => .inr ((forall_subarc_iff h).1 h3), fun h3 => (forall_subarc_iff h).2 (h3.resolve_left (not_lt.2 h))⟩

theorem measurableSet_subarc_open {U : Set X} (hU : IsOpen U) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) : MeasurableSet {z | ∀ r ∈ Icc (u z) (v z), ext (f z) r ∈ U} := by
  have h1 : IsClosed {p : (C(I, X) × (ℝ × ℝ)) × I | ext p.1.1 (p.1.2.1 + p.2 * (p.1.2.2 - p.1.2.1)) ∈ Uᶜ} :=
    hU.isClosed_compl.preimage (continuous_ext.comp (by fun_prop : Continuous fun p : (C(I, X) × (ℝ × ℝ)) × I => (p.1.1, p.1.2.1 + p.2 * (p.1.2.2 - p.1.2.1))))
  have h2 := (measurableSet_lt hv hu).union ((isClosedMap_fst_of_compactSpace _ h1).measurableSet.compl.preimage (hf.prodMk (hu.prodMk hv)))
  convert h2 using 1
  ext z
  rcases lt_or_ge (v z) (u z) with h | h
  · exact iff_of_true (fun r hr => absurd (hr.1.trans hr.2) (not_le.2 h)) (.inl h)
  · refine (forall_subarc_iff h).trans ⟨fun h3 => .inr ?_, fun h3 r => ?_⟩
    · rintro ⟨⟨q, r⟩, hr, rfl⟩; exact hr (h3 r)
    · by_contra h4
      exact (h3.resolve_left (not_lt.2 h)) ⟨((f z, (u z, v z)), r), h4, rfl⟩

section Hits
variable [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The first hit of a random closed set after a random time is Borel.** -/
theorem measurable_hitAfter {C : Set (Y × X)} (hC : IsClosed C) {y : Z → Y} (hy : Measurable y) (hf : Measurable f) (hu : Measurable u) : Measurable fun z => hitAfter {x | (y z, x) ∈ C} (f z) (u z) :=
  (lsc_hitAfter hC).measurable.comp (hy.prodMk (hf.prodMk hu))

theorem measurable_hitBefore {C : Set (Y × X)} (hC : IsClosed C) {y : Z → Y} (hy : Measurable y) (hf : Measurable f) (hv : Measurable v) : Measurable fun z => hitBefore {x | (y z, x) ∈ C} (f z) (v z) :=
  (usc_hitBefore hC).measurable.comp (hy.prodMk (hf.prodMk hv))

end Hits

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem isClosed_balls : IsClosed {q : (X × ℝ) × X | q.2 ∈ Metric.closedBall q.1.1 q.1.2} :=
  isClosed_le (f := fun q : (X × ℝ) × X => dist q.2 q.1.1) (g := fun q => q.1.2) (by fun_prop) (by fun_prop)

theorem measurable_hitAfter_ball {c : Z → X} {r : Z → ℝ} (hc : Measurable c) (hr : Measurable r) (hf : Measurable f) (hu : Measurable u) :
    Measurable fun z => hitAfter (Metric.closedBall (c z) (r z)) (f z) (u z) := by
  have h := measurable_hitAfter (Y := X × ℝ) (C := {q | q.2 ∈ Metric.closedBall q.1.1 q.1.2}) isClosed_balls (y := fun z => (c z, r z)) (hc.prodMk hr) hf hu
  exact h

theorem measurable_hitBefore_ball {c : Z → X} {r : Z → ℝ} (hc : Measurable c) (hr : Measurable r) (hf : Measurable f) (hv : Measurable v) :
    Measurable fun z => hitBefore (Metric.closedBall (c z) (r z)) (f z) (v z) := by
  have h := measurable_hitBefore (Y := X × ℝ) (C := {q | q.2 ∈ Metric.closedBall q.1.1 q.1.2}) isClosed_balls (y := fun z => (c z, r z)) (hc.prodMk hr) hf hv
  exact h

/-- **The section penalty (3.4) is Borel in the record and the graph.** -/
theorem measurable_penalty [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {κ : Type*} [Countable κ] {W : Set X} (hW : IsClosed W) {p : X → ℝ} (hp : Continuous p)
    {Q : Y × X → ℝ≥0∞} (hQ : LowerSemicontinuous Q) (c : ℝ≥0∞) (J : Set ℝ) {y : Z → Y} (hy : Measurable y) {g : Z → κ → C(I, X)} (hg : ∀ k, Measurable fun z => g z k) :
    Measurable fun z => ∫⁻ s in J, min c (⨅ k, ⨅ t : I, ⨅ _ : g z k t ∈ W ∧ p (g z k t) = s, Q (y z, g z k t)) := by
  refine Measurable.lintegral_prod_right' (f := fun q : Z × ℝ => min c (⨅ k, ⨅ t : I, ⨅ _ : g q.1 k t ∈ W ∧ p (g q.1 k t) = q.2, Q (y q.1, g q.1 k t))) ?_
  refine measurable_const.min (.iInf fun k => ?_)
  have hC : IsClosed {q : (Y × ℝ) × X | q.2 ∈ W ∧ p q.2 = q.1.2} := (hW.preimage continuous_snd).inter (isClosed_eq (hp.comp continuous_snd) (by fun_prop))
  have hG : LowerSemicontinuous fun q : (Y × ℝ) × X => Q (q.1.1, q.2) := hQ.comp (g := fun q : (Y × ℝ) × X => (q.1.1, q.2)) (by fun_prop)
  exact (lsc_iInf_hit hC hG).measurable.comp (((hy.comp measurable_fst).prodMk measurable_snd).prodMk ((hg k).comp measurable_fst))

end ChargeContinuity.A5
