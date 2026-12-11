import PositiveQMetric.S18.PathInsertFieldDC5
import PositiveQMetric.S18.O16SpanMeasDet

/-!
# O16-SpanMeas: null-measurability of event 4's span clause

**Target.** `S18SpanClauseNullMeas p` (`S18/PathInsertFieldDC5.lean`), the first half of field 4's
obligation O16 (`T18F4O16`, `S18/T18F4Obligations.lean`): for a `PreStrong` rule `D` and a selector
`Sel` that is null-measurable for every finite measure, the span event `i11SpanEvent` of event 4 on
the capped constraint is null-measurable for the pinned field law.

**Route.** The event is `⋂_{i ∈ Z}` of three clauses.
* *Span* (label `i`): the preimage of the Borel span set `o16SpanSet (closure (W i))`
  (`S18/O16SpanMeasDet.lean`) under `g ↦ (Sel (pin (g − F)), D_{g−F}[K](x, y), Λ' u_i(g))`.
* *Non-interleaving* (labels `i ≠ i'`): the preimage of the Borel order set
  `o16OrderSet (closure (W i)) (closure (W i'))` under `g ↦ (Sel (pin (g − F)), D_{g−F}[K](x, y))`.
* *Unit bin*: `{u_i ≤ 2q u_0}`, Borel (the units are continuous functions of sphere averages).
The path `g ↦ Sel (pin (g − F))` is null-measurable for `i11Law p`: `Sel` is null-measurable for the
(finite) push-forward of `i11Law p` under the measurable map `g ↦ pin (g − F)`
(`NullMeasurableSet.preimage` along a quasi-measure-preserving map). The length is Borel (A.2,
`s18_measurable_internal_rule`, using only `PreStrong.borel`; the capped constraint is compact).
The triples are measurable for the completed σ-algebra `NullMeasurableSpace`, so preimages of Borel
sets are null-measurable.

**Hypotheses used.** Only `PreStrong p D` (through `hDpre.borel`) and the null-measurability of
`Sel` (for the single finite measure `(i11Law p).map (fun g => s18Pin (addFun g (-F)))`).
`Canonical p D` is not used. Nothing about the labels' data (`W`, `zR`, `radR`, `c`, `Λ'`, `q`) is
used beyond its type: windows enter through `closure`, and `c` only as constants `c r`.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- A Borel map is measurable for the completed σ-algebra. -/
theorem o16_measurable_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) :
    @Measurable (NullMeasurableSpace α μ) β _ _ f :=
  (hf.nullMeasurable (μ := μ)).measurable'

/-- The raw units are Borel functions of the field. -/
theorem o16_measurable_rawUnit (p : Parameters) (c : ℝ → ℝ) (r : ℝ) (z : Space p.d) :
    Measurable (i11RawUnit p c r z) :=
  measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (measurable_sphereAvg_left r z)))

/-- The discounted pinned field `g ↦ pin (g − F)` is Borel. -/
theorem o16_measurable_pinShift {d : ℕ} (F : C(Space d, ℝ)) :
    Measurable fun g : Distribution d => s18Pin (addFun g (-F)) :=
  s18_measurable_pin.comp (measurable_addFun_left (-F))

/-- **The base path is null-measurable**: `g ↦ Sel (pin (g − F))`, for a selector null-measurable
for every finite measure (only the push-forward of `i11Law p` under `g ↦ pin (g − F)` is used). -/
theorem o16_nullMeasurable_path (p : Parameters)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (F : C(Space p.d, ℝ))
    (hSel : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      NullMeasurable Sel ((i11Law p).map fun g => s18Pin (addFun g (-F)))) :
    letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
    NullMeasurable (fun g => Sel (s18Pin (addFun g (-F)))) (i11Law p) := by
  let : MeasurableSpace C(unitInterval, Space p.d) := borel _
  intro s hs
  exact (hSel hs).preimage ((o16_measurable_pinShift F).quasiMeasurePreserving _)

/-- The length `D_{g−F}[K](x, y)` of the common path is Borel for a Borel rule and compact `K`. -/
theorem o16_measurable_length {p : Parameters} {D : Rule p} (hD : BorelRule D)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (F : C(Space p.d, ℝ)) :
    Measurable fun g : Distribution p.d => s18CommonLength D K x y (addFun g (-F)) :=
  ENNReal.measurable_toReal.comp
    ((s18_measurable_internal_rule hD hK x y).comp (measurable_addFun_left (-F)))

/-- **The span event is null-measurable** for any compact constraint `K`, from a Borel rule, the
null-measurability of the selector for the push-forward law of `pin (g − F)`, and nothing else. -/
theorem o16_nullMeasurableSet_spanEvent (p : Parameters) {D : Rule p} (hD : BorelRule D)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} (Z : Finset Lab)
    (F : C(Space p.d, ℝ))
    (hSel : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      NullMeasurable Sel ((i11Law p).map fun g => s18Pin (addFun g (-F))))
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (c : ℝ → ℝ) (R : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Λ' q : ℝ) (W : Lab → Set (Space p.d)) :
    NullMeasurableSet (i11SpanEvent p D Sel Z F K x y c R zR radR Λ' q W) (i11Law p) := by
  let : MeasurableSpace C(unitInterval, Space p.d) := borel _
  have : BorelSpace C(unitInterval, Space p.d) := ⟨rfl⟩
  have hP := (o16_nullMeasurable_path p Sel F hSel).measurable'
  have hL := o16_measurable_null (μ := i11Law p) (o16_measurable_length hD hK x y F)
  have hu : ∀ r z, @Measurable (NullMeasurableSpace (Distribution p.d) (i11Law p)) ℝ _ _
      (i11RawUnit p c r z) := fun r z => o16_measurable_null (o16_measurable_rawUnit p c r z)
  -- the three clauses as preimages
  set E1 : Lab → Set (Distribution p.d) := fun i =>
    (fun g => (Sel (s18Pin (addFun g (-F))), s18CommonLength D K x y (addFun g (-F)),
      Λ' * i11RawUnit p c (radR i) (zR i) g)) ⁻¹' o16SpanSet (closure (W i)) with hE1
  set E2 : Lab → Lab → Set (Distribution p.d) := fun i i' =>
    (fun g => (Sel (s18Pin (addFun g (-F))), s18CommonLength D K x y (addFun g (-F)))) ⁻¹'
      o16OrderSet (closure (W i)) (closure (W i')) with hE2
  set E3 : Lab → Set (Distribution p.d) := fun i =>
    {g | i11RawUnit p c (radR i) (zR i) g ≤ 2 * q * i11RawUnit p c R 0 g} with hE3
  have e : i11SpanEvent p D Sel Z F K x y c R zR radR Λ' q W =
      ⋂ i ∈ (Z : Set Lab), ((E1 i ∩ ⋂ i' ∈ (Z : Set Lab), {g | i ≠ i' → g ∈ E2 i i'}) ∩ E3 i) := by
    ext g
    simp only [i11SpanEvent, mem_ofPred_eq, mem_iInter, mem_inter_iff, Finset.mem_coe]
    constructor
    · intro h i hi
      exact ⟨⟨(h i hi).1, fun i' hi' hii' => (h i hi).2.1 i' hi' hii'⟩, (h i hi).2.2⟩
    · intro h i hi
      exact ⟨(h i hi).1.1, fun i' hi' hii' => (h i hi).1.2 i' hi' hii', (h i hi).2⟩
  rw [e]
  refine NullMeasurableSet.biInter Z.countable_toSet fun i _ => ?_
  refine (NullMeasurableSet.inter ?_ ?_).inter ?_
  · exact (hP.prodMk (hL.prodMk (measurable_const.mul (hu _ _))))
      (o16_measurableSet_spanSet isClosed_closure)
  · refine NullMeasurableSet.biInter Z.countable_toSet fun i' _ => ?_
    by_cases hii : i = i'
    · have : {g : Distribution p.d | i ≠ i' → g ∈ E2 i i'} = univ := by
        ext g
        simp [hii]
      rw [this]
      exact nullMeasurableSet_univ
    · have : {g : Distribution p.d | i ≠ i' → g ∈ E2 i i'} = E2 i i' := by
        ext g
        simp [hii]
      rw [this]
      exact (hP.prodMk hL) (o16_measurableSet_orderSet isClosed_closure isClosed_closure)
  · exact (measurableSet_le (o16_measurable_rawUnit p c _ _)
      (measurable_const.mul (o16_measurable_rawUnit p c _ _))).nullMeasurableSet

/-- **O16-SpanMeas: the span clause of event 4 is null-measurable** (`S18SpanClauseNullMeas`,
`S18/PathInsertFieldDC5.lean`; the first half of `T18F4O16`). Uses `PreStrong.borel` and the
selector hypothesis only; `Canonical` is not used. -/
theorem o16_spanClauseNullMeas_holds (p : Parameters) : S18SpanClauseNullMeas p := by
  intro D _ hDpre Sel hSel Lab Z F R x y c zR radR Λ' q W
  exact o16_nullMeasurableSet_spanEvent p hDpre.borel Sel Z F
    (hSel _ inferInstance) (isCompact_cappedConstraint (0 : Space p.d) R) x y c R zR radR Λ' q W

end PositiveQMetric

#print axioms PositiveQMetric.o16_measurableSet_spanSet
#print axioms PositiveQMetric.o16_measurableSet_orderSet
#print axioms PositiveQMetric.o16_nullMeasurableSet_spanEvent
#print axioms PositiveQMetric.o16_spanClauseNullMeas_holds
