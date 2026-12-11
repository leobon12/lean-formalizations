import PositiveQMetric.Interfaces.I13Inputs
import PositiveQMetric.S19.ReferenceLaw

/-!
# I13: the reference law of a canonical rule (Lemma 13.34)

Interface `Assembly.ReferenceLawStatement p` (assembly row I13): for every rule
`D` that is `Canonical`, `PreStrong` and exactly covariant, the reference
internal distance `X = D_h(0,e₁;B₂)` is a.e. measurable, a.s. positive and
finite, has an atomless law, and has exactly one median.

Source: Lemma 13.34, paper p. 86, text lines 4555–4573: "The internal distance
`E_h(0,e₁;B₂)` has an atomless law with a unique median." The proof is
PR-SV-19's (blueprint SV-19.6–19.8, `S19/LineMonotone.lean`,
`S19/ReferenceLaw.lean`): the Gaussian line `t ↦ X(h+tF)` in a bump direction
`F` vanishing on the unit sphere is finite, `e^{ξ|t−s|}`-continuous, strictly
increasing and unbounded on one probability-one event; Tonelli over
`normLGFLaw ⊗ Lebesgue` and the Cameron–Martin equivalence of the laws of `h+tF`
and `h` (LIT-CM) give atomlessness and the no-gap property, hence a unique median.

PR-SV-19 stated the result with the whole §12 geometry of canonical rules
(`Assembly.Geometry`, interface I16) as hypothesis. Its proof uses exactly two
of those clauses, and only at the pinned field (`S19LineGood`). This module
re-derives the law statement from those two clauses alone:

* Corollary 12.12 at `(B₂, 0, e₁)`: IF-10's `I10DeterministicPointFinitenessInput`;
* Proposition 12.7's bounded balls: `I13CanonicalBoundedBallsInput`
  (`Interfaces/I13Inputs.lean`).

The `ExactCovariance` premise of the interface is not used, and `Canonical` is
used only through these two inputs. Measurability of `X` is proved (A.2 and the
Borel rule, `s19_measurable_reference`).

Main theorem: `i13_holds`. Bridges: `i13_holds_of_i10Inputs` (the inputs follow
from IF-10's `I10OriginalSpaceGoodInput` with the I09 premise, so I13 adds no
obligation beyond I10's), `i13_inputs_of_geometry` (they follow from I16's
`Geometry` of canonical rules).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces
open Assembly

/-! ## Bounded balls and bounded sets -/

/-- Euclidean-bounded finite closed balls (SV-11.15's form) give Euclidean
boundedness of every metric-bounded set (Theorem 1.2's form). -/
theorem i13_boundedSets_of_balls {p : Parameters} (D : MetricValue p)
    (hb : MetricBallsBoundedInput D.toExtMetric) : BoundedSetsEuclideanBounded D := by
  rintro A ⟨R, hR⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Bornology.isBounded_empty
  · exact (hb x R ENNReal.coe_lt_top).subset fun y hy => hR x hx y hy

/-- Conversely, Euclidean boundedness of metric-bounded sets gives bounded
finite closed balls. -/
theorem i13_balls_of_boundedSets {p : Parameters} (D : MetricValue p)
    (hB : BoundedSetsEuclideanBounded D) : MetricBallsBoundedInput D.toExtMetric := by
  intro x R hR
  apply hB
  refine ⟨(2 * R).toNNReal, fun y hy z hz => ?_⟩
  have hy' : D (x, y) ≤ R := hy
  have hz' : D (x, z) ≤ R := hz
  have hcomm : D (y, x) = D (x, y) := D.toExtMetric.comm y x
  calc D (y, z) ≤ D (y, x) + D (x, z) := D.toExtMetric.triangle _ _ _
    _ = D (x, y) + D (x, z) := by rw [hcomm]
    _ ≤ R + R := add_le_add hy' hz'
    _ = 2 * R := (two_mul R).symm
    _ = ((2 * R).toNNReal : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hR.ne)).symm

/-! ## The pinned-field good event from the two inputs -/

/-- Corollary 12.12 at the deterministic triple `(B₂, 0, e₁)`: the reference
distance of a canonical rule is a.s. finite. -/
theorem i13_ae_reference_lt_top (p : Parameters)
    (hpoint : I10DeterministicPointFinitenessInput p) (D : Rule p) (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, reference D h < ∞ := by
  have hcon : IsConnected ((s19CubeOpens p.d : Set (Space p.d))) :=
    (HigherDimLFPP.convex_cube p.d).isConnected ⟨0, HigherDimLFPP.zero_mem_cube p.d⟩
  exact hpoint D hD (s19CubeOpens p.d) hcon 0 (HigherDimLFPP.e₁ p.d)
    (HigherDimLFPP.zero_mem_cube p.d) (HigherDimLFPP.e₁_mem_cube p.d)

/-- PR-SV-19's good event `S19LineGood` (simultaneous Weyl rule, bounded sets,
finite reference distance) holds a.s., from `PreStrong` and the two §12 facts
at the pinned field only. -/
theorem i13_ae_lineGood (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    (hb : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, MetricBallsBoundedInput (D h).toExtMetric)
    (hf : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, reference D h < ∞) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, S19LineGood p D h := by
  have := s19_normLGFLaw_prob p
  filter_upwards [hPre.weyl _ id (s19_isLGFPlusCont_id p), hb, hf] with h hw hbh hfh
  exact ⟨hw, i13_boundedSets_of_balls (D h) hbh, hfh⟩

/-! ## Lemma 13.34 from the good event

The two proofs below are PR-SV-19's `s19_reference_atomless` and
`s19_reference_noGap`, whose hypothesis `Geometry p D` enters only through
`s19_ae_lineGood`; here the good event itself is the hypothesis. -/

section Law

variable (p : Parameters) (D : Rule p)

/-- **SV-19.8, atomlessness**, from the good event. -/
theorem i13_reference_atomless
    (hgood : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, S19LineGood p D h)
    (hMeas : Measurable (reference D)) (a : ℝ≥0∞) :
    HigherDimLQGMetric.normLGFLaw p.d {h | reference D h = a} = 0 := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set Φ : Distribution p.d × ℝ → ℝ≥0∞ := fun q =>
    reference D (HigherDimLQGMetric.addFun q.1 (q.2 • s19BumpFun p.d))
  have hΦ : Measurable Φ := hMeas.comp (s19_measurable_line_joint p)
  set E := Φ ⁻¹' {a}
  have hE : MeasurableSet E := hΦ (measurableSet_singleton a)
  have h1 : μ.prod (volume : Measure ℝ) E = 0 := by
    rw [Measure.measure_prod_null hE]
    filter_upwards [hgood] with h hh
    show (volume : Measure ℝ) (Prod.mk h ⁻¹' E) = 0
    apply Set.Subsingleton.measure_zero
    intro s hs t ht
    exact (s19Line_strictMono p D hh).injective (hs.trans ht.symm)
  have h2 := (Measure.measure_prod_null (measurable_swap hE)).mp
    ((s19_prod_null_swap p hE).mp h1)
  obtain ⟨t, ht⟩ := h2.exists
  have ht' : μ {h | reference D (HigherDimLQGMetric.addFun h (t • s19BumpFun p.d)) ∈
      ({a} : Set ℝ≥0∞)} = 0 := ht
  exact (s19_cm_null_iff p D hMeas t (measurableSet_singleton a)).mp ht'

/-- **SV-19.8, no gaps**, from the good event. For real `0 ≤ a < b`, positive
mass at or below `a` forces positive mass in `(a,b)`. -/
theorem i13_reference_noGap
    (hgood : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, S19LineGood p D h)
    (hMeas : Measurable (reference D)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hpos : 0 < HigherDimLQGMetric.normLGFLaw p.d {h | reference D h ≤ ENNReal.ofReal a}) :
    0 < HigherDimLQGMetric.normLGFLaw p.d
      {h | ENNReal.ofReal a < reference D h ∧ reference D h < ENNReal.ofReal b} := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set A : Set ℝ≥0∞ := Ioo (ENNReal.ofReal a) (ENNReal.ofReal b)
  have hA : MeasurableSet A := measurableSet_Ioo
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hzero' : μ {h | reference D h ∈ A} = 0 := hzero
  set Φ : Distribution p.d × ℝ → ℝ≥0∞ := fun q =>
    reference D (HigherDimLQGMetric.addFun q.1 (q.2 • s19BumpFun p.d))
  have hΦ : Measurable Φ := hMeas.comp (s19_measurable_line_joint p)
  set E := Φ ⁻¹' A
  have hE : MeasurableSet E := hΦ hA
  have hsec : ∀ t : ℝ, μ (Prod.mk t ⁻¹' (Prod.swap ⁻¹' E)) = 0 := fun t =>
    (s19_cm_null_iff p D hMeas t hA).mpr hzero'
  have h2 : (volume : Measure ℝ).prod μ (Prod.swap ⁻¹' E) = 0 :=
    (Measure.measure_prod_null (measurable_swap hE)).mpr (Eventually.of_forall hsec)
  have h1 := (Measure.measure_prod_null hE).mp ((s19_prod_null_swap p hE).mpr h2)
  have hcontra : μ {h | reference D h ≤ ENNReal.ofReal a} = 0 := by
    have hae : ∀ᵐ h ∂μ, ¬ (reference D h ≤ ENNReal.ofReal a) := by
      filter_upwards [h1, hgood] with h hv hg hh
      have hpos' := s19_interval_pos_of_line p.ξ.2 (s19Line_strictMono p D hg)
        (s19Line_le_mul p D hg) ha hab (by
          obtain ⟨T, -, hT⟩ := s19Line_unbounded p D hg a
          exact ⟨T, hT⟩) (by rw [s19Line_zero]; exact hh)
      exact hpos'.ne' hv
    rw [ae_iff] at hae
    simpa using hae
  exact hpos.ne' hcontra

/-- **Lemma 13.34 (SV-19.6–SV-19.8)** from the pinned-field good event: the
reference internal distance of a `PreStrong` rule is measurable, a.s. positive
and finite, atomless, and has exactly one median. -/
theorem i13_reference_law_regular (hPre : PreStrong p D)
    (hgood : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, S19LineGood p D h) :
    ReferenceLawRegular D := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  have hMeas : Measurable (reference D) := s19_measurable_reference p D hPre.borel
  have hd0 : 0 < p.d := by have := p.dimension; omega
  have hposfin : ∀ᵐ h ∂μ, 0 < reference D h ∧ reference D h < ∞ := by
    filter_upwards [hgood] with h hh
    refine ⟨?_, hh.2.2⟩
    have hle : D h (0, HigherDimLFPP.e₁ p.d) ≤ reference D h :=
      LQGMetric.MetricGeometry.edist_le_internalEDist
        ((D h).toExtMetric.pt '' HigherDimLFPP.cube p.d) ((D h).toExtMetric.pt 0)
        ((D h).toExtMetric.pt (HigherDimLFPP.e₁ p.d))
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr fun h0 => ?_) hle
    exact HigherDimLFPP.e₁_ne_zero hd0
      ((((D h).toExtMetric.eq_zero_iff 0 _).mp h0).symm)
  refine ⟨hMeas.aemeasurable, hposfin, i13_reference_atomless p D hgood hMeas, ?_⟩
  obtain ⟨m, hm⟩ := s19_exists_median μ (reference D) hMeas.aemeasurable
    (hposfin.mono fun h hh => hh.2)
  refine ⟨m, hm, fun m' hm' => ?_⟩
  refine SupercriticalLQGUniqueness.B2.Median.eq_of_noGap_medians μ (reference D) ?_ hm' hm
  intro x y hxy hx
  have hxtop : x ≠ ∞ := (lt_of_lt_of_le hxy le_top).ne
  set a := x.toReal
  have hxa : x = ENNReal.ofReal a := (ENNReal.ofReal_toReal hxtop).symm
  obtain ⟨b, hab, hby⟩ : ∃ b : ℝ, a < b ∧ ENNReal.ofReal b ≤ y := by
    by_cases hytop : y = ∞
    · exact ⟨a + 1, by linarith, by rw [hytop]; exact le_top⟩
    · refine ⟨y.toReal, ?_, (ENNReal.ofReal_toReal hytop).le⟩
      exact (ENNReal.toReal_lt_toReal hxtop hytop).mpr hxy
  rw [hxa] at hx
  have := i13_reference_noGap p D hgood hMeas ENNReal.toReal_nonneg hab hx
  refine lt_of_lt_of_le this (measure_mono fun h hh => ⟨?_, ?_⟩)
  · rw [hxa]; exact hh.1
  · exact lt_of_lt_of_le hh.2 hby

end Law

/-! ## The interface -/

/-- **Interface I13 (Lemma 13.34)**, conditional on two named §12 inputs on the
projected canonical class: Corollary 12.12 (`I10DeterministicPointFinitenessInput`,
SV-12.5, shared with IF-10) and Proposition 12.7's bounded balls
(`I13CanonicalBoundedBallsInput`, SV-11.15). The interface's `ExactCovariance`
premise is not needed. -/
theorem i13_holds (p : Parameters)
    (hpoint : I10DeterministicPointFinitenessInput p)
    (hballs : I13CanonicalBoundedBallsInput p) : ReferenceLawStatement p :=
  fun D hD hPre _ => i13_reference_law_regular p D hPre
    (i13_ae_lineGood p D hPre (hballs D hD) (i13_ae_reference_lt_top p hpoint D hD))

/-! ## Bridges to existing inputs and interfaces -/

/-- IF-10's original-space good event (with its I09 premise) already contains
Proposition 12.7's bounded balls for every canonical rule. -/
theorem i13_boundedBalls_of_originalSpaceGood (p : Parameters)
    (hfield : FieldDeterminationStatement p) (horiginal : I10OriginalSpaceGoodInput p) :
    I13CanonicalBoundedBallsInput p := by
  intro D hD
  obtain ⟨ε, b, -, hgood⟩ := horiginal hfield D hD
  filter_upwards [hgood] with h hh
  exact hh.2.1

/-- **I13 from IF-10's inputs**: the same two inputs as `i10_holds` together with
its I09 predecessor. I13 therefore adds no section obligation beyond I10's. -/
theorem i13_holds_of_i10Inputs (p : Parameters)
    (hfield : FieldDeterminationStatement p) (horiginal : I10OriginalSpaceGoodInput p)
    (hpoint : I10DeterministicPointFinitenessInput p) : ReferenceLawStatement p :=
  i13_holds p hpoint (i13_boundedBalls_of_originalSpaceGood p hfield horiginal)

/-- The I16 geometry of canonical rules (`Assembly.Geometry`) implies both I13
inputs; so `i13_holds` assumes strictly less than PR-SV-19's
`s19_reference_law_statement`. -/
theorem i13_inputs_of_geometry (p : Parameters)
    (hGeo : ∀ D : Rule p, Canonical p D → Geometry p D) :
    I10DeterministicPointFinitenessInput p ∧ I13CanonicalBoundedBallsInput p := by
  have := s19_normLGFLaw_prob p
  have hN := s19_isNormalizedLGF_id p
  refine ⟨fun D hD U hU x y hx hy => (hGeo D hD _ id hN).2 U hU x y hx hy, fun D hD => ?_⟩
  filter_upwards [(hGeo D hD _ id hN).1] with h hh
  exact i13_balls_of_boundedSets (D h) hh.2

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i13_boundedSets_of_balls
#print axioms PositiveQMetric.Interfaces.i13_balls_of_boundedSets
#print axioms PositiveQMetric.Interfaces.i13_ae_lineGood
#print axioms PositiveQMetric.Interfaces.i13_reference_atomless
#print axioms PositiveQMetric.Interfaces.i13_reference_noGap
#print axioms PositiveQMetric.Interfaces.i13_reference_law_regular
#print axioms PositiveQMetric.Interfaces.i13_holds
#print axioms PositiveQMetric.Interfaces.i13_boundedBalls_of_originalSpaceGood
#print axioms PositiveQMetric.Interfaces.i13_holds_of_i10Inputs
#print axioms PositiveQMetric.Interfaces.i13_inputs_of_geometry
