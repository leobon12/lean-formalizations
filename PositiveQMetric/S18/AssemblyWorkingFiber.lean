import PositiveQMetric.S18.AssemblyWorkingLocalS17
import PositiveQMetric.Prelim.E24LocalVersion

/-!
# SV-18.15's working-label input from fibre-constancy of the working events

E-24's `e24_localVersion_of_fiber` (Lemma A.8's selection) turns a null-measurable event of the
pinned field that is constant on the fibres of the field's restriction to an open set `V`,
**modulo additive constants** (recentred by a sphere average inside the annulus), into an event of
the field on the annulus. With `s18_denseWorking_of_local_i11` this gives SV-18.15's dense
working-label input for IF-11's law from two statements about the working event at `(z, 64^j)`:
* it is null-measurable (S17: `localWorkingEvent_universallyMeasurable_of_compactClosure`);
* it is determined, on a conull set of fields, by the recentred restriction of the field to a
  region `V z j` inside `ann z (a 64^j) (b 64^j)` (deterministic: PreStrong locality of the
  internal metrics on the working region's buffer and scale invariance of S17's thresholds in the
  unit, as E-24 does for the capped-witness and crossing events).

`s18_denseWorking_of_fiber_i11` is that statement, `working_cover_probability_fiber_i11` the
working cover from it; `s18AnnOpen` is the annulus as an open set.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- The open annulus `ann z r₁ r₂` as an element of `Opens`. -/
def s18AnnOpen {d : ℕ} (z : Space d) (r₁ r₂ : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨ann z r₁ r₂, isOpen_ann z r₁ r₂⟩

/-- **Lemma 2.9 for working labels from fibre-constancy** (dense form, IF-11's law). -/
theorem s18_denseWorking_of_fiber_i11 (p : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (Work : Distribution p.d → Space p.d → ℤ → Prop)
      (V : Space p.d → ℤ → TopologicalSpace.Opens (Space p.d)) (ρ : Space p.d → ℤ → ℝ)
      (Good : Distribution p.d → Prop),
      (∀ᵐ h ∂i11Law p, Good h) →
      (∀ z j, (V z j : Set (Space p.d)) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) →
      (∀ z j, 0 < ρ z j) →
      (∀ z j, Metric.sphere z (ρ z j) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) →
      (∀ z j, NullMeasurableSet {h | Work h z j} (i11Law p)) →
      (∀ z j h h', Good h → Good h' →
        e24Recentered (V z j) z (ρ z j) h = e24Recentered (V z j) z (ρ z j) h' →
        (Work h z j ↔ Work h' z j)) →
      S18DenseWorkingLabelConcentrationInput (i11Law p) Work
        {j | ∀ z, i11Law p {h | ¬ Work h z j} ≤ ENNReal.ofReal q₀} := by
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_local_i11 p ha hab
  refine ⟨q₀, hq₀, fun Work V ρ Good hGood hV hρ hS hnull hfib => hW Work fun z j => ?_⟩
  have hVJ : V z j ≤ s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j) := hV z j
  obtain ⟨F, hF, hEF⟩ := e24_localVersion_of_fiber p hVJ z (hρ z j) (hS z j)
    {h | ¬ Work h z j} (hnull z j).compl Good hGood
    (fun h h' hg hg' heq => not_congr (hfib z j h h' hg hg' heq))
  exact ⟨F, hF, hEF⟩

/-- **SV-18.15's working cover for IF-11's law from fibre-constancy of the working events**
(and Lemma 13.14's span envelope). -/
theorem working_cover_probability_fiber_i11 (p : Parameters) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (Work : Distribution p.d → Space p.d → ℤ → Prop)
      (V : Space p.d → ℤ → TopologicalSpace.Opens (Space p.d)) (ρ : Space p.d → ℤ → ℝ)
      (Good : Distribution p.d → Prop) (D : Distribution p.d → ExtMetric (Space p.d))
      (s : ℝ → Space p.d → Distribution p.d → ℝ) {AH ρE ζ : ℝ},
      0 < AH → 0 < ρE → 0 < ζ →
      (∀ᵐ h ∂i11Law p, Good h) →
      (∀ z j, (V z j : Set (Space p.d)) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) →
      (∀ z j, 0 < ρ z j) →
      (∀ z j, Metric.sphere z (ρ z j) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) →
      (∀ z j, NullMeasurableSet {h | Work h z j} (i11Law p)) →
      (∀ z j h h', Good h → Good h' →
        e24Recentered (V z j) z (ρ z j) h = e24Recentered (V z j) z (ρ z j) h' →
        (Work h z j ↔ Work h' z j)) →
      S18SpanEnvelopeInput (i11Law p) D s AH →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, 0 < R → ∀ ε ∈ Ioo 0 ε₀,
        (3 / 4 : ℝ) * (scaleWin ε R).ncard ≤
          (scaleWin ε R ∩ {j | ∀ z, i11Law p {h | ¬ Work h z j} ≤ ENNReal.ofReal q₀}).ncard →
        i11Law p {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
          ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space p.d) R) Q 0 L →
          HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space p.d)) (Icc 0 L) →
          0 < L → ContinuousOn (fun t => (Q t : Space p.d)) (Icc 0 L) →
          (∀ t ∈ Icc (L / 4) (3 * L / 4), ρE * R ≤ dist (Q t : Space p.d) (Q L : Space p.d)) →
          ∃ Λ : Finset {zj : Space p.d × ℤ // Work ω zj.1 zj.2 ∧
            SpanBound (fun r z => s r z ω) AH (fun τ => (Q τ : Space p.d)) L zj.1
              ((64 : ℝ) ^ zj.2)},
            L / (6 * AH) ≤ ∑ i ∈ Λ, s ((64 : ℝ) ^ i.1.2) i.1.1 ω} ≤ ENNReal.ofReal ζ := by
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_fiber_i11 p ha hab
  refine ⟨q₀, hq₀, ?_⟩
  intro Work V ρ Good D s AH ρE ζ hAH hρE hζ hGood hV hρ hS hnull hfib hspan
  exact working_cover_probability_dense (i11Law p) D s Work _ hAH hρE hζ
    (hW Work V ρ Good hGood hV hρ hS hnull hfib) hspan

end PositiveQMetric

#print axioms PositiveQMetric.s18_denseWorking_of_fiber_i11
#print axioms PositiveQMetric.working_cover_probability_fiber_i11
