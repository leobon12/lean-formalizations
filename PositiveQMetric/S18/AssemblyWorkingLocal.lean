import PositiveQMetric.S18.WorkingCoverDense
import PositiveQMetric.Prelim.E24DenseLabels
import PositiveQMetric.S18.AssemblyPairPredecessorFieldD

/-!
# SV-18.15's working-label input from locality of the working events

SV-18.15 applies Lemma 2.9 to the working events of Proposition 13.19 (S17's local working
events). Its input in dense form, `S18DenseWorkingLabelConcentrationInput P Work G`
(`WorkingCoverDense.lean`; the all-`J` form is contradictory), is the conclusion of E-24's
Lemma 2.9 engine `e24_dense_label_concentration` for the failure events `{¬ Work · z j}`:
* `s18_denseWorking_of_local`: if the failure of the working event at `(z, 64^j)` is a.e.
  measurable for the field on the annulus `ann z (a 64^j) (b 64^j)` (S17 exports exactly this
  null-measurability for every local σ-algebra carrying the local data:
  `S17.localWorkingEvent_local_of_compactClosure`), then the dense input holds for the level set
  `G = {j | ∀ z, P(¬ Work z j) ≤ q₀}`, with `q₀ > 0` depending only on `d, a, b`;
* `working_cover_probability_local`: SV-18.15's working cover with this input; what remains is
  Lemma 13.14's span envelope and the density `3/4` of the good levels in the window, i.e. the
  marginal bound `P(¬ Work z j) ≤ q₀` at most levels (Proposition 13.19's probability bound);
* `s18_denseWorking_of_local_i11`: the same for IF-11's law (`i11Law p`, field `id`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **Lemma 2.9 for working labels from locality** (dense form). -/
theorem s18_denseWorking_of_local {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ Work : Ω → Space d → ℤ → Prop,
      (∀ z j, ∃ F : Set Ω,
        MeasurableSet[restrictionSigma h (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
        {ω | ¬ Work ω z j} =ᵐ[P] F) →
      S18DenseWorkingLabelConcentrationInput P Work
        {j | ∀ z, P {ω | ¬ Work ω z j} ≤ ENNReal.ofReal q₀} := by
  obtain ⟨q₀, hq₀, -, Cc, -, hconc⟩ := e24_dense_label_concentration hd ha hab
  refine ⟨q₀, hq₀, ?_⟩
  intro Ω _ P _ h hh Work hloc
  refine ⟨Cc, 1, one_pos, fun R hR ε hε hε64 J hJW hJG hJcard => ?_⟩
  have hmain := hconc P h hh (fun z j => {ω | ¬ Work ω z j}) hloc R hR ε hε hε64 J hJW hJcard
    (fun z j hj => hJG hj z)
  simp only [Set.mem_ofPred_eq, not_not] at hmain
  simpa only [neg_mul, one_mul] using hmain

/-- **SV-18.15's working cover from locality of the working events**: Lemma 2.9 through
`s18_denseWorking_of_local`, then `working_cover_probability_dense`. -/
theorem working_cover_probability_local {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (D : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
        (Work : Ω → Space d → ℤ → Prop) {AH ρE ζ : ℝ},
      0 < AH → 0 < ρE → 0 < ζ →
      (∀ z j, ∃ F : Set Ω,
        MeasurableSet[restrictionSigma h (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
        {ω | ¬ Work ω z j} =ᵐ[P] F) →
      S18SpanEnvelopeInput P D s AH →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, 0 < R → ∀ ε ∈ Ioo 0 ε₀,
        (3 / 4 : ℝ) * (scaleWin ε R).ncard ≤
          (scaleWin ε R ∩ {j | ∀ z, P {ω | ¬ Work ω z j} ≤ ENNReal.ofReal q₀}).ncard →
        P {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
          ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
          HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
          0 < L → ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
          (∀ t ∈ Icc (L / 4) (3 * L / 4), ρE * R ≤ dist (Q t : Space d) (Q L : Space d)) →
          ∃ Λ : Finset {zj : Space d × ℤ // Work ω zj.1 zj.2 ∧
            SpanBound (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L zj.1
              ((64 : ℝ) ^ zj.2)},
            L / (6 * AH) ≤ ∑ i ∈ Λ, s ((64 : ℝ) ^ i.1.2) i.1.1 ω} ≤ ENNReal.ofReal ζ := by
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_local hd ha hab
  refine ⟨q₀, hq₀, ?_⟩
  intro Ω _ P _ h hh D s Work AH ρE ζ hAH hρE hζ hloc hspan
  exact working_cover_probability_dense P D s Work _ hAH hρE hζ (hW P h hh Work hloc) hspan

/-- **IF-11's law**: locality of the working events for the field `id` under `i11Law p` gives
the dense working-label input. -/
theorem s18_denseWorking_of_local_i11 (p : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ Work : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ z j, ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
        {ω | ¬ Work ω z j} =ᵐ[i11Law p] F) →
      S18DenseWorkingLabelConcentrationInput (i11Law p) Work
        {j | ∀ z, i11Law p {ω | ¬ Work ω z j} ≤ ENNReal.ofReal q₀} := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_local hd ha hab
  exact ⟨q₀, hq₀, fun Work hloc => hW (i11Law p) id (i11_isNormalizedLGF_id p).1 Work hloc⟩

end PositiveQMetric

#print axioms PositiveQMetric.s18_denseWorking_of_local
#print axioms PositiveQMetric.working_cover_probability_local
#print axioms PositiveQMetric.s18_denseWorking_of_local_i11
