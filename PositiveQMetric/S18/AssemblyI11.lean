import PositiveQMetric.S18.AssemblyData
import PositiveQMetric.Interfaces.I11CanonicalRigidity

/-!
# SV-18.23's predecessors for canonical pairs (IF-11's `I11SuppressionPredecessorsInput`)

Assembly row I11 consumes PR-SV-18's suppression predecessors as
`I11SuppressionPredecessorsInput` (pinned law `normLGFLaw`, identity field,
metrics `D h`, unit `c_R e^{ξ h_R(0)}`). Here the metrics are functions of the
field — the field determination of Proposition 13.10 (interface I09) is what
makes the canonical rule `Rule p` a function of the field — so the SV-18.19
completed output events are literally sets of fields
`{g : Φ(D g, E g, units at g)}`.

* `i11_event_hinv`: for `PreStrong` rules and jointly scale-invariant `Φ`
  (every SV-18.19 output event is homogeneous of degree one in distances,
  lengths and units), adding a constant to the shifted field does not change
  the event, a.s. — the `hinv` field of `S18AssemblyData`, from Definition
  1.1(iii) (`s18b2_preStrong_addConst_scale`) and the sphere-average shift of
  the units (`s18b2_ae_unit_addConst`), through PR-SV-18-B2's
  `s18b2_hinv_of_normalized`;
* `i11_suppressionPredecessors_of_assembly`: `S18AssemblyData` in the canonical
  setting and the trial-radius transport at each threshold give
  `I11SuppressionPredecessorsInput`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- The units `κ_j e^{ξ g_{ρ_j}(z_j)}` at countably many sites (`κ_j = c(ρ_j)` for
the raw unit of §13). -/
def i11SiteUnits (p : Parameters) {Jx : Type*} (κ ρ : Jx → ℝ) (z : Jx → Space p.d)
    (g : Distribution p.d) (j : Jx) : ℝ :=
  κ j * Real.exp (p.ξ.1 * sphereAvg g (ρ j) (z j))

/-- SV-18.22's pinning clause for field-determined output events of canonical
`PreStrong` rules: a jointly scale-invariant event of `(D g, E g, units at g)` is
a.s. unchanged when a constant is added to the shifted field `h + F`. -/
theorem i11_event_hinv (p : Parameters) {D E : Rule p} (hD : PreStrong p D)
    (hE : PreStrong p E) (F : C(Space p.d, ℝ)) {Jx : Type*} [Countable Jx]
    (κ ρ : Jx → ℝ) (z : Jx → Space p.d) (hρ : ∀ j, 0 < ρ j)
    (Φ : ExtMetric (Space p.d) → ExtMetric (Space p.d) → (Jx → ℝ) → Prop)
    (hΦ : S18B2JointScaleInvariant Φ) :
    ∀ᵐ g ∂i11Law p, ∀ c : ℝ,
      addConst (addFun (id g) F) c ∈
          {g' | Φ (i11Metric D g') (i11Metric E g') (i11SiteUnits p κ ρ z g')} ↔
        addFun (id g) F ∈
          {g' | Φ (i11Metric D g') (i11Metric E g') (i11SiteUnits p κ ρ z g')} :=
  s18b2_hinv_of_normalized (P := i11Law p) (h := id) F (ξ := p.ξ.1) (i11Metric D)
    (i11Metric E) (i11SiteUnits p κ ρ z) Φ hΦ
    (s18b2_preStrong_addConst_scale hD (i11_isNormalizedLGF_id p) F)
    (s18b2_preStrong_addConst_scale hE (i11_isNormalizedLGF_id p) F)
    (s18b2_ae_unit_addConst (i11_two_le_dim p) (i11_isNormalizedLGF_id p) F p.ξ.1 κ ρ z hρ)

/-- **IF-11's `I11SuppressionPredecessorsInput` from the SV-18 assembly.** For a
canonical pair, the `b₂`-independent assembly data at `C = C(D,E)` and the
trial-radius transport at each inner threshold (`capped_levels_transport`) give
PR-SV-18-B's predecessor bundle at every threshold of IF-11's range. -/
theorem i11_suppressionPredecessors_of_assembly (p : Parameters) (D E : Rule p)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {AUp pUp ARev pRev : ℝ}
    (hC : 0 < i11Upper p D E) (hAUp : 0 < AUp)
    (X : S18AssemblyData (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp)
    (htransport : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ →
      b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + X.σ ∈ X.Gprof) :
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev := by
  intro b₂ h1 h2 h3
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hC hAUp (htransport b₂ h1 h2 h3)⟩

/-- The SV-18 assembly input of a canonical pair, as a proposition: assembly
data at `C = C(D,E)` together with the trial-radius transport at every inner
threshold of IF-11's range. -/
def I11AssemblyInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) : Prop :=
  ∃ X : S18AssemblyData (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp,
    ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + X.σ ∈ X.Gprof

/-- `I11AssemblyInput` gives IF-11's `I11SuppressionPredecessorsInput`. -/
theorem i11_suppressionPredecessors_of_assemblyInput (p : Parameters) (D E : Rule p)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {AUp pUp ARev pRev : ℝ}
    (hC : 0 < i11Upper p D E) (hAUp : 0 < AUp)
    (hX : I11AssemblyInput p D E c AUp pUp ARev pRev) :
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev := by
  obtain ⟨X, htransport⟩ := hX
  exact i11_suppressionPredecessors_of_assembly p D E c hc hC hAUp X htransport

/-- The Borel σ-algebra on epigraph coordinates (the same local instance as
`Assembly/Vocab.lean`, under which `BorelRule` is stated). -/
local instance s18EpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

open Classical in
/-- **Null-measurability of field-determined output events** (the `hA` field of
`S18AssemblyData` / `S18SceneData` in IF-11's setting): an output event given by
a Borel condition `Ψ` on the epigraph coordinates of the two rules and countably
many site units is a measurable set of fields, for Borel rules. The paper's
output events (near-maximality, caps, certificates, visits of the selected
geodesic) are of this form once their defining predicate is Borel in the
epigraph coordinates — the content of A.2 (internal distances) and A.9
(measurable selection of the visits). -/
theorem i11_outputEvent_measurableSet (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) {Jx : Type*} [Countable Jx] (κ ρ : Jx → ℝ) (z : Jx → Space p.d)
    (Ψ : Set (Appendix.EpigraphFun (Space p.d × Space p.d) ×
      Appendix.EpigraphFun (Space p.d × Space p.d) × (Jx → ℝ)))
    (hΨ : MeasurableSet Ψ) :
    MeasurableSet {g : Distribution p.d | (epi (D g), epi (E g), i11SiteUnits p κ ρ z g) ∈ Ψ} := by
  have hu : Measurable (fun g : Distribution p.d => i11SiteUnits p κ ρ z g) := by
    refine measurable_pi_iff.mpr fun j => ?_
    unfold i11SiteUnits
    exact measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left (ρ j) (z j))))
  exact (hD.prodMk (hE.prodMk hu)) hΨ

theorem i11_outputEvent_nullMeasurable (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) {Jx : Type*} [Countable Jx] (κ ρ : Jx → ℝ) (z : Jx → Space p.d)
    (Ψ : Set (Appendix.EpigraphFun (Space p.d × Space p.d) ×
      Appendix.EpigraphFun (Space p.d × Space p.d) × (Jx → ℝ)))
    (hΨ : MeasurableSet Ψ) (μ : Measure (Distribution p.d)) :
    NullMeasurableSet {g : Distribution p.d | (epi (D g), epi (E g), i11SiteUnits p κ ρ z g) ∈ Ψ}
      μ :=
  (i11_outputEvent_measurableSet p hD hE κ ρ z Ψ hΨ).nullMeasurableSet

end PositiveQMetric

#print axioms PositiveQMetric.i11_event_hinv
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_assembly
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_assemblyInput
#print axioms PositiveQMetric.i11_outputEvent_measurableSet
#print axioms PositiveQMetric.i11_outputEvent_nullMeasurable
