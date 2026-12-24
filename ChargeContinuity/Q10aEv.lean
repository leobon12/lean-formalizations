import ChargeContinuity.Q10aVis

/-!
# `StQ10a`, part 5: the event is a.s. a function of the record

`loc_twoC`: two projections over the Polish space of codes, first `Q`, then `P`. After the first one the event about `Q` is replaced by a Borel set of records.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open ChargeContinuity.Skel
open scoped ENNReal unitInterval

namespace ChargeContinuity.Q10a

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-! ### The event -/

/-- **The event is a.s. a function of the record.** -/
theorem loc_twoC {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (P : Measure Ω) [IsFiniteMeasure P] {e : Ω → Y} (he : Measurable[m] e) {𝓛 : Finset (Space d → ℝ)} (hc : ∀ φ ∈ 𝓛, Continuous φ)
    {g : ℕ → Y × (Space d × Space d) → ℝ≥0∞} (hg : ∀ n, LowerSemicontinuous (g n)) {gw : (Space d → ℝ) → ℕ → Y × (Space d × Space d) → ℝ≥0∞} (hgw : ∀ φ ∈ 𝓛, ∀ n, LowerSemicontinuous (gw φ n))
    {C H : (Space d → ℝ) → Y × (Space d × Space d) → ℝ≥0∞} (hC : ∀ φ ∈ 𝓛, LowerSemicontinuous (C φ)) (hH : ∀ φ ∈ 𝓛, LowerSemicontinuous (H φ)) {C₀ : Y × (Space d × Space d) → ℝ≥0∞} (hC₀ : LowerSemicontinuous C₀) (A₀ g₀ b w : ℝ) :
    ∃ E : Set Ω, MeasurableSet[m] E ∧ ∀ᵐ ω ∂P, TwoC (fun n p => g n (e ω, p)) (fun φ n p => gw φ n (e ω, p)) (fun φ p => C φ (e ω, p)) (fun φ p => H φ (e ω, p)) (fun p => C₀ (e ω, p)) 𝓛 A₀ g₀ b w ↔ ω ∈ E := by
  have hF : ∀ n, IsClosed (Fx d n) := fun n => (A5.isCompact_exh (isOpen_insp 0 1) n).isClosed
  have he' : Measurable[m₀] e := he.mono hm le_rfl
  have hspan : MeasurableSet {q : Y × Cd d | SpanC A₀ q.2.1 q.2.2} := (meas_span A₀).preimage measurable_snd
  -- the paths `Q`
  let BQ : (Space d → ℝ) → Set (Y × Cd d) := fun φ => {q | (VisC (fun n p => gw φ n (q.1, p)) (Fx d) q.2.1 q.2.2 ∧ SpanC A₀ q.2.1 q.2.2) ∧ ¬ (ActC (fun p => H φ (q.1, p)) (1 + 12 * w) b q.2.1 q.2.2 ∨ SkipC (fun p => C₀ (q.1, p)) φ (g₀ / 4) q.2.1)}
  have hBQ : ∀ φ ∈ 𝓛, MeasurableSet (BQ φ) := fun φ hφ => ((meas_vis (hgw φ hφ) hF).inter hspan).inter ((meas_act (hH φ hφ) _ _).union (meas_skip hC₀ (hc φ hφ) _)).compl
  have hR : ∀ φ : Space d → ℝ, ∃ R : Set Y, MeasurableSet R ∧ (φ ∈ 𝓛 → ∀ᵐ ω ∂P, (∃ t, (e ω, t) ∈ BQ φ) ↔ e ω ∈ R) := fun φ => by
    by_cases hφ : φ ∈ 𝓛
    · obtain ⟨R, h1, h2⟩ := A5.exists_version he' (hBQ φ hφ) P
      exact ⟨R, h1, fun _ => h2⟩
    · exact ⟨∅, .empty, fun h => absurd h hφ⟩
  choose R hRm hRe using hR
  -- the paths `P`
  let BP : Set (Y × Cd d) := {q | (VisC (fun n p => g n (q.1, p)) (Fx d) q.2.1 q.2.2 ∧ SpanC A₀ q.2.1 q.2.2 ∧ ∃ x, q.2.1 x ∈ Metric.closedBall 0 (1 / 1000)) ∧ ∀ φ ∈ 𝓛, ¬ (EntC (fun p => C φ (q.1, p)) g₀ q.2.1 q.2.2 ∧ q.1 ∉ R φ)}
  have hhit : MeasurableSet {q : Y × Cd d | ∃ x, q.2.1 x ∈ Metric.closedBall (0 : Space d) (1 / 1000)} :=
    exists_closed (C := {p : (Y × Cd d) × I | p.1.2.1 p.2 ∈ Metric.closedBall (0 : Space d) (1 / 1000)}) (Metric.isClosed_closedBall.preimage (cont_ev (f := fun p : (Y × Cd d) × I => p.1.2.1) (x := fun p => p.2) (by fun_prop) (by fun_prop)))
  have hBP : MeasurableSet BP := by
    refine ((meas_vis hg hF).inter (hspan.inter hhit)).inter ?_
    have h1 := MeasurableSet.biInter (f := fun φ => {q : Y × Cd d | ¬ (EntC (fun p => C φ (q.1, p)) g₀ q.2.1 q.2.2 ∧ q.1 ∉ R φ)}) 𝓛.countable_toSet
      fun φ hφ => ((meas_ent (hC φ hφ) g₀).inter ((hRm φ).preimage measurable_fst).compl).compl
    refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp h1
    exact mem_iInter₂
  obtain ⟨S, hS, hSe⟩ := A5.exists_version he' hBP P
  refine ⟨e ⁻¹' Sᶜ, he hS.compl, ?_⟩
  filter_upwards [hSe, (Finset.eventually_all 𝓛).2 fun φ hφ => hRe φ hφ] with ω h1 h2
  rw [mem_preimage, mem_compl_iff, ← h1]
  constructor
  · rintro H ⟨q, hq, hn⟩
    obtain ⟨φ, hφ, a1, a2⟩ := H q hq
    refine hn φ hφ ⟨a1, fun h3 => ?_⟩
    obtain ⟨q', b1, b2⟩ := (h2 φ hφ).2 h3
    exact b2 (a2 q' b1)
  · intro H q hq
    by_contra hn
    refine H ⟨q, hq, fun φ hφ => ?_⟩
    rintro ⟨a1, a2⟩
    refine hn ⟨φ, hφ, a1, fun q' hq' => ?_⟩
    by_contra h3
    exact a2 ((h2 φ hφ).1 ⟨q', hq', h3⟩)

end ChargeContinuity.Q10a
