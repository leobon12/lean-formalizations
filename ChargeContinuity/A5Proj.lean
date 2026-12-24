import PositiveQMetric.Appendix.A78
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# `StA5`, part 1: projections and selections over an arbitrary measurable space

`T` is a standard Borel space (paths, finite families of paths, times, numbers), `(Ω, P)` any space with a finite measure, `B ⊆ Ω × T` measurable for the product `σ`-algebra. NOTHING is assumed about `Ω`.

* `nullMeasurableSet_proj`: `{ω | ∃ t, (ω,t) ∈ B}` is null-measurable;
* `exists_selection`: a measurable `f : Ω → T` with `(ω, f ω) ∈ B` for almost every `ω` in the projection;
* `aemeasurable_iInf`, `aemeasurable_iSup`: an infimum over the section of `B` is measurable up to a null set;
* `nullMeasurableSet_exists`: the same for `(Y ω, t) ∈ B`, `Y` an a.e. measurable random record;
* `exists_measurableSet_sub`: if `Y` is a.s. equal to a record which is measurable for a smaller `σ`-algebra `m` (locality), then the event is a.s. equal to an event of `m`.

Proof: a measurable set of a product is the preimage of a Borel set of `{0,1}^ℕ × T` (`exists_borel_code`), so the theorems for Polish spaces (Lemma A.8 of `PositiveQMetric`) apply.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology PositiveQMetric
open scoped ENNReal

namespace ChargeContinuity.A5

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]

/-- A measurable set of a product `Ω × T` depends on `ω` through countably many events. -/
theorem exists_borel_code {B : Set (Ω × T)} (hB : MeasurableSet B) :
    ∃ (c : Ω → ℕ → Bool) (B' : Set ((ℕ → Bool) × T)), Measurable c ∧ MeasurableSet B' ∧ B = (fun q : Ω × T => (c q.1, q.2)) ⁻¹' B' := by
  classical
  rw [← generateFrom_prod] at hB
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC B hB _ =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hB
    refine ⟨fun ω _ => decide (ω ∈ s), {q | q.1 0 = true} ∩ {q | q.2 ∈ t}, measurable_pi_iff.2 fun _ => ?_, ?_, ?_⟩
    · refine measurable_to_bool ?_
      convert (show MeasurableSet s from hs) using 1
      ext ω; simp
    · have h1 : Measurable fun q : (ℕ → Bool) × T => q.1 0 := (measurable_pi_apply 0).comp measurable_fst
      exact (h1 (measurableSet_singleton true)).inter (measurable_snd ht)
    · ext ⟨ω, t'⟩; simp
  | empty => exact ⟨fun _ _ => true, ∅, measurable_const, .empty, by simp⟩
  | compl B _ ih =>
    obtain ⟨c, B', hc, hB', rfl⟩ := ih
    exact ⟨c, B'ᶜ, hc, hB'.compl, rfl⟩
  | iUnion B _ ih =>
    choose c B' hc hB' hB using ih
    refine ⟨fun ω n => c n.unpair.1 ω n.unpair.2, ⋃ n, (fun q : (ℕ → Bool) × T => ((fun k => q.1 (Nat.pair n k)), q.2)) ⁻¹' B' n, ?_, ?_, ?_⟩
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp (hc _)
    · refine .iUnion fun n => (hB' n).preimage (Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) measurable_snd)
      exact (measurable_pi_apply _).comp measurable_fst
    · rw [preimage_iUnion]
      refine iUnion_congr fun n => ?_
      rw [hB n]; ext q; simp

variable [StandardBorelSpace T] {P : Measure Ω} [IsFiniteMeasure P]

/-- **Measurable projection.** -/
theorem nullMeasurableSet_proj {B : Set (Ω × T)} (hB : MeasurableSet B) : NullMeasurableSet {ω | ∃ t, (ω, t) ∈ B} P := by
  let _ := upgradeStandardBorel T
  have : PolishSpace Bool := inferInstance
  obtain ⟨c, B', hc, hB', rfl⟩ := exists_borel_code hB
  have h := ((Appendix.lemmaA8_borel_projection hB').2 (P.map c) inferInstance).1.preimage (f := c) (μa := P) ⟨hc, Measure.AbsolutelyContinuous.rfl⟩
  convert h using 1
  ext ω
  exact ⟨fun ⟨t, h⟩ => ⟨(c ω, t), h, rfl⟩, fun ⟨⟨e, t⟩, h, he⟩ => ⟨t, by simp only at he; subst he; exact h⟩⟩

/-- "for all `t`" -/
theorem nullMeasurableSet_forall {B : Set (Ω × T)} (hB : MeasurableSet B) : NullMeasurableSet {ω | ∀ t, (ω, t) ∈ B} P := by
  convert (nullMeasurableSet_proj (P := P) hB.compl).compl using 1
  ext ω; simp

/-- **Measurable selection.** -/
theorem exists_selection [Nonempty T] {B : Set (Ω × T)} (hB : MeasurableSet B) (P : Measure Ω) [IsFiniteMeasure P] :
    ∃ f : Ω → T, Measurable f ∧ ∀ᵐ ω ∂P, (∃ t, (ω, t) ∈ B) → (ω, f ω) ∈ B := by
  let _ := upgradeStandardBorel T
  have : PolishSpace Bool := inferInstance
  obtain ⟨c, B', hc, hB', rfl⟩ := exists_borel_code hB
  obtain ⟨g, hg, h⟩ := Appendix.lemmaA8_selection_borel_version hB'.analyticSet (P.map c)
  refine ⟨g ∘ c, hg.comp hc, ?_⟩
  filter_upwards [ae_of_ae_map hc.aemeasurable h] with ω hω
  rintro ⟨t, ht⟩
  exact hω ⟨(c ω, t), ht, rfl⟩

/-- **One selection for finitely many laws.** -/
theorem exists_selection_finite [Nonempty T] {ι : Type*} [Finite ι] {B : Set (S × T)} (hB : MeasurableSet B) (μ : ι → Measure S) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ f : S → T, Measurable f ∧ ∀ i, ∀ᵐ s ∂μ i, (∃ t, (s, t) ∈ B) → (s, f s) ∈ B := by
  have := Fintype.ofFinite ι
  obtain ⟨f, hf, h⟩ := exists_selection hB (∑ i, μ i)
  exact ⟨f, hf, fun i => ae_mono (Measure.sum_fintype μ ▸ Measure.le_sum μ i) h⟩

/-- **An infimum over the section of a measurable set** (over an uncountable family). -/
theorem aemeasurable_iInf {B : Set (Ω × T)} (hB : MeasurableSet B) {F : Ω × T → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun ω => ⨅ t, ⨅ _ : (ω, t) ∈ B, F (ω, t)) P := by
  refine NullMeasurable.aemeasurable (measurable_of_Iio (δ := NullMeasurableSpace Ω P) fun c => ?_)
  have h := nullMeasurableSet_proj (P := P) (hB.inter (measurableSet_lt hF (measurable_const (a := c))))
  refine (congrArg (NullMeasurableSet · P) (ext fun ω => ?_)).mp h
  change _ ↔ (⨅ t, ⨅ _ : (ω, t) ∈ B, F (ω, t)) < c
  simp [iInf_lt_iff]

theorem aemeasurable_iSup {B : Set (Ω × T)} (hB : MeasurableSet B) {F : Ω × T → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun ω => ⨆ t, ⨆ _ : (ω, t) ∈ B, F (ω, t)) P := by
  refine NullMeasurable.aemeasurable (measurable_of_Ioi (δ := NullMeasurableSpace Ω P) fun c => ?_)
  have h := nullMeasurableSet_proj (P := P) (hB.inter (measurableSet_lt (measurable_const (a := c)) hF))
  refine (congrArg (NullMeasurableSet · P) (ext fun ω => ?_)).mp h
  change _ ↔ c < ⨆ t, ⨆ _ : (ω, t) ∈ B, F (ω, t)
  simp [lt_iSup_iff]

/-! ### Random records -/

/-- **The event `∃ t, (Y, t) ∈ B`** for a random record `Y` with values in any measurable space. -/
theorem nullMeasurableSet_exists {Y : Ω → S} (hY : AEMeasurable Y P) {B : Set (S × T)} (hB : MeasurableSet B) : NullMeasurableSet {ω | ∃ t, (Y ω, t) ∈ B} P := by
  have h := (nullMeasurableSet_proj (P := P.map (hY.mk Y)) hB).preimage (f := hY.mk Y) (μa := P) ⟨hY.measurable_mk, Measure.AbsolutelyContinuous.rfl⟩
  refine h.congr ?_
  filter_upwards [hY.ae_eq_mk] with ω hω
  refine propext ?_
  change (∃ t, (hY.mk Y ω, t) ∈ B) ↔ ∃ t, (Y ω, t) ∈ B
  rw [hω]

theorem aemeasurable_iInf_exists {Y : Ω → S} (hY : AEMeasurable Y P) {B : Set (S × T)} (hB : MeasurableSet B) {F : S × T → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun ω => ⨅ t, ⨅ _ : (Y ω, t) ∈ B, F (Y ω, t)) P :=
  (aemeasurable_iInf (P := P.map Y) hB hF).comp_aemeasurable hY

theorem exists_version {Y : Ω → S} (hY : Measurable Y) {B : Set (S × T)} (hB : MeasurableSet B) (P : Measure Ω) [IsFiniteMeasure P] :
    ∃ R : Set S, MeasurableSet R ∧ ∀ᵐ ω ∂P, (∃ t, (Y ω, t) ∈ B) ↔ Y ω ∈ R := by
  obtain ⟨R, -, hR, hRe⟩ := (nullMeasurableSet_proj (P := P.map Y) hB).exists_measurable_superset_ae_eq
  refine ⟨R, hR, ?_⟩
  filter_upwards [ae_of_ae_map hY.aemeasurable hRe] with ω h
  exact (iff_of_eq h).symm

theorem exists_version_iInf {Y : Ω → S} (hY : Measurable Y) {B : Set (S × T)} (hB : MeasurableSet B) {F : S × T → ℝ≥0∞} (hF : Measurable F) (P : Measure Ω) [IsFiniteMeasure P] :
    ∃ g : S → ℝ≥0∞, Measurable g ∧ ∀ᵐ ω ∂P, (⨅ t, ⨅ _ : (Y ω, t) ∈ B, F (Y ω, t)) = g (Y ω) := by
  obtain ⟨g, hg, hge⟩ := aemeasurable_iInf (P := P.map Y) hB hF
  exact ⟨g, hg, ae_of_ae_map hY.aemeasurable hge⟩

/-- **Locality.** If the record is a.s. equal to a record which is measurable for the smaller `σ`-algebra `m`, the event is a.s. equal to an event in `m` (no completion of `m` is needed). -/
theorem exists_measurableSet_sub {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {Y Y' : Ω → S} (hY' : Measurable[m] Y') (h : Y =ᵐ[P] Y') {B : Set (S × T)} (hB : MeasurableSet B) :
    ∃ E : Set Ω, MeasurableSet[m] E ∧ ∀ᵐ ω ∂P, (∃ t, (Y ω, t) ∈ B) ↔ ω ∈ E := by
  obtain ⟨R, hR, hRe⟩ := exists_version (hY'.mono hm le_rfl) hB P
  refine ⟨Y' ⁻¹' R, hY' hR, ?_⟩
  filter_upwards [h, hRe] with ω h1 h2
  rw [h1]; exact h2

/-- the same for an infimum -/
theorem exists_measurable_iInf_sub {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {Y Y' : Ω → S} (hY' : Measurable[m] Y') (h : Y =ᵐ[P] Y') {B : Set (S × T)} (hB : MeasurableSet B)
    {F : S × T → ℝ≥0∞} (hF : Measurable F) : ∃ g : Ω → ℝ≥0∞, Measurable[m] g ∧ ∀ᵐ ω ∂P, (⨅ t, ⨅ _ : (Y ω, t) ∈ B, F (Y ω, t)) = g ω := by
  obtain ⟨g, hg, hge⟩ := exists_version_iInf (hY'.mono hm le_rfl) hB hF P
  refine ⟨g ∘ Y', hg.comp hY', ?_⟩
  filter_upwards [h, hge] with ω h1 h2
  rw [h1]; exact h2

end ChargeContinuity.A5
